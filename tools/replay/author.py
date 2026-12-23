"""Run one isolated historical authoring trial. No publishing or live checkout edits.

The trial is deliberately split at the source patch. A completed model turn is
evidence of execution only. Never run candidate build scripts in this process.
"""

from __future__ import annotations

import argparse
import errno
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LIMIT = 480


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def cases() -> dict[str, dict]:
    return {c["id"]: c for c in json.loads((HERE / "cases.json").read_text())}


def prompt(case: dict, feedback: str = "") -> str:
    common = (HERE / "direct.txt").read_text().strip()
    if feedback:
        common += "\n\n" + (HERE / "revise.txt").read_text().strip()
        feedback = "\n\nReview of the prior patch\n" + feedback.strip()
    # Neither the reference hash nor the adjudicator's rubric belongs in the prompt.
    return common + "\n\n" + case["task"] + feedback + "\n"


def snapshot(base: str, dest: Path) -> str:
    if not re.fullmatch(r"[0-9a-f]{40}", base):
        raise ValueError("Expected full commit ID")
    archive = subprocess.check_output(
        ["git", "archive", "--format=tar", base], cwd=REPO)
    dest.mkdir()
    with tarfile.open(fileobj=io.BytesIO(archive)) as tf:
        for member in tf:
            path = Path(member.name)
            if (not (member.isfile() or member.isdir()) or path.is_absolute()
                    or {"..", ".git", ".lake", ".env", "decl-index.json"} & set(path.parts)):
                raise ValueError(f"Unexpected archive entry {path}")
            tf.extract(member, dest, filter="data")
    return sha(archive)


MACHINE = {errno.ENOSPC, errno.EDQUOT, errno.EIO, errno.EROFS, errno.ENOMEM, errno.EMFILE, errno.ENFILE}


def machine(error: Exception) -> bool:
    """The computer failed and not the contribution: a full disk, or a program that is not installed."""
    return isinstance(error, OSError) and (error.errno in MACHINE or isinstance(error, FileNotFoundError)
                                           and "/" not in str(error.filename or "/"))


def write(path: Path, data: bytes) -> None:
    """The whole file or nothing, also after a power cut or on a full disk."""
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    tmp.replace(path)


def command(read_only: tuple[Path, ...] = (), *, writable: bool = True) -> list[str]:
    # Linux CLI binaries can live under CODEX_HOME. Never expose the rest
    # of CODEX_HOME, the user's home, sibling trials, or the live checkout.
    packages = Path(os.environ.get("CODEX_HOME", Path.home() / ".codex")) / "packages"
    paths = [":minimal", str(packages.resolve()), "/usr", "/bin", "/lib", "/lib64"]
    paths.extend(str(p.resolve()) for p in read_only)
    fs = ",".join(json.dumps(p) + '="read"' for p in paths)
    access = "write" if writable else "read"
    return ["codex", "exec", "--ignore-user-config", "--no-subagents", "--ephemeral",
            "--skip-git-repo-check", "-c", 'default_permissions="replay"', "-c",
            'permissions.replay.filesystem={' + fs + ',":workspace_roots"="' + access + '"}',
            "--disable", "apps", "--disable", "memories", "--disable", "browser_use",
            "--disable", "in_app_browser", "--disable", "shell_snapshot",
            "-c", 'web_search="disabled"', "-c", "permissions.replay.network.enabled=false",
            "--json", "-"]


def previous(case: dict, arm: str, out: Path) -> tuple[bytes, str]:
    if arm == "direct":
        return b"", ""
    step = int(arm.removeprefix("repair"))
    parent_arm = "direct" if step == 1 else f"repair{step - 1}"
    parent = out.parents[1] / parent_arm / case["id"]
    receipt = json.loads((parent / "receipt.json").read_text())
    patch = (parent / "candidate.patch").read_bytes()
    if (receipt["case"] != case["id"] or receipt["base"] != case["base"]
            or receipt["arm"] != parent_arm or not patch or sha(patch) != receipt["patch_sha256"]):
        raise ValueError("The prior patch and receipt do not match this trial")
    review = (parent / "feedback.txt").read_text().strip()
    if not review or (receipt.get("input_patch_sha256") == sha(patch)
                      and receipt.get("feedback_sha256") == sha(review.encode())):
        raise ValueError("Need new evidence to retry the same patch")
    return patch, review


def apply_patch(src: Path, patch: bytes) -> None:
    # Git silently skips paths outside the current directory when run under
    # a parent checkout. A trial always treats its snapshot as the root.
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(src.resolve().parent))
    subprocess.run(["git", "apply", "-p1", "--whitespace=nowarn", "-"], input=patch,
                   cwd=src, env=env, check=True)


def run(case: dict, arm: str, out: Path) -> None:
    patch, review = previous(case, arm, out)
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    src = out / "src"
    snapshot(case["base"], src)
    if patch:
        apply_patch(src, patch)
    (out / "prompt.txt").write_text(prompt(case, review))
    (out / "start").write_text(str(int(time.time())))
    with (out / "events.jsonl").open("wb") as events, (out / "cli.log").open("wb") as log:
        p = subprocess.run(["timeout", "--kill-after=10s", f"{LIMIT}s", *command()],
                           input=(out / "prompt.txt").read_bytes(), cwd=src,
                           stdout=events, stderr=log)
    (out / "end").write_text(str(int(time.time())))
    (out / "exit").write_text(str(p.returncode))


def execution(events: str, exit_code: int) -> dict:
    """Require a real completed turn. Retain partial work even on timeout."""
    calls = errors = completions = 0
    failed = False
    answer, usage = "", {}
    for line in events.splitlines():
        try:
            event = json.loads(line)
        except json.JSONDecodeError:
            failed = True
            continue
        if not isinstance(event, dict) or not isinstance(event.get("type"), str):
            failed = True
            continue
        kind = event["type"]
        if kind in {"turn.failed", "error"}:
            failed = True
        elif kind == "turn.completed":
            completions += 1
            usage = event.get("usage", {})
        elif kind == "item.completed":
            item = event.get("item")
            if not isinstance(item, dict):
                failed = True
                continue
            if item.get("type") == "command_execution":
                calls += 1
                errors += item.get("exit_code") != 0
            elif item.get("type") == "agent_message" and item.get("phase") == "final_answer":
                if isinstance(item.get("text"), str):
                    answer = item["text"].strip()
    if exit_code in {124, 137}:
        state = "timeout"
    elif exit_code or failed or completions != 1 or not answer or not calls:
        state = "execution_error"
    else:
        state = "turn_completed"
    return dict(state=state, exit_code=exit_code, commands=calls, nonzero_commands=errors,
                usage=usage, report=answer)


def source_files(root: Path) -> dict[str, str]:
    files = {}
    for path in root.rglob("*"):
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise ValueError(f"Unsafe candidate file {path}")
        if path.is_file():
            files[path.relative_to(root).as_posix()] = sha(path.read_bytes())
    return files


def difference(before: Path, after: Path) -> tuple[list[str], bytes]:
    if before.parent != after.parent:
        raise ValueError("diff requires sibling directories")
    old, new = source_files(before), source_files(after)
    changed = sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k))
    p = subprocess.run(["git", "diff", "--no-index", "--no-ext-diff", "--no-textconv",
                        "--binary", "--no-prefix", "--", before.name, after.name],
                       cwd=before.parent, capture_output=True)
    if p.returncode not in (0, 1):
        raise RuntimeError(p.stderr.decode())
    return changed, p.stdout


def collect(case: dict, arm: str, out: Path) -> dict:
    """Read the finished run and create reviewable evidence outside the model workspace."""
    actual = (out / "prompt.txt").read_text()
    prior, review = previous(case, arm, out)
    if actual != prompt(case, review):
        raise ValueError("The prompt changed. Keep the original trial definition.")
    data = execution((out / "events.jsonl").read_text(), int((out / "exit").read_text()))
    src = out / "src"
    if src.is_symlink():
        raise ValueError("Unexpected workspace symlink")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        clean = Path(tmp) / "before"
        archive_sha = snapshot(case["base"], clean)
        # 'before' and 'src' are sibling names so git apply -p1 works.
        candidate = Path(tmp) / "src"
        shutil.copytree(src, candidate, symlinks=True)
        changed, patch = difference(clean, candidate)
        pins = {k: sha((clean / k).read_bytes()) for k in ("lean-toolchain", "lake-manifest.json")}
    if prior:
        data.update(input_patch_sha256=sha(prior), feedback_sha256=sha(review.encode()))
    data.update(case=case["id"], arm=arm, base=case["base"], pins=pins,
                elapsed_s=int((out / "end").read_text()) - int((out / "start").read_text()),
                archive_sha256=archive_sha, prompt_sha256=sha(actual.encode()),
                patch_sha256=sha(patch), changed=changed, lean="unverified", review="pending")
    (out / "candidate.patch").write_bytes(patch)
    (out / "receipt.json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    return data


def audit(case: dict, arm: str, out: Path) -> dict:
    """Reconstruct the candidate from the receipt and patch, even after archiving.

    The host only runs the original ledger's read-only status command. Reject
    changes to any executable or input that could replace that code.
    """
    data = json.loads((out / "receipt.json").read_text())
    patch = (out / "candidate.patch").read_bytes()
    if (data["case"] != case["id"] or data["base"] != case["base"] or data["arm"] != arm
            or sha(patch) != data["patch_sha256"]
            or sha((out / "prompt.txt").read_bytes()) != data["prompt_sha256"]):
        raise ValueError("trial evidence does not match its receipt")
    if not patch:
        raise ValueError("empty patch")
    with tempfile.TemporaryDirectory() as tmp:
        before, src = Path(tmp) / "before", Path(tmp) / "src"
        if snapshot(case["base"], before) != data["archive_sha256"]:
            raise ValueError("snapshot mismatch")
        shutil.copytree(before, src)
        apply_patch(src, patch)
        files, _ = difference(before, src)
        if files != data["changed"] or any(
                not f.endswith((".lean", ".md", ".toml", ".json"))
                or f in {"lake-manifest.json", "verification_ledger.json"}
                for f in files):
            raise ValueError("changed paths or unexpected executable, pin or ledger edit")
        if (out / "src").exists() and source_files(src) != source_files(out / "src"):
            raise ValueError("patch does not restore the checked source")
        for label, tree in (("baseline", before), ("candidate", src)):
            result = subprocess.run(
                [sys.executable, "-I", "-B", "-c",
                 "import sys,runpy;sys.path.insert(0, '.');"
                 "runpy.run_module('tools.verify.ledger', run_name='__main__')", "status"],
                cwd=tree, capture_output=True, text=True)
            # status exits 1 for stale or missing entries.
            if result.returncode not in (0, 1) or not re.match(
                    r"fresh: \d+  stale: \d+  missing: \d+\n", result.stdout):
                raise RuntimeError(result.stderr or result.stdout)
            (out / f"{label}-ledger.log").write_text(result.stdout)
    return {label: (out / f"{label}-ledger.log").read_text().splitlines()[0]
            for label in ("baseline", "candidate")}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=["run", "collect", "audit"])
    ap.add_argument("root", type=Path, help="Private, non-published trial directory")
    ap.add_argument("arm", help="direct for a fresh trial, repair1, repair2, ... after review")
    ap.add_argument("case", choices=cases())
    args = ap.parse_args()
    if not re.fullmatch(r"direct|repair[1-9][0-9]*", args.arm):
        ap.error("invalid arm")
    out = args.root.resolve() / args.arm / args.case
    case = cases()[args.case]
    if args.action == "audit":
        print(json.dumps(audit(case, args.arm, out)))
        return 0
    if args.action == "run":
        run(case, args.arm, out)
    result = collect(case, args.arm, out)
    print(json.dumps({k: v for k, v in result.items() if k not in {"report", "changed"}}
                     | {"files": len(result["changed"])}))
    return 0 if result["state"] == "turn_completed" and result["changed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
