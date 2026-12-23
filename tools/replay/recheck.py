"""Recheck a source patch on a fresh assignment without inheriting reviews or calling a model."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from . import author, integrate, interactive, queue, records, research

IMPORTS = re.compile(r"(?m)(?:^public import \S+\n)+")


def keep_both(path: str, merged: str) -> str:
    """Two sides each inserted records at one place. Keep main's, then the new ones.

    Any hunk where either side changed an existing line is a real conflict and stops the merge.
    """
    spaced = path not in integrate.CLIENTS.values()  # import and bullet lists have no blank lines
    done, side = [], None
    parts: dict[str, list[str]] = {}
    marks = {"<<<<<<<": "main", "|||||||": "base", "=======": "new"}
    for line in merged.splitlines(keepends=True):
        mark = line[:7]
        if mark in marks and (mark == "<<<<<<<" or side):
            side = marks[mark]
            parts[side] = []
        elif mark == ">>>>>>>" and side:
            if parts["base"]:
                raise integrate.ScopeError(f"Both sides changed the same lines of {path}. Merge it by hand")
            gap = ["\n"] if spaced and parts["main"] and parts["new"] and parts["main"][-1].strip() else []
            done += parts["main"] + gap + parts["new"]
            parts, side = {}, None
        elif side:
            parts[side].append(line)
        else:
            done.append(line)
    return "".join(done)


def settle(tree: Path, git) -> None:
    """Resolve insertions into the shared record files. Everything else stays a conflict."""
    unmerged = set(git("diff", "--name-only", "--diff-filter=U", "-z").decode().split("\0")[:-1])
    if not unmerged:
        raise integrate.ScopeError("The patch does not apply to this base")
    if stray := unmerged - set(records.SHARED):
        raise integrate.ScopeError("Both sides changed the same lines of " + ", ".join(sorted(stray)))
    for path in sorted(unmerged):
        base, main, new = (git("show", f":{n}:{path}").decode() for n in (1, 2, 3))
        with tempfile.TemporaryDirectory(dir=tree.parent) as tmp:
            names = [Path(tmp) / n for n in ("main", "base", "new")]
            for name, content in zip(names, (main, base, new), strict=True):
                name.write_text(content)
            merged = subprocess.run(["git", "merge-file", "-p", "--diff3", *names],
                                    stdout=subprocess.PIPE, timeout=30)
        text = keep_both(path, merged.stdout.decode())
        if path in integrate.CLIENTS.values():
            text = IMPORTS.sub(lambda m: "".join(sorted(m[0].splitlines(keepends=True))), text, count=1)
        (tree / path).write_text(text)
        git("add", "--", path)
        print("Kept both insertions in", path, flush=True)


def overlay(tree: Path, git, patch: bytes) -> None:
    """Apply a source patch to a tree that moved, keeping both sides of the shared records."""
    if subprocess.run(["git", "apply", "--index", "--3way", "--whitespace=error", "-"], cwd=tree,
                      input=patch, capture_output=True, timeout=120).returncode:
        settle(tree, git)


def transplant(job: dict, patch: bytes, out: Path) -> bytes:
    """Apply to the new base in a disposable clone. Only two insertions of records may overlap."""
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tree = Path(tmp) / "trial"
        subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout",
                        author.REPO, tree], check=True, timeout=120)

        def git(*args, data=None):
            return subprocess.check_output(["git", *args], cwd=tree, input=data, timeout=120)

        git("checkout", "--quiet", "--detach", job["base"])
        paths = git("apply", "--numstat", "-z", "-", data=patch)
        files = [v.split("\t", 2)[2] for v in paths.decode().split("\0") if v]
        integrate.validate(files, job)
        overlay(tree, git, patch)
        staged = git("diff", "--cached", "--name-only", "--no-renames", "-z")
        if set(staged.decode().split("\0")[:-1]) != set(files) or any(
                (tree / f).is_symlink() or not (tree / f).is_file() for f in files):
            raise integrate.ScopeError("The changed paths differ on the new base")
        integrate.protect_records(tree, files, job)
        git("diff", "--cached", "--check")
        return git("diff", "--cached", "--binary", "--full-index")


def recheck(root: Path, source: Path, out: Path) -> None:
    if out.resolve().is_relative_to(author.REPO) or root.resolve().is_relative_to(author.REPO):
        raise ValueError("Use private assignment and output directories")
    job = queue.read_job(root)
    if not (root / "interface.txt").is_file() or not queue.current(job):
        raise ValueError("Require a current research assignment with paired controls")
    frozen = queue.inputs(root, job)
    patch = source.read_bytes()
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    record = dict(assignment=frozen, base=job["base"], submitted=author.sha(patch))
    queue.write(out / "inputs.json", json.dumps(record, indent=2).encode())
    candidate = transplant(job, patch, out)
    queue.write(out / "source.patch", candidate)
    ok, log = research.discriminate(root, job)
    queue.write(out / "control.log", log.encode())
    if not ok:
        raise integrate.Rejected("The paired controls no longer distinguish the assignment")
    verified = integrate.assemble(job, root, out, candidate)
    if (not queue.current(job) or frozen != queue.inputs(root, job)
            or author.sha(patch) != queue.digest(source)):
        raise ValueError("Base, input patch or assignment changed during verification")
    queue.write(out / "rechecked.patch", verified)
    print("Reverified on", job["base"], "without review", author.sha(verified))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("assignment", type=Path)
    cli.add_argument("source", type=Path)
    cli.add_argument("output", type=Path)
    interactive.wait_option(cli)
    args = cli.parse_args()
    try:
        with interactive.WaitBudget(args.wait_lean, lambda: False).active():
            recheck(args.assignment.resolve(), args.source.resolve(), args.output.resolve())
    except (ValueError, OSError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as e:
        print("Not rechecked.", e, file=sys.stderr)
        raise SystemExit(3)
