"""Rebuild a frozen cohort together. No model, checkout mutations, publication or merge."""
from __future__ import annotations

import argparse
import fcntl
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from . import author, check, engine, integrate, interactive, queue, research, review


def confirm(root: Path, job: dict) -> dict:
    """Verify every research-to-review link, including the challenge's input patch."""
    state = queue.load(root)
    if state["phase"] != "maintainer_review" or not job["research"].get("challenge"):
        raise ValueError(f"{root.name} lacks a complete challenged result")
    queue.check_state(root, job, state)
    final = f"round-{state['round']}"
    artifacts = state["artifacts"]
    needed = {"control.log", *(f"{final}/{name}" for name in (
        "receipt.json", "source.patch", "verified.patch", "provenance.json", "checks.log",
        "nodes.json", "candidate-index.json", "proposal.md"))}
    for lens in review.LENSES:
        needed.update({f"{final}/{lens}.json", f"{final}/{lens}.receipt.json"})
    searches = research.routes(job, artifacts)
    for name in (*searches, "challenge"):
        needed.update(f"{name}/{file}" for file in ("receipt.json", "proof.lean", "proof.log"))
    if needed - artifacts.keys() or state.get("source") != final + "/source.patch":
        raise ValueError(f"Incomplete evidence for {root.name}")
    if "Existing theorem\n" not in (root / "control.log").read_text():
        raise ValueError("Missing paired control")
    folder = root / final
    patch = (folder / "verified.patch").read_bytes()
    review.provenance(job, folder, patch)
    provenance = json.loads((folder / "provenance.json").read_text())
    source = artifacts[state["source"]]
    if provenance["source_sha256"] != source:
        raise ValueError("Provenance differs from the submitted source")
    for name in (*searches, final, "challenge"):
        rec = json.loads((root / name / "receipt.json").read_text())
        if (rec["state"] not in engine.CHECKABLE or not rec["checks"] or rec["base"] != job["base"]
                or rec["index_sha256"] != state["inputs"]["decl-index.json"]
                or rec["image"] != job["image"]):
            raise ValueError(f"Wrong {name} receipt")
        if name == final:
            if rec["patch_sha256"] != source or set(rec["changed"]) != set(provenance["authored"]):
                raise ValueError("Author receipt and submitted source differ")
        else:
            start = patch if name == "challenge" else b""
            if rec["input_patch_sha256"] != author.sha(start) or rec["changed"]:
                raise ValueError(f"Wrong {name} starting patch or changed sources")
    if not any(f"{s}/finding.txt" in artifacts for s in searches):
        raise ValueError("No verified initial argument")
    target = job["research"]["target"]
    log = (root / "challenge/proof.log").read_text()
    if (f"verified downstream proof {research.LEMMA} using {target}" not in log.splitlines()
            or not check.axioms_clean(log, [research.LEMMA])):
        raise ValueError("Challenge does not use the reviewed theorem")
    return dict(submission=state["source"], sha256=source, reviewed=author.sha(patch),
                round=state["round"], calls=state["calls"], state=queue.digest(root / "state.json"))


def reviewed(jobs: Path) -> dict:
    """Check the full denominator. A subset of a failed cohort is never a successful batch."""
    plan, left = queue.batch_budget(jobs)
    if not plan or not 1 <= len(plan["assignments"]) <= 3 or (jobs / "STOP").exists():
        raise ValueError("Require an active frozen cohort of one to three jobs")
    rows = {}
    for name in sorted(plan["assignments"]):
        root = jobs / name
        job = queue.read_job(root)
        if not (job.get("live") or job["ref"] == "pinned") or not job.get("contributor"):
            raise ValueError("Require current or pinned main and explicit credit for new files")
        rows[name] = confirm(root, job)
    return dict(batch=queue.digest(jobs / "batch.json"), base=plan["base"], remaining=left,
                first_round=sum(v["round"] == 1 for v in rows.values()), jobs=rows)


def added_imports(original: str, edited: str, tests: set[str]) -> set[str]:
    """Only additive public test imports have an automatic conflict resolution rule."""
    existing = set(original.splitlines())
    extra = set()
    retained = []
    for line in edited.splitlines(keepends=True):
        value = line.rstrip("\n")
        if value not in existing and value.startswith("public import MathFinLibTest."):
            if value in extra or value not in tests or not line.endswith("\n"):
                raise ValueError(f"Unexpected or duplicate test import {value}")
            extra.add(value)
        else:
            retained.append(line)
    if not extra or "".join(retained) != original:
        raise ValueError("The test umbrella changed beyond inserting public imports")
    return extra


def merge_imports(original: str, additions: set[str]) -> str:
    if not additions:
        return original
    old = [ln for ln in original.splitlines() if ln.startswith("public import MathFinLibTest.")]
    if not old or old != sorted(old) or "\n".join(old) not in original:
        raise ValueError("Test imports are not a single ordered block")
    return original.replace("\n".join(old), "\n".join(sorted([*old, *additions])), 1)


def join_sources(members: list[tuple[Path, dict]], inputs: list[bytes], out: Path) -> tuple[dict, bytes]:
    if len(members) != len(inputs) or not 1 <= len(inputs) <= 3:
        raise ValueError("Need one source for each cohort member")
    job = dict(members[0][1])
    job.pop("research")
    for key in ("files", "labels", "entries", "api", "axioms"):
        job[key] = list(dict.fromkeys(x for _, j in members for x in j[key]))
    reserved = set()
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tree = Path(tmp) / "tree"
        subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", author.REPO, tree],
                       timeout=120, check=True)

        def git(*args, data=None):
            return subprocess.check_output(["git", *args], cwd=tree, timeout=90, input=data)

        git("checkout", "-q", "--detach", job["base"])
        umbrella = tree / "MathFinLibTest.lean"
        original = umbrella.read_text()
        additions = set()
        for (_, spec), patch in zip(members, inputs, strict=True):
            if any(job.get(k) != spec.get(k) for k in ("context", "base", "image", "contributor")):
                raise ValueError("Mismatched cohort references or credit")
            if queue.claims(spec) & reserved:
                raise ValueError("Overlapping assignment")
            reserved.update(queue.claims(spec))
            paths = [row.split("\t", 2)[2] for row in
                     git("apply", "--numstat", "-z", "-", data=patch).decode().split("\0") if row]
            integrate.validate(paths, spec["files"])
            if umbrella.name in paths:
                git("apply", "--include=" + umbrella.name, "-", data=patch)
                if umbrella.is_symlink() or not umbrella.is_file():
                    raise ValueError("Invalid test umbrella")
                tests = {"public import " + p[:-5].replace("/", ".") for p in paths
                         if p.startswith("MathFinLibTest/") and p.endswith(".lean")}
                extra = added_imports(original, umbrella.read_text(), tests)
                if additions & extra:
                    raise ValueError("Duplicate public test")
                additions.update(extra)
                umbrella.write_text(original)
            # No ledger, audit generator, generated blueprint or arbitrary conflict resolution.
            git("apply", "--3way", "--index", "--whitespace=error",
                "--exclude=" + umbrella.name, "-", data=patch)
        umbrella.write_text(merge_imports(original, additions))
        git("add", "--", umbrella.name)
        git("diff", "--cached", "--check")
        git("diff", "--exit-code")
        return job, git("diff", "--cached", "--binary", "--full-index")


def rebuild(members: list[tuple[Path, dict]], sources: list[bytes], out: Path) -> bytes:
    job, patch = join_sources(members, sources, out)
    queue.write(out / "source.patch", patch)
    shutil.copyfile(members[0][0] / "issues.json", out / "issues.json")
    return integrate.assemble(job, out, out, patch, members=members)


def qualify(jobs: Path, out: Path) -> None:
    jobs, out = jobs.resolve(), out.resolve()
    if (jobs.is_relative_to(author.REPO) or out.is_relative_to(author.REPO)
            or out.is_relative_to(jobs) or not jobs.is_dir()):
        raise ValueError("Use separate private input and output directories")
    prior = reviewed(jobs)
    if queue.drain(jobs, 0, 0) != 0:
        raise ValueError("Zero-call restart failed")
    with (jobs / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if reviewed(jobs) != prior:
            raise ValueError("The no-call restart changed the review state")
        out.mkdir(mode=0o700, parents=True, exist_ok=False)
        queue.write(out / "inputs.json", json.dumps(prior, indent=2).encode())
        members, sources = [], []
        for name, item in prior["jobs"].items():
            root = jobs / name
            members.append((root, queue.read_job(root)))
            source = (root / item["submission"]).read_bytes()
            if author.sha(source) != item["sha256"]:
                raise ValueError("Changed source")
            sources.append(source)
        combined = rebuild(members, sources, out)
        if reviewed(jobs) != prior:
            raise ValueError("The cohort or main changed during assembly")
        queue.write(out / "joint.patch", combined)
        print("Joint verification complete. Separate values review and CI still required.",
              author.sha(combined))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jobs", type=Path)
    parser.add_argument("output", type=Path)
    interactive.wait_option(parser)
    args = parser.parse_args()
    try:
        with interactive.WaitBudget(args.wait_lean, lambda: False).active():
            qualify(args.jobs, args.output)
    except (ValueError, OSError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as e:
        print("No joint handoff.", e, file=sys.stderr)
        raise SystemExit(3)
