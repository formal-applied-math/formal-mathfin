"""Recheck a source patch on a fresh assignment without inheriting reviews or calling a model."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from . import author, integrate, queue, research


def transplant(job: dict, patch: bytes, out: Path) -> bytes:
    """Try a three-way application only in a disposable clone. Never resolve conflicts."""
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tree = Path(tmp) / "trial"
        subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout",
                        author.REPO, tree], check=True, timeout=120)

        def git(*args, data=None):
            return subprocess.check_output(["git", *args], cwd=tree, input=data, timeout=120)

        git("checkout", "--quiet", "--detach", job["base"])
        paths = git("apply", "--numstat", "-z", "-", data=patch)
        files = [v.split("\t", 2)[2] for v in paths.decode().split("\0") if v]
        integrate.validate(files, job["files"])
        git("apply", "--index", "--3way", "--whitespace=error", "-", data=patch)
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
    args = cli.parse_args()
    recheck(args.assignment.resolve(), args.source.resolve(), args.output.resolve())
