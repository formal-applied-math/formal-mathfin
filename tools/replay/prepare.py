"""Prepare a named private job from an assignment, local main and its successful CI build."""
from __future__ import annotations

import argparse
from dataclasses import asdict
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from . import author, queue
from tools.verify import blueprint_issues as bi


def references(parent: Path, base: str) -> Path:
    """Share one set of source references with the successful build on main."""
    image = f"ghcr.io/formal-applied-math/mathfinlib-verify:{base}"
    context = parent / base
    if not context.exists():
        runs = json.loads(subprocess.check_output([
            "gh", "run", "list", "--repo", bi.REPO, "--workflow", "build.yml", "--commit", base,
            "--branch", "main", "--status", "success", "--json", "databaseId,headSha"], timeout=300))
        run = next((r["databaseId"] for r in runs if r["headSha"] == base), None)
        if not run:
            raise RuntimeError("Main has no successful build at this commit yet")
        parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as tmp:
            refs = Path(tmp) / "refs"
            subprocess.run(["gh", "run", "download", str(run), "--repo", bi.REPO, "-n",
                            "decl-index", "-D", refs], check=True, timeout=1800)
            if subprocess.run(["docker", "pull", image], timeout=2 * 3600).returncode:
                raise RuntimeError(f"Docker cannot pull the image of {base[:12]}. Publishing it takes a few "
                                   "minutes longer than main's build")
            cmd = ["docker", "run", "--rm", "--network=none", "--pull=never", "--entrypoint=tar",
                   image, "-C", "/app/.lake/packages", "-cf", "-", "mathlib/Mathlib",
                   "BrownianMotion/BrownianMotion"]
            with subprocess.Popen(cmd, stdout=subprocess.PIPE) as src:
                try:
                    subprocess.run(["tar", "-C", refs, "-xf", "-"], stdin=src.stdout, check=True, timeout=1800)
                    if src.wait(timeout=60):
                        raise RuntimeError("Could not extract pinned source references")
                finally:
                    src.kill()
            refs.rename(context)
    return context


def tracker() -> bytes:
    data = [dict(asdict(i), labels=sorted(i.labels)) for i in bi.fetch_issues()]
    return json.dumps(data, ensure_ascii=False).encode()


def prepare(parent: Path, assignment: Path, *, pin: bool = False) -> Path:
    if parent.is_relative_to(author.REPO):
        raise ValueError("Choose a private workspace outside the checkout")
    job = json.loads((assignment / "job.json").read_text())
    base = subprocess.check_output(["git", "rev-parse", "origin/main"], cwd=author.REPO,
                                   text=True, timeout=60).strip()
    if job.get("base", base) != base or not queue.current(dict(base=base, ref="origin/main", live=True)):
        raise ValueError("Assignment or local origin/main is stale")
    image = f"ghcr.io/formal-applied-math/mathfinlib-verify:{base}"
    parent.mkdir(mode=0o700, exist_ok=True, parents=True)
    jobs = parent / "jobs"
    jobs.mkdir(mode=0o700, exist_ok=True)
    dest = jobs / assignment.name
    if dest.exists():
        raise FileExistsError(f"Use a new job name, preserving {dest}")
    context = references(parent, base)
    job.update(base=base, image=image, ref="pinned" if pin else "origin/main", context=str(context),
               live=not pin)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        root = Path(tmp) / "input"
        root.mkdir(mode=0o700)
        for name in ("task.txt", "Consumer.lean", "interface.txt", "feedback.txt", "source.patch"):
            if (assignment / name).is_file():
                shutil.copyfile(assignment / name, root / name)
        (root / "job.json").write_text(json.dumps(job, indent=2) + "\n")
        (root / "issues.json").write_bytes(tracker())
        queue.read_job(root)
        if not queue.current(job):
            raise RuntimeError("Main changed during preparation")
        root.rename(dest)
    return dest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("assignment", type=Path)
    parser.add_argument("--pin", action="store_true",
                        help="keep this base while main moves, and recheck before any handoff")
    args = parser.parse_args()
    print(prepare(args.workspace.resolve(), args.assignment.resolve(), pin=args.pin))
