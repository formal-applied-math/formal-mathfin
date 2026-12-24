"""Snapshots of one commit, what an agent changed in one, and what a commit of main offers to read."""
from __future__ import annotations

from dataclasses import asdict
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

from tools.verify import blueprint_issues as bi

REPO = Path(__file__).resolve().parents[2]


def write(path: Path, data: bytes) -> None:
    """The whole file or nothing, also after a power cut or on a full disk."""
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    tmp.replace(path)


def snapshot(base: str, dest: Path) -> None:
    """The files of a commit, without its history."""
    archive = subprocess.check_output(["git", "archive", "--format=tar", base], cwd=REPO, timeout=300)
    dest.mkdir()
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        files.extractall(dest, filter="data")


def files(root: Path) -> dict[str, bytes]:
    """Every file with its content. A link could lead out of the folder, so it is refused."""
    found = {}
    for path in root.rglob("*"):
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise ValueError(f"Unsafe file {path.relative_to(root)}. Delete it")
        if path.is_file():
            found[path.relative_to(root).as_posix()] = path.read_bytes()
    return found


def difference(before: Path, after: Path) -> tuple[list[str], bytes]:
    """The changed paths and the patch between two folders that lie next to each other."""
    old, new = files(before), files(after)
    done = subprocess.run(["git", "diff", "--no-index", "--no-ext-diff", "--no-textconv", "--binary", "--no-prefix", "--",
                           before.name, after.name], cwd=before.parent, capture_output=True, timeout=300)
    if done.returncode not in (0, 1):
        raise RuntimeError(done.stderr.decode())
    return sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k)), done.stdout


def apply_patch(src: Path, patch: bytes) -> None:
    # Under a parent checkout, git would skip every path outside the current folder without a word.
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(src.resolve().parent))
    subprocess.run(["git", "apply", "-p1", "--whitespace=nowarn", "-"], input=patch, cwd=src, env=env, check=True,
                   timeout=300)


def image(base: str) -> str:
    return f"ghcr.io/formal-applied-math/mathfinlib-verify:{base}"


def has_image(base: str) -> bool:
    """Docker's own answer. A daemon that is down says nothing about the image."""
    done = subprocess.run(["docker", "image", "inspect", image(base)], capture_output=True, text=True, timeout=60)
    if done.returncode and "no such image" not in done.stderr.lower():
        raise RuntimeError(f"Docker does not answer. {done.stderr.strip()[:200]}")
    return done.returncode == 0


def index_of(base: str, dest: Path) -> None:
    """The declaration index of main's build at this commit."""
    runs = json.loads(subprocess.check_output([
        "gh", "run", "list", "--repo", bi.REPO, "--workflow", "build.yml", "--commit", base, "--branch", "main",
        "--status", "success", "--json", "databaseId,headSha"], timeout=300))
    run = next((r["databaseId"] for r in runs if r["headSha"] == base), None)
    if not run:
        raise RuntimeError("Main has no successful build at this commit yet")
    subprocess.run(["gh", "run", "download", str(run), "--repo", bi.REPO, "-n", "decl-index", "-D", dest], check=True,
                   timeout=1800)


def references(parent: Path, base: str) -> Path:
    """The declaration index of main's build at this commit, and the sources of its pinned packages."""
    context = parent / base
    if context.exists():
        return context
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        refs = Path(tmp) / "refs"
        index_of(base, refs)
        if subprocess.run(["docker", "pull", image(base)], timeout=2 * 3600).returncode:
            raise RuntimeError(f"Docker cannot pull the image of {base[:12]}. Publishing it takes a few minutes longer "
                               "than main's build")
        cmd = ["docker", "run", "--rm", "--network=none", "--pull=never", "--entrypoint=tar", image(base), "-C",
               "/app/.lake/packages", "-cf", "-", "mathlib/Mathlib", "BrownianMotion/BrownianMotion"]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE) as packed:
            try:
                subprocess.run(["tar", "-C", refs, "-xf", "-"], stdin=packed.stdout, check=True, timeout=1800)
                if packed.wait(timeout=60):
                    raise RuntimeError("Could not copy the pinned packages out of the image")
            finally:
                packed.kill()
        refs.rename(context)
    return context


def tracker() -> bytes:
    """Today's issues and pull requests, as ``blueprint_issues check --issues`` reads them."""
    return json.dumps([dict(asdict(i), labels=sorted(i.labels)) for i in bi.fetch_issues()], ensure_ascii=False).encode()
