"""What a CI job depends on, as a hash: a job whose inputs were already accepted is not repeated.

The ledger does this for benchmark entries (``ledger.py``). This module does it for three jobs:

* ``comparator``: each entry the comparator judges, with a hash of its config, its Challenge and
  Solution, every module of this repository they reach, the toolchain, the dependency pins, the
  lakefile and ``comparator.yml``. Comments are left out, as in the ledger.
* ``tree``: every tracked file except ``verification_ledger.json``. When the bot commits the rows a
  build has just verified, the tree is the one that build accepted.
* ``image``: the files ``docker/Dockerfile.verify`` copies.

Pure stdlib.

    python3 -m tools.verify.ci_inputs comparator    # JSON list: id, config, key
    python3 -m tools.verify.ci_inputs stale         # how many entries need a new ledger row
    python3 -m tools.verify.ci_inputs tree
    python3 -m tools.verify.ci_inputs image
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

from . import ledger, library

REPO = Path(__file__).resolve().parents[2]
LEDGER = "verification_ledger.json"
COMPARATOR_FILES = ("lean-toolchain", "lakefile.lean", ".github/workflows/comparator.yml")
IMAGE_PATHS = (
    "MathFinLib", "MathFinLib.lean", "MathFinLibExamples", "MathFinLibExamples.lean",
    "MathFinLibTest", "MathFinLibTest.lean", "MathFinLibFrontier", "MathFinLibFrontier.lean",
    "MathFinLibTools", "Palomar", "Catedra", "lakefile.lean", "lake-manifest.json",
    "lean-toolchain", "docker/Dockerfile.verify", ".dockerignore", "pyproject.toml", "mathfinlib.toml",
    "tools", "benchmarks",
)


def _sha(data: str) -> str:
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def closure(roots: list[str], root: Path = REPO) -> dict[str, str]:
    """Every module of this repository that `roots` reach, with its digest. Imports that name no
    file here are dependencies, which the manifest pins."""
    seen: dict[str, str] = {}
    todo = list(roots)
    while todo:
        name = todo.pop()
        path = library.module_path(name, root)
        if name in seen or not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        seen[name] = ledger.module_digest(text)
        todo.extend(library.imports(text))
    return seen


def comparator_entries(root: Path = REPO) -> list[dict[str, str]]:
    """The entries with a solution. One without is still open: it is named on stderr."""
    shared = [_sha((root / f).read_text(encoding="utf-8")) for f in COMPARATOR_FILES]
    shared.append(hashlib.sha256(ledger._pin_bytes(root / "lake-manifest.json")).hexdigest())
    out = []
    for path in [*sorted((root / "Palomar").glob("*/comparator.json")),
                 *sorted((root / "comparator").glob("*.json"))]:
        text = path.read_text(encoding="utf-8")
        cfg = json.loads(text)
        challenge, solution = cfg["challenge_module"], cfg["solution_module"]
        if not library.module_path(solution, root).is_file():
            if not challenge.startswith("MathFinLibFrontier.") or not library.module_path(challenge, root).is_file():
                raise FileNotFoundError(f"{path.relative_to(root)}: no solution module {solution}")
            print(f"{path.relative_to(root)}: no solution yet ({solution})", file=sys.stderr)
            continue
        modules = closure([challenge, solution], root)
        if challenge not in modules:
            raise FileNotFoundError(f"{path.relative_to(root)}: no file for {challenge}")
        name = path.parent.name if path.name == "comparator.json" else path.stem
        key = _sha(json.dumps([text, shared, sorted(modules.items())]))
        out.append({"id": name, "config": str(path.relative_to(root)), "key": key})
    return out


def _ls_tree(*paths: str) -> list[str]:
    return subprocess.run(["git", "ls-tree", "-r", "HEAD", "--", *paths], cwd=REPO, check=True,
                          capture_output=True, text=True).stdout.splitlines()


def tree_key(lines: list[str]) -> str:
    return _sha("\n".join(ln for ln in lines if ln.split("\t", 1)[1] != LEDGER))


def stale_count() -> int:
    _, stale, missing = ledger.classify(ledger.InputHasher(), ledger.load_ledger())
    return len(stale) + len(missing)


def main() -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").split("\n", 1)[0])
    ap.add_argument("what", choices=["comparator", "stale", "tree", "image"])
    what = ap.parse_args().what
    if what == "comparator":
        print(json.dumps(comparator_entries()))
    elif what == "stale":
        print(stale_count())
    elif what == "tree":
        print(tree_key(_ls_tree()))
    else:
        print(tree_key(_ls_tree(*IMAGE_PATHS)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
