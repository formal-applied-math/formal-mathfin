"""Migrate an active checkout to the MathFinLib package and namespace.

Run apply on an old-layout checkout to move tracked sources and rewrite their references.
Use rewrite after rebasing a branch whose files are already in the new layout. The stray
check reports old paths and references that still need migration. Past records and the
verification ledger are preserved. Regenerate the derived data and verify the corpus after
the source migration.
"""

from __future__ import annotations

import argparse
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MOVES = {
    "MathFin": "MathFinLib",
    "MathFin.lean": "MathFinLib.lean",
    "MathFinExamples": "MathFinLibExamples",
    "MathFinExamples.lean": "MathFinLibExamples.lean",
    "MathFinFrontier": "MathFinLibFrontier",
    "MathFinFrontier.lean": "MathFinLibFrontier.lean",
    "MathFinTest": "MathFinLibTest",
    "MathFinTest.lean": "MathFinLibTest.lean",
    "MathFinTools": "MathFinLibTools",
    "mathfin.toml": "mathfinlib.toml",
    "tools/verify/mathfin_index.py": "tools/verify/mathfinlib_index.py",
}
# These Hub files were replaced by the source-pinned dataset export.
LEGACY_HUB_FILES = {"formal-mathfin-theorems.jsonl", "build_dataset.py"}

HISTORICAL_DIRS = ("docs/archive/", "docs/plans/", "docs/specs/", "docs/releases/")
PRESERVED_FILES = {
    "docs/migration-v3.md",
    "docs/research-problems/attempts.jsonl",
    "tools/verify/migrate_mathfinlib.py",
    "tools/verify/move_v2.json",
    "tools/verify/move_v2.py",
    "verification_ledger.json",
}
NAMES = {
    "Formal MathFin": "MathFinLib",
    "MathFinConfig": "MathFinLibConfig",
    "MathFinExamples": "MathFinLibExamples",
    "MathFinFrontier": "MathFinLibFrontier",
    "MathFinTest": "MathFinLibTest",
    "MathFinTools": "MathFinLibTools",
    "MathFin": "MathFinLib",
    "formal-mathfin-theorems": "mathfinlib-theorems",
    "formal-mathfin": "mathfinlib",
    "docker-lean-repl-1": "mathfinlib-lean-repl-1",
    "docker-verify:latest": "mathfinlib-verify:latest",
    "mathfin-verify": "mathfinlib-verify",
    "mathfin-lean-lsp": "mathfinlib-lean-lsp",
    "mathfin-lean-repl": "mathfinlib-lean-repl",
    "mathfin-ledger": "mathfinlib-ledger",
    "mathfin-prepush": "mathfinlib-prepush",
    "mathfin-corpus": "mathfinlib-corpus",
    "mathfin": "mathfinlib",
}
# Exact names and owned configuration/tool prefixes. The escaped line starts cover
# Lean snippets stored in JSON and quoted YAML. The old Foundry import in a
# regression test names an actual historical external package.
COMPLETE = "|".join(re.escape(name) for name in sorted(NAMES, key=len, reverse=True))
OLD_NAME = re.compile(
    rf"(?:(?<!\w)|(?<=\\n)|(?<=\\t)|(?<=\\r)|(?<=\\0))"
    rf"(?:(?P<complete>{COMPLETE})(?!\w)|(?P<prefix>MATHFIN_|mathfin_(?!foundry\b)))"
)


def rewrite_text(contents: str) -> str:
    """Rewrite names as tokens, including their occurrences in snippets and paths."""
    return OLD_NAME.sub(
        lambda match: NAMES[match["complete"]] if match["complete"] else (
            "MATHFINLIB_" if match["prefix"] == "MATHFIN_" else "mathfinlib_"
        ),
        contents,
    )


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def checkout_files() -> list[str]:
    return sorted(set(filter(None, git(
        "ls-files", "-z", "--cached", "--others", "--exclude-standard"
    ).split("\0"))))


def active_paths() -> list[str]:
    return [
        name for name in checkout_files()
        if ROOT.joinpath(name).is_file() and name not in PRESERVED_FILES
        and not name.startswith(HISTORICAL_DIRS)
        and not name.startswith("docs/research-problems/audit-")
        and not name.startswith("docs/research-problems/candidates-")
    ]


def move() -> int:
    planned = []
    for old, new in MOVES.items():
        if ROOT.joinpath(old).exists():
            if ROOT.joinpath(new).exists():
                raise SystemExit(f"Both {old} and {new} exist. Resolve their paths before apply.")
            planned.append((old, new))
    for old, new in planned:
        git("mv", "--", old, new)
    return len(planned)


def rewrite() -> int:
    count = 0
    for name in active_paths():
        path = ROOT / name
        try:
            before = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        after = rewrite_text(before)
        if before != after:
            path.write_text(after, encoding="utf-8")
            count += 1
    return count


def stray() -> int:
    found = 0
    for old in MOVES:
        if ROOT.joinpath(old).exists():
            print(f"path {old}")
            found += 1
    for name in active_paths():
        try:
            lines = ROOT.joinpath(name).read_text(encoding="utf-8").splitlines()
        except UnicodeDecodeError:
            continue
        for number, line in enumerate(lines, start=1):
            if match := OLD_NAME.search(line):
                print(f"{name}:{number}: {match[0]}")
                found += 1
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("apply", "rewrite", "stray"))
    action = parser.parse_args().action
    if action == "stray":
        return int(stray() != 0)
    if action == "apply":
        print(f"Moved {move()} paths.")
    print(f"Rewrote {rewrite()} files.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
