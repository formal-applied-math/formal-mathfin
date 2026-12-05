"""The American-put tower move (issues #218, #219).

Moves the modules of `MathFin/Models/BlackScholes/American/` to the layout the maintainer chose:
the general parabolic toolkit leaves the put's `Boundary/` for `Probability/Analysis/Parabolic/`
(in namespace `MathFin`), and the flat `Stopping/` folder splits by role (`Brownian/`, `Value/`,
`Grid/`, `Heat/`, `Classical/`, `Verification/`, `Canonical/`), the `Actual*` files taking the
`canonical*` word of the declarations they hold. The map is `move_american.json`, old module →
new module, fixed once, so the same script rebases a branch cut before the move:

    python3 -m tools.verify.move_american apply     # git mv + rewrite, on a tree still in the old layout
    python3 -m tools.verify.move_american rewrite   # rewrite only: a rebased branch's new files and snippets

The move changes no declaration name. Module names change; the rewriting is `move_v2`'s (import
lines, module names written out in prose, file paths), applied with this map. The map file and this
script are left as they are.
"""

from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path

from tools.verify.move_v2 import SKIP, TEXT, _path, rewriter

ROOT = Path(__file__).resolve().parents[2]
MAP = Path(__file__).with_name("move_american.json")
OWN = ("tools/verify/move_american.json", "tools/verify/move_american.py")


def load_map() -> dict[str, str]:
    return json.loads(MAP.read_text(encoding="utf-8"))


def tracked() -> list[Path]:
    out = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True,
                         check=True).stdout.split("\n")
    return [ROOT / p for p in out if p and Path(p).suffix in TEXT and p not in OWN
            and not any(p.startswith(s) or p == s.rstrip("/") for s in SKIP)]


def rewrite(mp: dict[str, str]) -> int:
    go, n = rewriter(mp), 0
    for f in tracked():
        if not f.exists():
            continue
        old = f.read_text(encoding="utf-8")
        new = go(old)
        if new != old:
            f.write_text(new, encoding="utf-8")
            n += 1
    return n


def apply(mp: dict[str, str]) -> None:
    moves = {o: n for o, n in mp.items() if o != n}
    for old, new in sorted(moves.items()):
        src = ROOT / "MathFin" / (_path(old) + ".lean")
        dst = ROOT / "MathFin" / (_path(new) + ".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "mv", str(src), str(dst)], cwd=ROOT, check=True)
    print(f"moved {len(moves)} modules; rewrote {rewrite(mp)} files")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.move_american")
    ap.add_argument("action", choices=["apply", "rewrite"])
    args = ap.parse_args(argv)
    mp = load_map()
    if args.action == "apply":
        apply(mp)
    else:
        print(f"rewrote {rewrite(mp)} files")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
