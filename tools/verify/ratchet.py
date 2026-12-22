"""One ratchet for every debt count: it may fall, it may not rise.

Mathlib tracks its technical debt (heartbeat bumps, ``erw``, nolints, …) as counts and
watches the trend. Here each count has a baseline in ``ratchet.json``; ``check`` fails
when a count rises above it, and ``update`` lowers a baseline after an improvement (it
refuses to raise one). This is the single mechanism behind every "do not add more of
X" rule, instead of an exemption list per rule.

Two families of metrics, one file:

* **source** metrics, computed from ``MathFinLib/`` text on the host, checked by
  ``tests/test_ratchet.py`` in the Python gates step;
* **index** metrics, computed from the declaration index (``decl_index.py``), checked
  in ``build.yml`` after ``lake exe mathfinlib_index`` builds it.

    python3 -m tools.verify.ratchet check [--index decl-index.json]
    python3 -m tools.verify.ratchet update [--index decl-index.json]
    python3 -m tools.verify.ratchet show [--index decl-index.json]
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

from . import doc_standard, layers, library, trunk_reach
from .mathfinlib_index import strip_comments

RATCHET_FILE = Path("ratchet.json")
LONG_FILE_LINES = 1500  # Mathlib's `linter.style.longFile` default
LINE_LIMIT = 100  # Mathlib's `linter.style.longLine`

_HEARTBEATS = re.compile(r"\bset_option\s+maxHeartbeats\b")
# A public theorem's signature, up to `:=`, and a `_`-named binder in it: a hypothesis the proof
# never reads, so the theorem states less than it proves (#184 shipped two such).
_PUBLIC_THEOREM = re.compile(
    r"^(?P<mods>(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|public)\s+)*)"
    r"(?:theorem|lemma)\s+\S+(?P<sig>.*?):=", re.S | re.M)
_UNDERSCORE_BINDER = re.compile(r"[({]\s*(_[^\W\d][\w'₀-₉]*(?:\s+_[^\W\d][\w'₀-₉]*)*)\s*:")


def underscore_binders(code: str) -> int:
    """`_`-named binders in the signatures of the public theorems of comment-free `code`."""
    return sum(len(b.group(1).split())
               for m in _PUBLIC_THEOREM.finditer(code) if "private" not in m.group("mods")
               for b in _UNDERSCORE_BINDER.finditer(m.group("sig")))
_WHOLE_MATHLIB = re.compile(r"^(?:public\s+)?import\s+Mathlib\s*$", re.M)


def source_metrics() -> dict[str, int]:
    from .program_tree import islands, load_nodes

    heartbeats = whole = long_files = long_lines = binders = 0
    for p in library.modules():  # aggregators: size and imports are their job
        src = p.read_text(encoding="utf-8")
        code = strip_comments(src)
        heartbeats += len(_HEARTBEATS.findall(code))
        binders += underscore_binders(code)
        whole += bool(_WHOLE_MATHLIB.search(code))
        long_files += src.count("\n") + 1 > LONG_FILE_LINES
        long_lines += sum(len(line) > LINE_LIMIT for line in src.split("\n"))
    nolints = len(json.loads(Path("scripts/nolints.json").read_text(encoding="utf-8")))
    return {
        "max_heartbeats": heartbeats,
        "whole_mathlib_imports": whole,
        "long_files": long_files,
        "long_lines": long_lines,
        "nolints": nolints,
        "underscore_binders": binders,
        # proved blueprint nodes no recorded edge ties to the main tree (tools/verify/program_tree.py)
        "blueprint_islands": len(islands(load_nodes())),
    } | layers.metrics() | doc_standard.coverage(doc_standard.all_docs())


def index_metrics(index_path: str | Path) -> dict[str, int]:
    from .decl_index import DeclIndex

    from .program_tree import load_nodes, place_corpus

    idx = DeclIndex.load(index_path)
    return {
        "private_mathlib_shaped": len(idx.mathlib_shaped_private()),
        "duplicate_statements": sum(len(g) - 1 for g in idx.duplicate_statements()),
        # corpus entries in no relation the program map records (tools/verify/program_tree.py)
        "corpus_off_blueprint": sum(p.kind == "off-map"
                                    for p in place_corpus(idx, load_nodes())),
    } | {k: len(v) for k, v in trunk_reach.offenders(idx).items()} | reach_metrics(index_path)


def reach_metrics(index_path: str | Path) -> dict[str, int]:
    """Chain reach as debt (``tools/verify/chain_reach.py``): the per-mille of finance theorems
    beyond three statement hops of the spine, so R3 may not fall, and the model families
    with no socket."""
    from . import chain_reach, taxonomy

    decls = chain_reach.load(index_path)
    reach = chain_reach.compute(decls)
    metrics = {"families_without_socket": len(set(taxonomy.families()) - reach.sockets)}
    # Keep the historical text-based guard during the transition. Its baseline
    # was measured before Lean supplied statement constants. Compare like with
    # like and apply a separate, equally strict guard to the compiled graph.
    indexed = sum(d.get("type_uses") is not None for d in decls)
    if indexed and indexed != len(decls):
        raise ValueError("declaration index has incomplete statement dependencies")
    if indexed:
        metrics["chain_beyond_r3_indexed_permille"] = round(1000 * (1 - reach.share(3)))
        reach = chain_reach.compute([dict(d, type_uses=None) for d in decls])
    metrics["chain_beyond_r3_permille"] = round(1000 * (1 - reach.share(3)))
    return metrics


def load_baseline() -> dict[str, int]:
    return json.loads(RATCHET_FILE.read_text(encoding="utf-8"))["baseline"]


def current(index: str | None) -> dict[str, int]:
    vals = source_metrics()
    if index:
        vals |= index_metrics(index)
        if "chain_beyond_r3_indexed_permille" not in vals:
            raise ValueError("ratchet requires a compiled declaration index with type_uses")
    return vals


def check(vals: dict[str, int], baseline: dict[str, int]) -> list[str]:
    """Messages for every metric that rose above its baseline."""
    return [f"{k}: {v} > baseline {baseline[k]}" for k, v in vals.items()
            if k in baseline and v > baseline[k]]


def improvements(vals: dict[str, int], baseline: dict[str, int]) -> list[str]:
    return [f"{k}: {v} < baseline {baseline[k]}" for k, v in vals.items()
            if k in baseline and v < baseline[k]]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.ratchet")
    ap.add_argument("cmd", choices=["check", "update", "show"])
    ap.add_argument("--index", help="decl-index.json, for the index metrics")
    args = ap.parse_args(argv)
    vals = current(args.index)
    data = json.loads(RATCHET_FILE.read_text(encoding="utf-8"))
    baseline = data["baseline"]

    if args.cmd == "show":
        for k, v in vals.items():
            print(f"{k:32} {v:6}   baseline {baseline.get(k, '—')}")
        return 0
    if args.cmd == "check":
        rose = check(vals, baseline)
        for m in rose:
            print(f"ratchet: {m}")
        for m in improvements(vals, baseline):
            print(f"ratchet: improved, {m} (run `python3 -m tools.verify.ratchet update`)")
        return 1 if rose else 0
    # update: lower, never raise; record new metrics the first time they are measured
    rose = check(vals, baseline)
    if rose:
        for m in rose:
            print(f"ratchet: refusing to raise {m}")
        return 1
    for k, v in vals.items():
        if k not in baseline or v < baseline[k]:
            baseline[k] = v
    RATCHET_FILE.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n",
                            encoding="utf-8")
    print("ratchet: baseline updated")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
