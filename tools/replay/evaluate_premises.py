"""Replay premise search on the declarations available before each public theorem."""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import cache
import json
from pathlib import Path

from .premises import Premises, proof_refs
from tools.verify.decl_index import DeclIndex
from tools.verify.library import imports, module_path
from tools.verify.mathfinlib_index import strip_comments

SPLITS = {"development": {"Contracts", "Pricing", "Probability", "Models"},
          "reserved": {"Insurance", "Risk", "Markets", "Choice"}}


def examples(root: Path, model: Premises, families: set[str]):
    modules = defaultdict(set)
    for name, d in model.public.items():
        if getattr(d, "type_uses", None) is None:
            raise ValueError("Use the checkout and compiled index that record type_uses")
        modules[d.module].add(name)

    @cache
    def available(module: str, exports: bool) -> frozenset[str]:
        text = strip_comments(module_path(module, root).read_text())
        if exports and "module" in text.splitlines():
            text = "\n".join(s for s in text.splitlines() if s.lstrip().startswith("public "))
        names = set()
        for parent in imports(text):
            if parent.startswith("MathFinLib."):
                names.update(modules.get(parent, ()))
                names.update(available(parent, True))
        return frozenset(names)

    for mod in sorted(modules):
        family = mod.split(".")[1]
        if family not in families:
            continue
        earlier = set(available(mod, False))
        lines = defaultdict(set)
        for name in modules[mod]:
            lines[model.public[name].line].add(name)
        for line in sorted(lines):
            for name in sorted(lines[line]):
                d = model.public[name]
                eligible = earlier - set(d.type_uses)
                if line <= 0 or name in eligible:
                    raise ValueError(f"Cannot establish the declaration order at {name}")
                gold = proof_refs(d) & eligible
                other = gold - modules[mod]
                rankings = model.rank(d.type, d.type_uses, eligible, mod) if gold else ([], [], [])
                yield dict(name=name, family=family, gold=sorted(gold), external=sorted(other),
                           similarity=rankings[0], local=rankings[1], neighbours=rankings[2])
            earlier.update(lines[line])


def summary(rows: list[dict]) -> dict:
    def evaluate(key):
        subset = [x for x in rows if x[key]]
        result = {"queries": len(subset)}
        if not subset:
            return result
        for order in ("similarity", "local", "neighbours"):
            found = [len(set(x[order]) & set(x[key])) for x in subset]
            result[order] = dict(hits=sum(k > 0 for k in found),
                                 recall=sum(k / len(x[key]) for k, x in zip(found, subset)) / len(found))
        return result
    return dict(total=len(rows), all=evaluate("gold"), external=evaluate("external"))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("index", type=Path)
    cli.add_argument("split", choices=SPLITS)
    cli.add_argument("--root", type=Path, default=Path.cwd())
    cli.add_argument("--results", type=Path, help="Keep the rankings and reference sets")
    args = cli.parse_args()
    model = Premises(DeclIndex.load(args.index))
    rows = list(examples(args.root, model, SPLITS[args.split]))
    if args.results:
        args.results.write_text("".join(json.dumps(x) + "\n" for x in rows))
    print(json.dumps({family: summary([x for x in rows if x["family"] == family])
                      for family in sorted(SPLITS[args.split])} | {"total": summary(rows)}, indent=2))


if __name__ == "__main__":
    main()
