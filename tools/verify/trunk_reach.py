"""How much of the library grows from the pricing functional.

The one-trunk plan (``docs/specs/2026-11-07-one-trunk-design.md``) asks that everything the
library calls a price reaches the pricing functional. This module measures it from the
declaration index and the table in ``tools/verify/trunk.toml``:

* ``pricing_names_unclassified`` — public definitions with pricing names missing from the table;
* ``prices_off_trunk`` — price definitions whose definition does not reach the trunk;
* ``price_entries_off_trunk`` — corpus entries whose proof reaches a price definition but
  not the trunk;
* ``pricing_devices_unbridged`` — parallel pricing devices with no proved instance theorem;
* ``concept_duplicates`` — encodings of one concept with no theorem tying them to the
  canonical one.

Each is a ratchet count (``tools/verify/ratchet.py``): it may fall and may not rise.

    python3 -m tools.verify.trunk_reach decl-index.json [--list]
"""

from __future__ import annotations

import argparse
import re
import tomllib
from pathlib import Path

from .corpus import iter_entries
from .decl_index import DeclIndex
from .mathfinlib_index import cited_constants, declaration_index

TRUNK_TOML = Path(__file__).with_name("trunk.toml")


def load_table(path: Path = TRUNK_TOML) -> dict:
    raw = tomllib.loads(path.read_text(encoding="utf-8"))
    return dict(anchors=frozenset(raw["trunk"]["anchors"]), prices=list(raw["prices"]["names"]),
                devices=raw.get("device", []), duplicates=raw.get("duplicate", []),
                roles=raw.get("roles", {}))


class Reach:
    """The transitive dependencies of declarations, memoised."""

    def __init__(self, idx: DeclIndex) -> None:
        self.idx = idx
        self.memo: dict[str, frozenset[str]] = {}

    def closure(self, name: str) -> frozenset[str]:
        if name in self.memo:
            return self.memo[name]
        seen: set[str] = set()
        stack = [name]
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            if x != name and x in self.memo:
                seen |= self.memo[x]
                continue
            d = self.idx.decls.get(x)
            stack.extend(d.uses if d else ())
        self.memo[name] = frozenset(seen)
        return self.memo[name]


# Apply to the final component only. Include snake case, the usual camel case
# and the linear-map suffix. Names alone never certify a valuation.
_PRICE_NAME = re.compile(
    r"(?:(?:Price|Premium|Quote|Value)|(?:^|_)(?:price|value|premium|quote))(?:$|[A-Z_ₗ0-9])"
)


def unclassified(idx: DeclIndex, table: dict) -> list[str]:
    classified = set(table["anchors"]) | set(table["prices"])
    classified.update(d["name"] for d in table["devices"])
    for group in table["duplicates"]:
        classified.update(group["members"])
    roles = {name for group in table.get("roles", {}).values() for name in group}
    candidates = {d.name for d in idx.decls.values()
                  if d.kind == "def" and not d.private and d.name.startswith("MathFinLib.")
                  and _PRICE_NAME.search(d.name.rsplit(".", 1)[-1])}
    # Also reject stale classifications, including projections invisible to
    # the textual source index.
    return sorted((candidates - classified - roles) | (roles - candidates))


def device_roots(reach: Reach, table: dict) -> tuple[set[str], list[str]]:
    """Close over proved representations, starting with independent anchors.

    A theorem mentioned only in a proof, an unrelated theorem, and a cycle of
    devices certify nothing. Statement occurrences are a necessary check, not
    a substitute for reading the theorem and its hypotheses.
    """
    idx = reach.idx
    pending = {d["name"]: d for d in table["devices"]}
    roots = (set(table["anchors"]) & idx.decls.keys()) - pending.keys()
    known = roots | set(table["prices"]) | pending.keys()
    while pending:
        ready = set()
        for name, device in pending.items():
            thm = idx.decls.get(device["instance"])
            target = device["target"]
            if (name in idx.decls and target in known and target != name
                    and thm and thm.kind == "theorem" and thm.type_uses is not None
                    and name in thm.type_uses and target in thm.type_uses
                    and reach.closure(target) & roots):
                ready.add(name)
        if not ready:
            break
        roots.update(ready)
        for name in ready:
            del pending[name]
    return roots, sorted(pending)


def unlinked_encodings(idx: DeclIndex, table: dict) -> list[str]:
    """Check both ends in one statement, with explicit one-step specializations."""
    users = idx.used_by
    missing = []
    for group in table["duplicates"]:
        canonical = group["canonical"]
        for name in group["members"]:
            endpoint = group.get("via", {}).get(name, name)
            # A specialization must directly use the underlying definition.
            if endpoint != name and (endpoint not in group["members"]
                                     or endpoint not in idx.decls
                                     or name not in idx.decls[endpoint].uses):
                missing.append(f"{group['concept']}: {name}")
                continue
            if name not in idx.decls or not any(
                (thm := idx.decls.get(user)) and thm.kind == "theorem"
                and thm.type_uses and endpoint in thm.type_uses and canonical in thm.type_uses
                for user in users.get(endpoint, ())
            ):
                missing.append(f"{group['concept']}: {name}")
    return missing


def offenders(idx: DeclIndex, table: dict | None = None) -> dict[str, list[str]]:
    """The declarations and entries behind each count, by count."""
    table = load_table() if table is None else table
    reach = Reach(idx)
    anchors, devices = device_roots(reach, table)
    off_prices = [p for p in table["prices"] if p not in idx.decls or not reach.closure(p) & anchors]
    price_set = set(table["prices"]) | {d["name"] for d in table["devices"]}
    source = declaration_index()
    off_entries = []
    for _, t in iter_entries():
        cited = cited_constants(t.get("code", {}).get("lean", ""), source)
        closure: set[str] = set()
        for c in cited:
            closure |= reach.closure(c)
        if closure & price_set and not closure & anchors:
            off_entries.append(t["id"])

    dups = unlinked_encodings(idx, table)
    return {"pricing_names_unclassified": unclassified(idx, table),
            "prices_off_trunk": off_prices, "price_entries_off_trunk": off_entries,
            "pricing_devices_unbridged": devices, "concept_duplicates": dups}


def metrics(index_path: str | Path) -> dict[str, int]:
    return {k: len(v) for k, v in offenders(DeclIndex.load(index_path)).items()}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.trunk_reach")
    ap.add_argument("index")
    ap.add_argument("--list", action="store_true", help="list the offenders behind each count")
    args = ap.parse_args(argv)
    for k, v in offenders(DeclIndex.load(args.index)).items():
        print(f"{k:28} {len(v)}")
        if args.list:
            for x in v:
                print(f"    {x}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
