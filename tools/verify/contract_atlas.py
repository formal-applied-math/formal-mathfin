"""The contract atlas: a hundred contracts of the field, and what the library writes and prices.

``docs/contracts.toml`` lists the contracts the library's formalization is organized around
(``docs/specs/2026-12-04-contract-atlas-design.md``), in eleven classes by the structure of what
they pay. Each row says whether the payoff language writes the contract today, which ``Contract``
or ``Payoff`` definitions write it, what the library already proves about it, the theorems it
should hold, and the blueprint nodes it hangs from.

This module holds the atlas to the sources and reads the contract × family matrix off the
declaration index:

* ``check`` — every row is well formed; every ``Contract``- or ``Payoff``-valued definition in
  ``MathFinLib/`` sits in a row (``lean``) or in the list of payoff helpers; every name a row cites
  exists; every node label is a proved node, a frontier node, or marked ``new:``.
* ``matrix`` — for each row, the theorems whose statement names one of its definitions together
  with the pricing functional (``Market.price``, ``Contract.value``, ``Market.priceAt``,
  ``Market.americanPrice``), by the model family of the module that proves them; a theorem in a
  module of no family prices the contract in every market.

    python3 -m tools.verify.contract_atlas check
    python3 -m tools.verify.contract_atlas matrix decl-index.json
"""

from __future__ import annotations

import argparse
import re
import tomllib
from collections import defaultdict
from functools import cache
from pathlib import Path

from . import library, taxonomy
from .decl_index import DeclIndex
from .mathfinlib_index import (_DECL_RE, _END_RE, _MUTUAL_RE, _NAMESPACE_RE, _SECTION_RE,
                            declaration_index, strip_comments)

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "docs" / "contracts.toml"
BLUEPRINT = ROOT / "MathFinLib" / "Blueprint.lean"
FRONTIER = ROOT / "docs" / "blueprint_frontier.toml"

STATUSES = {
    "W": "written as a Contract or Payoff definition",
    "E": "expressible now with the existing constructors",
    "U": "expressible once the reading is an observed underlying tied by a model bundle",
    "V": "needs a value node (a payoff of prices at a date)",
    "X": "needs an exercise right over an interval",
    "P": "needs a continuous path functional",
    "A": "needs the amount read at the random payment date",
    "H": "written with payAtHit, whose integrability is not yet a theorem",
}

PRICING = ("MathFinLib.Market.price", "MathFinLib.Contracts.Contract.value", "MathFinLib.Market.priceAt",
           "MathFinLib.Market.americanPrice")
GENERAL = "every market"

_NODE_RE = re.compile(r'blueprint\s+"([a-z]+:[a-z0-9-]+)"')
_TOKEN_END = r"(?![\w.'])"


def load(path: Path = ATLAS) -> dict:
    """The atlas: ``classes`` in order, ``contracts`` by row, ``helpers``."""
    raw = tomllib.loads(path.read_text(encoding="utf-8"))
    return dict(classes=raw.get("class", []), contracts=raw.get("contract", []),
                helpers=raw.get("helpers", {}).get("names", []))


# --------------------------------------------------------------- the sources


def _codomain(sig: str) -> str:
    """The final codomain of a signature: the text after its last top-level `:` and then after
    its last top-level `→`."""
    depth, colon = 0, -1
    for i, ch in enumerate(sig):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and sig[i + 1:i + 2] != "=":
            colon = i
    typ = sig[colon + 1:] if colon >= 0 else ""
    depth, arrow = 0, -1
    for i, ch in enumerate(typ):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "→" and depth == 0:
            arrow = i
    return typ[arrow + 1:].strip()


def _signature(lines: list[str], start: int, head: str) -> str:
    """A declaration's signature: from its name to its top-level `:=`, `where` or first `|`."""
    out: list[str] = []
    depth = 0
    text = head
    i = start
    while True:
        for j, ch in enumerate(text):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth -= 1
            elif depth == 0 and text.startswith(":=", j):
                out.append(text[:j])
                return " ".join(out)
        if depth == 0 and re.search(r"\swhere\s*$", text):
            out.append(text.rsplit("where", 1)[0])
            return " ".join(out)
        out.append(text)
        i += 1
        if i >= len(lines) or (depth == 0 and lines[i].lstrip().startswith("|")):
            return " ".join(out)
        text = lines[i]


def _file_contract_defs(path: Path) -> dict[str, str]:
    """The `def`s and `abbrev`s of one file whose final codomain is `Contract …` or `Payoff …`."""
    stack: list[tuple[str, list[str]]] = []
    lines = strip_comments(path.read_text(encoding="utf-8")).splitlines()
    out: dict[str, str] = {}
    for n, line in enumerate(lines):
        if m := _NAMESPACE_RE.match(line):
            stack.append(("namespace", m.group(1).split(".")))
            continue
        if m := _SECTION_RE.match(line):
            stack.append(("section", m.group(1).split(".") if m.group(1) else []))
            continue
        if _MUTUAL_RE.match(line):
            stack.append(("mutual", []))
            continue
        if m := _END_RE.match(line):
            target = m.group(1).split(".") if m.group(1) else []
            closed: list[str] = []
            while stack:
                _kind, comps = stack.pop()
                closed = comps + closed
                if closed == target or not target:
                    break
            continue
        m = _DECL_RE.match(line)
        if not m or m.group("kind") not in ("def", "abbrev") or "private" in m.group("mods").split():
            continue
        name = m.group("name")
        sig = _signature(lines, n, line[m.end("name"):])
        if not re.match(r"(Contract|Payoff)\b", _codomain(sig)):
            continue
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            prefix = [c for k, comps in stack if k == "namespace" for c in comps]
            full = ".".join(prefix + [name])
        out[full] = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
    return out


@cache
def contract_defs() -> dict[str, str]:
    """Every public `Contract`- or `Payoff`-valued definition in `MathFinLib/`, with its file."""
    out: dict[str, str] = {}
    for path in library.modules(aggregators=False):
        out.update(_file_contract_defs(path))
    return out


def blueprint_labels() -> tuple[set[str], set[str]]:
    """The proved node labels (tags in `MathFinLib/Blueprint.lean`) and the frontier labels."""
    proved = set(_NODE_RE.findall(BLUEPRINT.read_text(encoding="utf-8")))
    frontier = {n["label"] for n in
                tomllib.loads(FRONTIER.read_text(encoding="utf-8")).get("node", [])}
    return proved, frontier


# ------------------------------------------------------------------- checks


def check(atlas: dict | None = None, defs: dict[str, str] | None = None,
          decls: dict | None = None, labels: tuple[set[str], set[str]] | None = None) -> list[str]:
    """What is wrong with the atlas, as sentences; empty when it holds."""
    atlas = load() if atlas is None else atlas
    defs = contract_defs() if defs is None else defs
    decls = declaration_index() if decls is None else decls
    proved, frontier = blueprint_labels() if labels is None else labels
    modules = {library.module_name(p) for p in library.modules(aggregators=False)}
    problems: list[str] = []
    classes = [c["key"] for c in atlas["classes"]]
    if len(set(classes)) != len(classes):
        problems.append("two classes share a key")
    rows = atlas["contracts"]
    if [r.get("n") for r in rows] != list(range(1, len(rows) + 1)):
        problems.append("rows are not numbered 1, 2, … in order")
    ids = [r.get("id") for r in rows]
    for dup in sorted({i for i in ids if ids.count(i) > 1}):
        problems.append(f"two rows share the id {dup!r}")
    written: dict[str, int] = {}
    for r in rows:
        n = r.get("n")
        for key in ("id", "name", "class", "pays", "status", "targets"):
            if not r.get(key):
                problems.append(f"row {n} has no {key}")
        if r.get("class") not in classes:
            problems.append(f"row {n} names the unknown class {r.get('class')!r}")
        bad = [s for s in r.get("status", []) if s not in STATUSES]
        if bad:
            problems.append(f"row {n} has unknown statuses {bad}")
        lean = r.get("lean", [])
        if ("W" in r.get("status", [])) != bool(lean):
            problems.append(f"row {n}: status W and a non-empty `lean` go together")
        for name in lean:
            if name not in defs:
                problems.append(f"row {n} names {name}, which is not a Contract or Payoff "
                                "definition in MathFinLib/")
            if name in written:
                problems.append(f"{name} is in rows {written[name]} and {n}")
            written[name] = n
        for name in r.get("library", []):
            if name not in decls:
                problems.append(f"row {n} cites {name}, which MathFinLib/ does not declare")
        for mod in r.get("modules", []):
            if mod not in modules:
                problems.append(f"row {n} cites the module {mod}, which MathFinLib/ does not have")
        for label in r.get("nodes", []):
            if label.startswith("new:"):
                continue
            if label.startswith("frontier:"):
                if label[len("frontier:"):] not in frontier:
                    problems.append(f"row {n}: {label} is not a frontier node")
            elif label not in proved:
                problems.append(f"row {n}: {label} is not a proved blueprint node")
    helpers = atlas["helpers"]
    for name in helpers:
        if name not in defs:
            problems.append(f"the helper {name} is not a Contract or Payoff definition in MathFinLib/")
        if name in written:
            problems.append(f"{name} is both a helper and in row {written[name]}")
    for name, path in sorted(defs.items()):
        if name not in written and name not in helpers:
            problems.append(f"{name} ({path}) writes a contract or payoff that no row of "
                            "docs/contracts.toml lists; add it to a row's `lean`, or to "
                            "`helpers` if it is a building block")
    return problems


# ------------------------------------------------------------------- matrix


def _mentions(text: str, name: str) -> bool:
    return re.search(re.escape(name) + _TOKEN_END, text) is not None


def _prices(d) -> bool:
    """The statement applies a pricing functional. The index prints `Market.price M Q c` as
    `M.price Q c`, so the statement is read for the full name or the field form, and the
    declaration's recorded uses must contain the functional (`TenorGrid.price` is another
    `.price`)."""
    used = [p for p in PRICING if p in d.uses]
    return any(_mentions(d.type, p) or re.search(r"[\w)⋯]\." + re.escape(p.rsplit(".", 1)[-1])
                                                   + _TOKEN_END, d.type)
               for p in used)


def family_of(module: str) -> str:
    """The model family column of a module; modules of no family price in every market."""
    return taxonomy.family_of(module) or GENERAL


def matrix(idx: DeclIndex, atlas: dict | None = None) -> dict[int, dict[str, list[str]]]:
    """For each row, the theorems whose statement names one of its definitions together with
    the pricing functional, by family column."""
    atlas = load() if atlas is None else atlas
    theorems = [d for d in idx.theorems() if not d.private and _prices(d)]
    out: dict[int, dict[str, list[str]]] = {}
    for r in atlas["contracts"]:
        cells: dict[str, list[str]] = defaultdict(list)
        for d in theorems:
            if any(_mentions(d.type, name) for name in r.get("lean", [])):
                cells[family_of(d.module)].append(d.name)
        out[r["n"]] = {k: sorted(v) for k, v in cells.items()}
    return out


def columns() -> list[tuple[str, str]]:
    """The matrix's columns: every market, then the families in taxonomy order."""
    return [(GENERAL, "Every market")] + [(k, f["title"]) for k, f in taxonomy.families().items()]


def summary(atlas: dict | None = None, mat: dict | None = None) -> dict[str, int]:
    """Counts by status, and the rows priced in at least one cell."""
    atlas = load() if atlas is None else atlas
    out = {s: sum(s in r["status"] for r in atlas["contracts"]) for s in STATUSES}
    out["rows"] = len(atlas["contracts"])
    if mat is not None:
        out["priced"] = sum(bool(c) for c in mat.values())
        out["cells"] = sum(len(c) for c in mat.values())
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.contract_atlas")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check", help="hold the atlas to the sources")
    m = sub.add_parser("matrix", help="the contract × family matrix from a declaration index")
    m.add_argument("index")
    args = ap.parse_args(argv)
    if args.cmd == "check":
        problems = check()
        for p in problems:
            print(p)
        s = summary()
        print(f"contract atlas: {s['rows']} rows, " +
              ", ".join(f"{k} {s[k]}" for k in STATUSES) + f"; {len(problems)} problems")
        return 1 if problems else 0
    atlas = load()
    mat = matrix(DeclIndex.load(args.index), atlas)
    cols = columns()
    for r in atlas["contracts"]:
        cells = mat[r["n"]]
        if cells:
            row = ", ".join(f"{title} {len(cells[k])}" for k, title in cols if k in cells)
            print(f"{r['n']:3d} {r['name']}: {row}")
    s = summary(atlas, mat)
    print(f"{s['priced']} of {s['rows']} rows priced as a market price in some cell; "
          f"{s['cells']} cells filled")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
