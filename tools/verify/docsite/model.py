"""The library as the pages see it: declarations, module docstrings, imports and corpus entries."""

from __future__ import annotations

import re
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from .. import doc_standard, library, taxonomy
from ..corpus import iter_entries
from ..decl_index import DeclIndex, IndexedDecl
from .text import first_sentence


SKIP_KINDS = frozenset({"constructor", "recursor", "quot"})


# The three layers of the library: the taxonomy's roots, trunk and limbs.
LAYER_OF_KIND = {"root": "roots", "trunk": "trunk", "limb": "limbs"}
LAYER_VAR = {"roots": "--s1", "trunk": "--s2", "limbs": "--s3"}
LAYER_NAMES = {"roots": "Probability and statistics", "trunk": "Positions and markets",
               "limbs": "Valuation, choice and risk"}


def section_info(sec: str) -> tuple[str, str, str]:
    """(name, layer, blurb) of a section: a cell of docs/taxonomy.toml."""
    cell = taxonomy.cells().get(sec)
    if cell is None:
        return sec, "limbs", ""
    kind = taxonomy.cells()[taxonomy.part_of(sec)]["kind"]
    return taxonomy.label(sec), LAYER_OF_KIND[kind], cell["blurb"]


def module_url(module: str) -> str:
    return f"m/{module}.html"


def decl_url(d: IndexedDecl) -> str:
    return f"{module_url(d.module)}#{d.name}"


def section_of(module: str) -> str:
    """The taxonomy cell holding a module; "" for the library's own machinery."""
    return taxonomy.cell_of(module) or ""


def section_url(sec: str) -> str:
    return f"s/{sec.replace('/', '-')}.html"


@dataclass
class Site:
    idx: DeclIndex
    decls: dict[str, list[IndexedDecl]]          # module → its public declarations, in order
    docs: dict[str, doc_standard.ModuleDoc]
    imports: dict[str, list[str]]                # module → library modules it imports
    importers: dict[str, list[str]]
    entries: dict[str, list[tuple[str, dict]]]   # module → corpus entries formalized in it
    all_entries: list[tuple[str, dict]]
    subjects: dict[str, str]
    examples: dict[str, list[IndexedDecl]] = field(default_factory=dict)
    applications: list = field(default_factory=list)          # docsite.applications.Application

    @classmethod
    def load(cls, index_path: str | Path) -> "Site":
        idx = DeclIndex.load(index_path)
        decls: dict[str, list[IndexedDecl]] = defaultdict(list)
        for d in idx.decls.values():
            if not d.private and d.kind not in SKIP_KINDS:
                decls[d.module].append(d)
        for v in decls.values():
            v.sort(key=lambda d: d.line)
        paths = {library.module_name(p): p for p in library.modules()}
        docs = {library.module_name(Path(d.path)): d for d in doc_standard.all_docs()}
        imports = {m: [i for i in library.library_imports(p.read_text(encoding="utf-8"))
                       if i in paths and i != "MathFinLib.Init"] for m, p in paths.items()}
        importers: dict[str, list[str]] = defaultdict(list)
        for m, imps in imports.items():
            for i in imps:
                importers[i].append(m)
        entries: dict[str, list[tuple[str, dict]]] = defaultdict(list)
        all_entries = list(iter_entries())
        for f, e in all_entries:
            for m in library.library_imports(e["code"]["lean"]):
                if m in paths:
                    entries[m].append((f, e))
        return cls(idx, dict(decls), docs, imports, dict(importers), dict(entries), all_entries,
                   doc_standard.subject_names())

    def modules(self) -> list[str]:
        return sorted(m for m in self.imports if m != "MathFinLib.Init")

    def title(self, m: str) -> str:
        d = self.docs.get(m)
        return d.title if d and d.title else m.rsplit(".", 1)[-1]

    def lede(self, m: str) -> str:
        d = self.docs.get(m)
        if not d:
            return ""
        body = re.sub(r"^\s*#\s+.*\n", "", d.text.strip() + "\n").strip()
        return first_sentence(body.split("\n## ")[0], 220)


STATUS = {"full": "full statement", "library_wrapper": "library wrapper",
          "reduced_core": "reduced core", "placeholder": "placeholder"}
STATUS_VAR = {"full": "--s1", "library_wrapper": "--s2", "reduced_core": "--s3",
              "placeholder": "--muted"}


def status_counts(entries: list[tuple[str, dict]]) -> Counter:
    return Counter(e.get("metadata", {}).get("formalization_status", "full") for _, e in entries)


def transitive_reduction(nodes: set[str], edges: set[tuple[str, str]]) -> set[tuple[str, str]]:
    """Drop an edge a→b when b is reachable from a another way (the graph is a DAG of imports)."""
    succ: dict[str, set[str]] = defaultdict(set)
    for a, b in edges:
        succ[a].add(b)
    keep = set()
    for a, b in edges:
        seen, stack = set(), [c for c in succ[a] if c != b]
        while stack:
            x = stack.pop()
            if x == b:
                break
            if x in seen:
                continue
            seen.add(x)
            stack.extend(succ[x])
        else:
            keep.add((a, b))
    return keep
