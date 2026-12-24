"""Architecture gates: every module is part of the library's graph.

The values gates (``test_values.py``) are keyed to the benchmark corpus: they audit what the
corpus cites. On 2026-10-21 a coherence pass found that growth had started to go around the
corpus. A batch of 42 modules came with 7 corpus entries; 38 of the modules were cited by no
entry, and 15 of them imported nothing from the library and were imported by nothing. They
were honest, but the honesty gates could not see them, and they did not connect to anything.
The repair was to build the missing bridges, not to fence the modules off. These tests keep
the library one graph:

* ``test_every_module_has_a_layer``: every module lives in a layer (``tools/verify/layers.py``):
  ``Probability/`` → ``Contracts/`` → ``Pricing/`` → the limbs ``Models/``, ``Risk/``,
  ``Choice/``, ``Insurance/``, ``Markets/`` (docs/specs/2026-11-07-one-trunk-design.md, §3 I4).
  Imports point that way, and a limb reaches another limb only through a declared edge; the
  imports against the direction are the ratchet count ``layer_violations``, which may not rise.
  A join belongs to the module that consumes it: there is no ``Bridges/``.
* ``test_limb_edges_are_acyclic``: the declared limb-to-limb edges form a DAG.
* ``test_every_module_is_connected``: every module has an edge in the import graph. It
  imports a library module, or a library module imports it.
* ``test_every_module_is_used``: every module is imported by another library module or by a
  corpus entry. A result that nothing uses and nothing cites is a claim nobody checks.
* ``test_every_module_reaches_init``: ``MathFinLib/Init.lean`` holds the library's conventions
  (its attributes, the ``pricing`` grind set), and every module sees it: a module importing no
  library module imports it directly (CSLib's ``Cslib.Init``). An edge to ``Init`` connects a
  module to nothing, so the two tests above do not count it.
* ``test_notation_is_scoped``: notation is ``scoped`` or ``local``, never global
  (``docs/design.md`` §5).
* ``test_judged_solutions_do_not_import_the_whole_library``: a file the comparator judges names the
  modules it uses, so its job compiles those and not all of ``MathFinLib``.

``STAGING`` admits a module whose consumer is being built in an open issue. It names the
issue, and it is meant to stay short-lived. It is not a place to park a module that does
not connect: that module needs a bridge.
"""

from __future__ import annotations

import re
from pathlib import Path

from tools.verify import layers, library
from tools.verify.corpus import iter_entries
from tools.verify.library import INIT

NOTATION_RE = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(scoped|local)[ \t]+)?"
                         r"(?:notation|infixl|infixr|infix|prefix|postfix)\b[ \t]*[\"(:]", re.M)

# module -> open issue whose work adds its consumer. Keep it short-lived.
STAGING: dict[str, str] = {}


def _all_modules() -> dict[str, list[str]]:
    """Every library module (aggregators, `Init` and the umbrella `MathFinLib` included) and its
    library imports."""
    paths = [library.UMBRELLA] + library.modules(aggregators=True)
    return {library.module_name(p): library.library_imports(p.read_text(encoding="utf-8"))
            for p in paths}


def _modules() -> dict[str, list[str]]:
    """The library's graph: aggregators (`library.AGGREGATORS`) and `Init` are not nodes, and
    edges to `Init` are dropped."""
    graph = _all_modules()
    return {m: [i for i in imps if i != INIT] for m, imps in graph.items()
            if m not in library.AGGREGATORS and m not in {INIT, "MathFinLib"}}


def _importers(mods: dict[str, list[str]]) -> dict[str, set[str]]:
    importers: dict[str, set[str]] = {m: set() for m in mods}
    for m, imps in mods.items():
        for i in imps:
            if i in importers:
                importers[i].add(m)
    return importers


def _cited_by_corpus() -> set[str]:
    cited = set()
    for _, entry in iter_entries():
        cited.update(library.library_imports(entry["code"]["lean"]))
    return cited


def test_every_module_has_a_layer() -> None:
    stray = sorted(m for m in _modules() if layers.layer(m) is None)
    assert not stray, (
        "every module lives under one of " + ", ".join(f"{x}/" for x in layers.LAYERS)
        + " (tools/verify/layers.py):\n  " + "\n  ".join(stray))


def test_limb_edges_are_acyclic() -> None:
    succ: dict[str, set[str]] = {}
    for a, b in layers.EDGES:
        assert a in layers.LIMBS and b in layers.LIMBS, (a, b)
        succ.setdefault(a, set()).add(b)

    def reaches(a: str, b: str, seen: frozenset[str] = frozenset()) -> bool:
        return any(c == b or (c not in seen and reaches(c, b, seen | {c}))
                   for c in succ.get(a, ()))
    assert not [x for x in layers.LIMBS if reaches(x, x)], "the declared limb edges have a cycle"


def test_tower_folders_import_in_their_declared_order() -> None:
    for root, (order, reason) in layers.FOLDER_ORDERS.items():
        assert reason and len(set(order)) == len(order), root
        folders = {m.removeprefix(root + ".").split(".")[0] for m in _modules()
                   if m.startswith(root + ".") and m.count(".") > root.count(".") + 1}
        assert folders == set(order), (root, sorted(folders ^ set(order)))
    back = layers.folder_against_order(layers.import_graph())
    assert not back, "an import points to a later folder of its tower (tools/verify/layers.py):\n  " \
        + "\n  ".join(f"{m} -> {i}" for m, i in back)


def test_file_chains_derive_from_the_import_graph() -> None:
    mods = _modules()
    graph = layers.import_graph()
    for folder, caption in layers.STAGE_CAPTIONS.items():
        assert caption and not caption.isspace(), folder
        assert any(folder.startswith(r + ".") for r in layers.FOLDER_ORDERS), folder
        stems = {m.removeprefix(folder + ".") for m in mods if m.startswith(folder + ".")}
        assert stems, folder
        assert not any("." in s for s in stems), folder
        chain = layers.file_chain(graph, folder)
        assert len(chain) == len(stems) and set(chain) == stems, folder
        position = {f"{folder}.{stem}": i for i, stem in enumerate(chain)}
        for module, i in position.items():
            for dependency in graph[module]:
                if dependency in position:
                    assert position[dependency] < i, (module, dependency)


def test_every_module_is_connected() -> None:
    mods = _modules()
    importers = _importers(mods)
    islands = sorted(
        m for m, imps in mods.items()
        if m not in STAGING and not any(i in mods for i in imps) and not importers[m]
    )
    assert not islands, (
        "these modules import no library module and no library module imports them. Build "
        "the bridge: a proved lemma tying the module's objects to the library's (one normal "
        "law, `valueAtRisk`, `bsCallFormula`, the numéraire, the bond lemma, ...), placed so that one "
        "module imports the other:\n  " + "\n  ".join(islands)
    )


def test_every_module_is_used() -> None:
    mods = _modules()
    importers = _importers(mods)
    cited = _cited_by_corpus()
    unused = sorted(m for m in mods if m not in STAGING and not importers[m] and m not in cited)
    assert not unused, (
        "nothing imports these modules and no corpus entry cites them. Give the headline "
        "result a corpus entry, or let the module that needs it import it:\n  "
        + "\n  ".join(unused)
    )


def test_every_module_reaches_init() -> None:
    mods = _all_modules()
    reach: dict[str, bool] = {INIT: True}

    def sees_init(m: str) -> bool:  # the import graph is acyclic
        if m not in reach:
            reach[m] = any(sees_init(i) for i in mods.get(m, ()))
        return reach[m]

    blind = sorted(m for m in mods if m != INIT and not sees_init(m))
    assert not blind, (
        "these modules do not import `MathFinLib.Init`, directly or through another library "
        "module. A module that imports no library module starts with "
        "`public import MathFinLib.Init`:\n  " + "\n  ".join(blind))


def test_notation_is_scoped() -> None:
    from tools.verify.mathfinlib_index import strip_comments

    glob = sorted(f"{p}:{m.group(0).strip()}" for p in library.modules(aggregators=True)
                  for m in NOTATION_RE.finditer(strip_comments(p.read_text(encoding="utf-8")))
                  if not m.group(1))
    assert not glob, (
        "global notation: make it `scoped` in the namespace of the object it writes, or "
        "`local` (docs/design.md §5):\n  " + "\n  ".join(glob))


def test_judged_solutions_do_not_import_the_whole_library() -> None:
    root = Path(__file__).resolve().parent.parent
    whole = sorted(str(p.relative_to(root)) for d in ("Catedra", "Palomar")
                   for p in (root / d).rglob("*.lean")
                   if re.search(r"^(public )?import MathFinLib$", p.read_text(encoding="utf-8"), re.M))
    assert not whole, (
        "import the modules used, not `MathFinLib`: the comparator compiles what these files "
        "import before it judges them:\n  " + "\n  ".join(whole))


def test_staging_entries_name_an_issue_and_exist() -> None:
    mods = _modules()
    for m, issue in STAGING.items():
        assert m in mods, f"STAGING lists {m}, which no longer exists"
        assert re.search(r"/issues/\d+$", issue), f"STAGING entry {m} must name an issue URL"
