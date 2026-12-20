"""The declaration-index consumers, on a small hand-written index.

The index itself is built by ``lake exe mathfinlib_index`` (``MathFinLibTools/Index.lean``)
on the runner; these tests pin what ``decl_index``, ``decl_diff`` and ``find`` do with
one, so the host-side tools stay correct without a Lean environment.
"""

from __future__ import annotations

import json
from pathlib import Path

from tools.verify import decl_diff
from tools.verify.decl_index import DeclIndex
from tools.verify.mathfinlib_index import _file_declarations


def _rec(name, kind="theorem", h="1", private=False, mathfinlib=True, uses=(), doc=None,
         typ="P"):
    return {"name": name, "kind": kind, "module": "MathFinLib.Foundations.X", "line": 1,
            "private": private, "doc": doc, "type": typ, "type_hash": h,
            "type_uses_mathfin": mathfinlib, "uses": list(uses), "attrs": []}


def _index(tmp_path: Path, recs, name="i.json", toolchain="v4.35.0") -> DeclIndex:
    p = tmp_path / name
    p.write_text(json.dumps({"toolchain": toolchain, "decls": recs}))
    return DeclIndex.load(p)


def test_frontier_index_includes_every_stated_problem(tmp_path: Path, monkeypatch) -> None:
    from tools.verify import blueprint_issues as bi
    from tools.verify.decl_index import check_frontier

    name = "MathFinLibFrontier.example"
    node = bi.Node("thm:example", "Example", "frontier", lean=name)
    monkeypatch.setattr(bi, "load_frontier", lambda: [node])
    assert any(name in problem for problem in check_frontier(_index(tmp_path, [])))
    assert check_frontier(_index(tmp_path, [_rec(name, private=True)]))
    assert not check_frontier(_index(tmp_path, [_rec(name)]))


def test_used_by_reverses_uses(tmp_path: Path) -> None:
    idx = _index(tmp_path, [_rec("MathFinLib.a", uses=["MathFinLib.b"]), _rec("MathFinLib.b", h="2")])
    assert idx.used_by["MathFinLib.b"] == {"MathFinLib.a"}
    assert "MathFinLib.a" not in idx.used_by


def test_duplicates_are_theorems_with_one_statement(tmp_path: Path) -> None:
    idx = _index(tmp_path, [
        _rec("MathFinLib.a", h="7"), _rec("MathFinLib.b", h="7"),
        _rec("MathFinLib.f", kind="def", h="9"), _rec("MathFinLib.g", kind="def", h="9"),
    ])
    assert [[d.name for d in g] for g in idx.duplicate_statements()] == [["MathFinLib.a", "MathFinLib.b"]]


def test_mathlib_shaped_private(tmp_path: Path) -> None:
    idx = _index(tmp_path, [
        _rec("_private.MathFinLib.X.0.MathFinLib.helper", private=True, mathfinlib=False),
        _rec("_private.MathFinLib.X.0.MathFinLib.local", private=True, mathfinlib=True, h="2"),
        _rec("MathFinLib.public", mathfinlib=False, h="3"),
    ])
    assert [d.short_name for d in idx.mathlib_shaped_private()] == ["MathFinLib.helper"]


def test_textual_drift_skips_generated_names(tmp_path: Path) -> None:
    """Attribute parsers are generated, not written: they are not drift."""
    idx = _index(tmp_path, [_rec("MathFinLib.a"), _rec("Lean.Parser.Attr.pricing", kind="def"),
                            _rec("MathFinLib.b", h="2")])
    assert idx.textual_drift({"MathFinLib.a"}) == ({"MathFinLib.b"}, set())


def test_textual_index_reads_meta_declarations(tmp_path: Path) -> None:
    """`meta def` (a positivity extension) is a declaration like any other."""
    f = tmp_path / "X.lean"
    f.write_text("namespace Mathlib.Meta.Positivity\n"
                 "@[positivity _]\nmeta def evalPhi : PositivityExt := sorry\n"
                 "end Mathlib.Meta.Positivity\n")
    assert [d.name for d in _file_declarations(f)] == ["Mathlib.Meta.Positivity.evalPhi"]


def test_find_ranks_name_over_doc(tmp_path: Path) -> None:
    idx = _index(tmp_path, [
        _rec("MathFinLib.other", doc="the forward measure of a bond", h="1"),
        _rec("MathFinLib.forwardMeasure", kind="def", h="2"),
    ])
    assert [d.name for d in idx.find("forward")] == ["MathFinLib.forwardMeasure", "MathFinLib.other"]
    assert [d.name for d in idx.find("forward", kind="def")] == ["MathFinLib.forwardMeasure"]


def test_diff_separates_renames_from_statement_changes(tmp_path: Path) -> None:
    base = _index(tmp_path, [_rec("MathFinLib.old", h="1"), _rec("MathFinLib.same", h="2"),
                             _rec("MathFinLib.gone", h="3")], "b.json")
    head = _index(tmp_path, [_rec("MathFinLib.new", h="1"), _rec("MathFinLib.same", h="22"),
                             _rec("MathFinLib.added", h="4")], "h.json")
    added, removed, renamed, changed = decl_diff.diff(base, head)
    assert [(o.name, n.name) for o, n in renamed] == [("MathFinLib.old", "MathFinLib.new")]
    assert [n.name for _, n in changed] == ["MathFinLib.same"]
    assert [d.name for d in added] == ["MathFinLib.added"]
    assert [d.name for d in removed] == ["MathFinLib.gone"]


def test_diff_gate_and_toolchain_guard(tmp_path: Path) -> None:
    (tmp_path / "b.json").write_text(json.dumps(
        {"toolchain": "v4.35.0", "decls": [_rec("MathFinLib.s", h="1")]}))
    (tmp_path / "h.json").write_text(json.dumps(
        {"toolchain": "v4.35.0", "decls": [_rec("MathFinLib.s", h="2")]}))
    (tmp_path / "o.json").write_text(json.dumps(
        {"toolchain": "v4.36.0", "decls": [_rec("MathFinLib.s", h="1")]}))
    b, h, o = (str(tmp_path / f) for f in ("b.json", "h.json", "o.json"))
    assert decl_diff.main([b, h]) == 0
    assert decl_diff.main([b, h, "--no-statement-changes"]) == 1
    assert decl_diff.main([b, o]) == 2
    assert decl_diff.main([b, o, "--no-statement-changes"]) == 2


def test_pin_bump_report_compares_public_names(tmp_path: Path, capsys) -> None:
    _index(tmp_path, [_rec("MathFinLib.old"), _rec("MathFinLib.same", h="1")], "base.json")
    _index(tmp_path, [_rec("MathFinLib.new"), _rec("MathFinLib.same", h="2"),
                      _rec("helper", private=True)], "head.json", toolchain="v4.36.0")
    args = [str(tmp_path / name) for name in ("base.json", "head.json")]
    assert decl_diff.main([*args, "--names-on-toolchain-change"]) == 0
    report = capsys.readouterr().out
    assert "1 added, 1 removed" in report
    assert "- Added `MathFinLib.new`" in report and "- Removed `MathFinLib.old`" in report
    assert "helper" not in report and "MathFinLib.same" not in report


def test_migration_diff_checks_public_types_and_modules(tmp_path: Path) -> None:
    before = "MathFinLib".removesuffix("Lib")
    old = _rec(f"{before}.s", typ=f"{before}.f x → True")
    old["module"] = f"{before}.Foundations.X"
    base = _index(tmp_path, [old], "base.json")
    new = _rec("MathFinLib.s", typ="MathFinLib.f x →\n  True")
    head = _index(tmp_path, [new], "head.json")
    assert decl_diff.mathfinlib_migration(base, head) == []

    moved = _rec("MathFinLib.s", typ="MathFinLib.f x → False")
    moved["module"] = "MathFinLib.Foundations.Y"
    head = _index(tmp_path, [moved, _rec("MathFinLib.added")], "head.json")
    assert decl_diff.mathfinlib_migration(base, head) == [
        "extra MathFinLib.added",
        "changed module or kind for MathFinLib.s",
        "changed type for MathFinLib.s",
    ]
