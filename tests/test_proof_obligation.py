"""The author chooses a proof, never the problem it is graded against."""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from tools.verify import blueprint_issues as bi, proof_obligation as po

OLD = "MathFinLibFrontier.original"
NEW = "MathFinLib.answer"
LABEL = "thm:original"
ITEM = {"target": "#101", "issue": 101, "chair": "prover", "obligations": {LABEL: OLD}}
SOURCE = "import MathFinLib\ntheorem " + OLD + " (x : Nat) : x = x := by sorry\n"


def test_assignment_uses_the_issue_and_pinned_catalogue():
    nodes = {LABEL: bi.Node(LABEL, "named", "frontier", lean=OLD),
             "thm:other": bi.Node("thm:other", "other", "frontier", lean="Other")}
    issues = [{"number": 101, "body": f"Blueprint: {LABEL}"}]
    assert po.assignment(ITEM, [], issues, nodes) == {LABEL: OLD}
    assert not po.assignment(ITEM, [], issues, {})
    both = [{"number": 101, "body": f"Blueprint: {LABEL}, thm:absent"}]
    assert not po.assignment(ITEM, [], both, nodes)
    nodes["thm:absent"] = bi.Node("thm:absent", "missing", "frontier")
    assert not po.assignment(ITEM, [], both, nodes)
    ls = {"status": "stated", "lean": OLD, "blueprint": LABEL}
    record = {"id": "MF-OP-001", "formalization": {"lean_statement": ls}}
    item = dict(ITEM, target=record["id"])
    assert not po.assignment(item, [record], issues, nodes)
    ls["pinned"] = {"commit": "x"}
    assert po.assignment(item, [record], issues, nodes) == {LABEL: OLD}


def test_direct_proof_probe_cannot_inject_or_silently_skip_checks(monkeypatch):
    with pytest.raises(ValueError):
        po.probe(SOURCE, OLD, NEW + "\n#exit")
    def run(cmd, **kwargs):
        src = Path(cmd[-1]).read_text()
        assert src.count("import MathFinLib") == 1
        assert f"theorem {OLD}" in src and f"collectAxioms `{NEW}" in src
        assert "instantiateLevelParams" in src and "sorryAx" not in src
        return subprocess.CompletedProcess(cmd, 0, "no evidence")
    monkeypatch.setattr(po.subprocess, "run", run)
    with pytest.raises(ValueError, match="unverified assignment"):
        po.check(SOURCE, OLD, NEW)


@pytest.mark.parametrize("fault", ["missing", "changed", "survives", "other", "sorry", "duplicate",
                                   "unrelated", "narrowed", "comment", "no-test", "no-import",
                                   "test-comment", "internal", ""])
def test_match_the_original_source_to_the_export_and_corpus(tmp_path, monkeypatch, fault):
    monkeypatch.chdir(tmp_path)
    old = tmp_path / "base/MathFinLibFrontier"
    old.mkdir(parents=True)
    (old / "Test.lean").write_text(SOURCE)
    if fault == "survives":
        Path("MathFinLibFrontier").mkdir()
        (tmp_path / "MathFinLibFrontier/Test.lean").write_text(SOURCE)
    Path("MathFinLib").mkdir()
    Path("MathFinLib/A.lean").write_text(
        "namespace MathFinLib\ntheorem answer (x : Nat) : x = x := rfl\nend MathFinLib\n")
    Path("benchmarks").mkdir()
    code = f"example (x : Nat) : x = x := {NEW} x"
    Path("MathFinLibTest.lean").write_text(
        "" if fault == "no-import" else "public import MathFinLibTest.Usage\n")
    test = Path("MathFinLibTest/Usage.lean")
    test.parent.mkdir()
    header = "import MathFinLib.A\n" if fault == "internal" else "import MathFinLib\n"
    test.write_text(header + ("-- " if fault == "test-comment" else "") + code)
    tests = [] if fault == "no-test" else [test]
    if fault == "comment":
        code = f"example (x : Nat) : x = x := rfl -- {NEW} x"
    status = "reduced_core" if fault == "narrowed" else "full"
    Path("benchmarks/a.json").write_text(json.dumps(
        [{"metadata": {"formalization_status": status}, "code": {"lean": code}}]))
    item = dict(ITEM, obligations={}) if fault == "missing" else ITEM
    current = dict(ITEM, target="#2") if fault == "changed" else ITEM
    export = [{"label": LABEL if fault != "other" else "thm:other",
               "name": "MathFinLib.helper" if fault == "unrelated" else NEW,
               "module": "MathFinLib.A", "leanOk": fault != "sorry"}]
    if fault == "duplicate":
        export *= 2
    calls = []
    monkeypatch.setattr(po, "check", lambda *args: calls.append(args))
    # The shared textual index memoizes the current checkout.
    from tools.verify.mathfinlib_index import declaration_index
    declaration_index.cache_clear()
    try:
        if fault:
            with pytest.raises(ValueError):
                po.validate(item, current, tmp_path / "base", export, tests)
            assert not calls
        else:
            po.validate(item, current, tmp_path / "base", export, tests)
            assert calls == [(SOURCE, OLD, NEW)]
    finally:
        declaration_index.cache_clear()
