"""The draft gates build the Lean text they send and read the daemon's reply; neither needs Lean."""

from __future__ import annotations

import pytest

from tools.verify import draft_gates as g

DRAFT = """module
import MathFinLib.Pricing.Foo

namespace MathFinLib

private lemma helper (x : ℝ) : x = x := rfl

theorem target {r : ℝ} (h : 0 < r) (f : ℕ → ℝ) :
    ∀ n, price r (f n) = r := by
  sorry

end MathFinLib
"""


def test_locate_takes_the_sorry_theorem_not_the_first_declaration():
    name, sep, end, _stop = g.locate(DRAFT)
    assert name == "target"
    assert DRAFT[sep + 1:end].strip() == "∀ n, price r (f n) = r"


def test_locate_without_sorry_takes_the_first_theorem():
    assert g.locate("theorem a : 1 = 1 := rfl\ntheorem b : 2 = 2 := rfl\n")[0] == "a"


def test_locate_skips_binder_colons_and_rejects_text_with_no_theorem():
    assert g.locate("theorem t (x : ℕ) {y : ℕ} : x = y := by sorry")[0] == "t"
    with pytest.raises(g.Unparsed):
        g.locate("def d : ℕ := 3")


def test_triviality_goal_replaces_only_the_target_proof():
    goal = g.triviality_goal(DRAFT)
    assert goal.count("first | rfl | simp") == 1
    assert "sorry" not in goal and "private lemma helper (x : ℝ) : x = x := rfl" in goal
    assert g.triviality_goal("theorem t : 1 = 1 := rfl") is None


def test_vacuity_and_disproof_swap_the_conclusion_and_keep_the_binders():
    vac, dis = g.vacuity_goal(DRAFT), g.disproof_goal(DRAFT)
    assert "(f : ℕ → ℝ) : False := by first | grind" in vac
    assert ": ¬ (∀ n, price r (f n) = r) := by first | grind" in dis
    assert "sorry" not in vac + dis
    assert all(c in vac for c in g.CLOSERS)


def test_depth_probe_names_its_scope_and_marker():
    text = g.probe_text("depth", DRAFT, namespace="MathFinLib", pointers=["MathFinLib/Pricing/Foo.lean"],
                        objects=["MathFinLib.Market.price"])
    assert text.startswith(DRAFT.rstrip())
    assert "env.find? `MathFinLib.target" in text
    assert "`MathFinLib.Pricing.Foo" in text and "`MathFinLib.Market.price" in text
    assert g.DEPTH_MARKER in text


def test_depth_skips_with_nothing_to_build_on():
    assert g.probe_text("depth", DRAFT) is None
    assert g.run_gate("depth", DRAFT, check=None)["skipped"]


def test_map_probe_carries_anchors_and_trunk_probe_walks_the_proof():
    scope = {"anchors": ["MathFinLib.A"], "prices": ["MathFinLib.P"], "functional": ["MathFinLib.T"]}
    m = g.probe_text("map", DRAFT, namespace="MathFinLib", scope=scope)
    t = g.probe_text("trunk", DRAFT, namespace="MathFinLib", scope=scope)
    assert "`MathFinLib.A" in m and g.MAP_MARKER in m and "ci.value?" not in m
    assert "`MathFinLib.P" in t and "`MathFinLib.T" in t and "ci.value?" in t
    assert "the program map" not in t       # no anchors in the trunk probe: its map half is off


def test_library_scope_reads_the_librarys_tables():
    scope = g.library_scope()
    assert scope["anchors"] and all(a.startswith("MathFinLib.") for a in scope["anchors"])
    assert "MathFinLib.IsEMM" in scope["functional"] and scope["prices"]


def test_marker_verdict():
    assert g.marker_verdict({"errors": ["line 9:0: map-gate: no"]}, g.MAP_MARKER)["rejected"]
    assert not g.marker_verdict({"errors": [], "sorry_count": 1}, g.MAP_MARKER)["rejected"]
    other = g.marker_verdict({"errors": ["line 3:1: unknown identifier"]}, g.MAP_MARKER)
    assert other["indeterminate"] and not other["rejected"]
    # another gate's marker is not this gate's verdict
    assert g.marker_verdict({"errors": ["trunk-gate: x"]}, g.MAP_MARKER)["rejected"] is False


def test_closed_verdict():
    assert g.closed_verdict({"errors": [], "sorry_count": 0, "success": True}, "x")["rejected"]
    assert not g.closed_verdict({"errors": ["unsolved goals"]}, "x")["rejected"]
    assert not g.closed_verdict({"errors": [], "sorry_count": 1}, "x")["rejected"]
    down = g.closed_verdict({"errors": ["daemon error: boom"]}, "x")
    assert down["indeterminate"] and not down["rejected"]


def test_run_gate_end_to_end_with_a_fake_daemon():
    sent = []

    def check(text):
        sent.append(text)
        return {"success": True, "errors": [], "sorry_count": 0}

    r = g.run_gate("triviality", DRAFT, check)
    assert r["rejected"] and "first | rfl | simp" in sent[0]

    def down(_):
        raise ConnectionRefusedError("no daemon")

    r = g.run_gate("vacuity", DRAFT, down)
    assert r["indeterminate"] and not r["rejected"]
    assert g.run_gate("vacuity", "def d := 1", check)["indeterminate"]


def test_cli_prints_a_probe_without_the_daemon(tmp_path, capsys):
    f = tmp_path / "Draft.lean"
    f.write_text(DRAFT)
    assert g.main([str(f), "--print-probe", "vacuity"]) == 0
    assert ": False := by first" in capsys.readouterr().out


def test_cli_exit_codes(tmp_path, monkeypatch):
    import tools.verify.ledger as ledger

    f = tmp_path / "Draft.lean"
    f.write_text(DRAFT)
    monkeypatch.setattr(ledger, "daemon_check", lambda t, timeout: {"errors": ["x"]})
    assert g.main([str(f), "--gate", "vacuity"]) == 0
    monkeypatch.setattr(ledger, "daemon_check", lambda t, timeout: {"errors": [], "sorry_count": 0})
    assert g.main([str(f), "--gate", "triviality"]) == 1
    monkeypatch.setattr(ledger, "daemon_check", lambda t, timeout: {"errors": ["daemon error: x"]})
    assert g.main([str(f), "--gate", "vacuity"]) == 2


def test_selftest_compares_with_the_expected_verdicts(capsys):
    def check(text):  # a daemon that closes nothing and finds every probe clean
        return {"errors": ["unsolved goals"] if "first | grind" in text or "first | rfl" in text
                else [], "sorry_count": 0}
    bad = g.selftest(check)
    # the fake daemon passes every gate, so exactly the expected rejections are reported
    import json
    expected = json.loads((g.FIXTURES / "expected.json").read_text(encoding="utf-8"))
    rejects = sum(v == "reject" for g in expected.values() for v in g.values())
    assert len(bad) == rejects and all("expected reject, got pass" in b for b in bad)


def test_lean_output_is_read_in_the_daemons_shape():
    out = ("/tmp/x.lean:4:8: warning: declaration uses 'sorry'\n"
           "/tmp/x.lean:9:2: error: unsolved goals\nx : ℝ\n⊢ False\n"
           "/tmp/x.lean:12:0: error: map-gate: the statement reaches no declaration\n")
    reply = g.parse_lean_output(out)
    assert reply["sorry_count"] == 1 and len(reply["errors"]) == 2
    assert reply["errors"][0].startswith("unsolved goals\nx : ℝ")
    assert g.marker_verdict(reply, g.MAP_MARKER)["rejected"]


def test_the_build_options_go_after_the_imports():
    text = g.without_auto_implicit("import A\nimport B\n\ntheorem t : True := trivial\n")
    assert text.splitlines()[2] == "set_option autoImplicit false"


def test_named_diagnostics_do_not_hide_errors_or_merge_with_previous_messages():
    out = ("a.lean:1:7: warning(lean.deprecated): old spelling\n"
           "a.lean:2:5: error: Type mismatch\nexpected a proof\n"
           "a.lean:3:4: error(lean.invalidField): Invalid field `mp`\n")
    reply = g.parse_lean_output(out)
    assert reply["warnings"] == ["old spelling"]
    assert reply["errors"] == ["Type mismatch\nexpected a proof", "Invalid field `mp`"]
