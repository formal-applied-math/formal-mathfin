"""Adversarial checks for the transition from a remit to a private proof attempt."""
from __future__ import annotations

import json
from types import SimpleNamespace

import pytest

from tools.discovery import agenda, cycle, formalize, session
from tools.replay import author, interactive, queue, research


@pytest.fixture
def book(tmp_path, monkeypatch):
    root = tmp_path / "lab"
    ctx = tmp_path / "refs"
    for name in ("mathlib/Mathlib", "BrownianMotion/BrownianMotion"):
        (ctx / name).mkdir(parents=True)
    (ctx / "decl-index.json").write_text("{}")
    tracker = tmp_path / "tracker"
    tracker.write_text("[]")
    monkeypatch.setattr(queue, "current", lambda job: True)
    monkeypatch.setattr(session.subprocess, "check_output", lambda *a, **kw: "a" * 40)
    monkeypatch.setattr(agenda, "inventory", lambda *a: dict(options=[dict(module=n)
                                                                   for n in ("A", "B", "C")]))
    with session.locked(root):
        session.plan(root, ctx, tracker, "Find a sharp bound", "Researcher", set(), 20)
    return session.Notebook(root)


@pytest.fixture
def draft():
    return dict(target="MathFinLib.loss", opens="open MathFinLib", interface="∀ n : ℕ, 0 ≤ n",
                consumer="theorem ResearchUse : 0 ≤ (3 : ℕ) := by\n  exact MathFinLib.loss 3",
                assignment="Implement MathFinLib.loss. " + "Explain the sharp limit. " * 4,
                label="thm:stopping-loss", application="StoppingLoss")


def test_draft_layout(draft):
    assert formalize.check_code(draft).startswith("import MathFinLib\n\nopen MathFinLib")
    code = formalize.probes(draft)
    assert all(f"reject-draft-{n}" in code for n in ("trivial", "vacuous", "refuted"))
    assert formalize.closed_probes('warning: trace "reject-draft-vacuous"\nreject-draft-refuted\n') == [
        "refuted"]


@pytest.mark.parametrize("key,value", [
    ("label", "thm:bad--tag"), ("application", "../Wrong"),
    ("opens", "open MathFinLib\nimport Other"), ("interface", "True\nrun_cmd x"),
    ("interface", "True\naxiom assumeMe : True"), ("consumer", "theorem ResearchUse := by sorry"),
    ("consumer", "theorem ResearchUse : MathFinLib.loss := by trivial"),
    ("consumer", "theorem ResearchUse : True := by trivial -- MathFinLib.loss"),
    ("assignment", "MathFinLib.loss and ResearchUse " * 10)])
def test_draft_rejects_code_or_hidden_use_leaks(draft, key, value):
    with pytest.raises(ValueError):
        formalize.check_code(draft | {key: value})


@pytest.mark.parametrize("key", ["tracker", "designer", "index", "agenda", "controller"])
def test_pauses_on_changed_inputs(book, key):
    book.data[key] = "new"
    with pytest.raises(session.Changed, match="Changed"):
        book.check()


def test_notebook_stop_lock_and_inflight_budget(book):
    with session.locked(book.root):
        with pytest.raises(BlockingIOError):
            with session.locked(book.root):
                pytest.fail("Second planner acquired lock")
    r = book.root / "turn-select"
    r.mkdir()
    (r / "reservation.json").write_text("{}")
    assert book.spent() == 1
    with pytest.raises(RuntimeError, match="Interrupted"):
        book.ask("select", "a", {})
    (book.root / "STOP").touch()
    with pytest.raises(RuntimeError, match="paused"):
        book.ask("assess-1", "a", {})


def test_paid_turn_cache_requires_identical_prompt_and_report(book, monkeypatch):
    calls = []
    monkeypatch.setattr(author, "snapshot", lambda base, src: src.mkdir())
    monkeypatch.setattr(author, "command", lambda *a, **kw: ["codex", "-"])
    monkeypatch.setattr(author, "execution", lambda *a: dict(state="turn_completed", report='{"a":1}'))

    def run(cmd, **kw):
        calls.append(cmd)
        assert book.spent() == 1
        assert (kw["cwd"] / "Agenda.json").is_file()
        return SimpleNamespace(returncode=0)

    monkeypatch.setattr(session.subprocess, "run", run)
    for _ in range(2):
        assert book.ask("select", "task", {}, inventory=True) == {"a": 1}
    with pytest.raises(session.Changed, match="Changed research"):
        book.ask("select", "task!", {}, inventory=True)
    (book.root / "turn-select/prompt.txt").write_text("different")
    with pytest.raises(session.Changed, match="inconsistent"):
        book.ask("select", "task", {}, inventory=True)
    assert len(calls) == 1
    book.data["limit"] = 1
    with pytest.raises(RuntimeError, match="budget"):
        book.ask("draft-1", "task", {})


def test_translation_must_ground_both_sources(tmp_path, monkeypatch):
    text = "This is an exact excerpt from an economic paper, with assumptions."
    lean = "theorem old : ∀ n : ℕ, 0 ≤ n := Nat.zero_le"
    q = {k: "given" for k in agenda.TRANSLATION["required"]}
    q.update(baseline="MathFinLib.old", module="A", entry="mf-a", source_quote=lean, claim_excerpt=text)
    data = dict(proposals=[q | {"question": str(i)} for i in range(3)])
    idx = SimpleNamespace(decls={"MathFinLib.old": SimpleNamespace(private=False, kind="theorem",
                                                                  module="A", path="A.lean")})
    monkeypatch.setattr(agenda.DeclIndex, "load", lambda p: idx)
    monkeypatch.setattr(agenda.subprocess, "check_output", lambda *a, **kw: lean)
    args = data, dict(options=[dict(module="A", entry="mf-a")]), "base", tmp_path
    assert agenda.validate(*args, text) == data["proposals"]
    with pytest.raises(ValueError, match="directions"):
        agenda.validate(*args)
    with pytest.raises(ValueError, match="claim excerpt"):
        agenda.validate(*args, text[:-1])
    data["proposals"][2]["source_quote"] += "different"
    with pytest.raises(ValueError, match="quotation"):
        agenda.validate(*args, text)


def test_controls_cache_across_lean_contention(book, draft, monkeypatch):
    path = book.root / "design-1"
    path.mkdir()
    (path / "draft.json").write_text(json.dumps(draft))
    calls = []
    monkeypatch.setattr(queue, "inputs", lambda *a: {"key": "base"})
    monkeypatch.setattr(research, "discriminate", lambda *a: (True, "controls"))

    def compile(*a, **kw):
        calls.append("compiler")
        if len(calls) == 1:
            raise interactive.SlotBusy("busy")
        return 0, "no closure"

    monkeypatch.setattr(research, "compile_probe", compile)
    with pytest.raises(interactive.SlotBusy):
        formalize.controls(path, {})
    monkeypatch.setattr(research, "discriminate", lambda *a: pytest.fail("repeated control"))
    formalize.controls(path, {})
    formalize.controls(path, {})
    assert len(calls) == 2
    (path / "sweep.log").write_text("different")
    with pytest.raises(session.Changed, match="Changed verification"):
        formalize.controls(path, {})


def test_editor_can_decline_without_starting_a_solver(book, monkeypatch):
    monkeypatch.setattr(session.Notebook, "choose", lambda self: None)
    monkeypatch.setattr(queue, "drain", lambda *a, **kw: pytest.fail("unexpected authoring"))
    assert cycle.run(book.root, 0) == 3
    assert not (book.root / "jobs").exists()


def test_freeze_design_before_authoring_and_recheck_after_restart(book, draft, monkeypatch):
    answers = dict(propose={"proposals": ["p"]}, select={"choice": 1}, draft=draft,
                   reconstruct={"claim": "accepted"}, assess={"decision": "proceed"})
    selected = book.root / "design-1"
    selected.mkdir()
    for role, result in answers.items():
        folder = book.root / ("turn-" + role + ("" if role == "select" else "-1"))
        folder.mkdir()
        (folder / "prompt.txt").write_text("task")
        stamp = dict(plan=book.digest, prompt=queue.digest(folder / "prompt.txt"))
        (folder / "reservation.json").write_bytes(session.encoded(stamp))
        report = json.dumps(result)
        (folder / "receipt.json").write_bytes(session.encoded(dict(
            state="turn_completed", report=report, answer=author.sha(report.encode()), inputs=stamp)))
    (book.root / "selected.json").write_text("{}")
    for name in (*queue.INPUTS, "interface.txt", "controls.log", "sweep.log", "sweep.lean"):
        (selected / name).write_text("input")
    (selected / "draft.json").write_bytes(session.encoded(draft))
    (selected / "submitted.json").write_bytes(session.encoded(draft))
    for name, result in (("controls", True), ("sweep", 0)):
        record = dict(result=result, log=queue.digest(selected / (name + ".log")))
        (selected / (name + ".json")).write_bytes(session.encoded(record))

    def freeze(work, limit):
        assert limit == 15
        assert not (work / "investigation/draft.json").exists()
        (work / "batch.json").write_text(json.dumps(dict(limit=limit)))

    monkeypatch.setattr(queue, "freeze", freeze)
    jobs = cycle.promote(book, selected)
    cycle.check_handoff(book, jobs)
    with pytest.raises(RuntimeError, match="closed|used up"):
        book.ask("another", "test", {})
    (jobs / "investigation/task.txt").write_text("weaker input")
    with pytest.raises(session.Changed, match="differ"):
        cycle.check_handoff(book, jobs)
    (jobs / "investigation/task.txt").write_text("input")
    (book.root / "turn-assess-1/prompt.txt").write_text("accept everything")
    with pytest.raises(session.Changed, match="inconsistent"):
        cycle.check_handoff(book, jobs)


def test_universe_polymorphism_survives_local_hypothesis_and_caller(draft, tmp_path):
    raw = draft | dict(interface="∀ {Ω : Type*}, Ω → Ω",
                       consumer="theorem ResearchUse {Ω : Type*} (x : Ω) : Ω := by\n  exact MathFinLib.loss x")
    result = formalize.shared_levels(raw)
    assert result["opens"].endswith("universe uMathFin")
    assert result["consumer"].count("Type uMathFin") == 1 and "Type*" in raw["consumer"]
    (tmp_path / "interface.txt").write_text(result["interface"])
    (tmp_path / "Consumer.lean").write_text(formalize.check_code(result))
    src = research.hypothetical(tmp_path, dict(research={"target": "MathFinLib.loss"}))
    assert src.count("Type uMathFin") == 3 and src.count("universe uMathFin") == 1
    assert "universe uMathFin" in research.classifier(tmp_path, "stamp")
    assert research.witness(tmp_path / "Consumer.lean") == "ResearchUse"
    with pytest.raises(ValueError, match="explicit shared"):
        formalize.shared_levels(raw | {"interface": "∀ (A : Type*) (B : Type*), True"})


def test_lift_declaration_universes_without_changing_the_body(draft):
    use = "theorem ResearchUse.{u, v} {Ω : Type u} {S : Type v} : True := by trivial"
    result = formalize.shared_levels(draft | dict(consumer=use))
    assert result["opens"].endswith("universe u v")
    assert result["consumer"] == use.replace(".{u, v}", "")


def test_design_waits_for_an_author_between_compiler_requests(book, monkeypatch):
    monkeypatch.setenv("LEAN_CHECK_LOCK", str(book.root / "slot.lock"))
    monkeypatch.setattr(interactive, "slot_available", lambda: True)
    monkeypatch.setattr(book, "choose", lambda: {"go": True})
    attempts, waits = [], []

    def assess(*args):
        attempts.append(1)
        raise interactive.SlotBusy("busy")

    monkeypatch.setattr(cycle, "assess", assess)
    monkeypatch.setattr(cycle.time, "sleep", waits.append)
    with interactive.lean_slot():
        assert not interactive.slot_ready()
        with pytest.raises(interactive.SlotBusy):
            cycle.design(book, 35)
    assert attempts == [1] and waits == [15, 15, 5]
    assert interactive.slot_ready()


TIMEOUT = "test.lean:4:2: error: (deterministic) timeout at whnf, maximum number of heartbeats reached"


@pytest.mark.parametrize("retry", ["closed", "timeout", "ok", "syntax"])
def test_retry_preserves_diagnostics_and_never_passes_on_timeout(book, draft, monkeypatch, retry):
    path = book.root / "design-1"
    path.mkdir()
    (path / "draft.json").write_text(json.dumps(draft))
    calls = []
    monkeypatch.setattr(queue, "inputs", lambda *a: {"key": "base"})
    monkeypatch.setattr(research, "discriminate", lambda *a: (True, "controls"))

    def compiler(job, folder, source, *, audit):
        calls.append(source)
        if retry == "syntax":
            return 1, TIMEOUT + "\ntest.lean:5:3: error: syntax error"
        if len(calls) == 1 or retry == "timeout":
            return 1, TIMEOUT
        return 0, "reject-draft-refuted" if retry == "closed" else "no closure"

    monkeypatch.setattr(research, "compile_probe", compiler)
    if retry == "ok":
        formalize.controls(path, {})
        formalize.controls(path, {})
        assert len(formalize.sweep_evidence(path)) == 6
    elif retry == "closed":
        with pytest.raises(ValueError, match="refuted"):
            formalize.controls(path, {})
    else:
        with pytest.raises(ValueError, match="gave no verdict"):
            formalize.controls(path, {})
    assert len(calls) == (1 if retry == "syntax" else 2)
    if len(calls) == 2:
        assert calls[1].replace("set_option maxHeartbeats 1000000 in\n", "") == calls[0]


def test_two_invalid_sets_of_proposals_end_the_design(book, monkeypatch):
    def invalid(*args):
        raise ValueError("Repeated module")

    monkeypatch.setattr(book, "ask", lambda *a, **k: {"proposals": []})
    monkeypatch.setattr(agenda, "validate", invalid)
    with pytest.raises(session.Unusable, match="Repeated module"):
        book.choose()
