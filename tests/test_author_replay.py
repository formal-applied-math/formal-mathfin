"""Offline checks on the historical Codex replay. No model, Lean or network."""
import json
import shutil

import pytest

from tools.replay import author, check


def test_tasks_and_references_are_separate():
    cases = author.cases()
    rubric = json.loads((author.HERE / "obligations.json").read_text())
    assert set(cases) == set(rubric) | {"crr-informed"}
    assert cases["crr-informed"]["base"] != cases["crr"]["base"]
    assert author.prompt(cases["crr-informed"]) == author.prompt(cases["crr"])
    for case in cases.values():
        text = author.prompt(case)
        assert case["task"] in text and case["reference"] not in text
        assert case["base"] not in text
    cmd = author.command()
    assert "--no-subagents" in cmd and "--ephemeral" in cmd
    assert "permissions.replay.network.enabled=false" in cmd
    assert 'web_search="disabled"' in cmd


def test_completed_response_is_only_execution_evidence():
    lines = [json.dumps(event) for event in [
        {"type": "item.completed", "item": {"type": "command_execution", "exit_code": 0}},
        {"type": "item.completed", "item": {
            "type": "agent_message", "phase": "final_answer", "text": "proved everything"}},
        {"type": "turn.completed", "usage": {"output_tokens": 20}}]]
    events = "\n".join(lines)
    assert author.execution(events, 0)["state"] == "turn_completed"
    assert author.execution(events, 124)["state"] == "timeout"
    for bad in [events + "\n{", events + '\n{"type":"error"}', events + "\nnull",
                events + "\n" + lines[2], "\n".join(lines[1:]), lines[0], ""]:
        assert author.execution(bad, 0)["state"] == "execution_error"
    assert author.execution(events, 1)["state"] == "execution_error"


def test_restore_reproduces_all_changed_sources(tmp_path):
    before = tmp_path / "before"
    before.mkdir()
    (before / "One.lean").write_text("def n := 2\n")
    (before / "Old.lean").write_text("def old := 1\n")
    src = tmp_path / "src"
    src.mkdir()
    (src / "One.lean").write_text("def n := 3\n")
    (src / "New.lean").write_text("def new := 1\n")
    names, patch = author.difference(before, src)
    assert names == ["New.lean", "Old.lean", "One.lean"]
    restored = tmp_path / "restore"
    shutil.copytree(before, restored)
    author.apply_patch(restored, patch)
    assert author.source_files(restored) == author.source_files(src)
    (src / "link").symlink_to(before)
    with pytest.raises(ValueError, match="Unsafe"):
        author.difference(before, src)


def test_resume_requires_the_same_patch_and_fresh_evidence(tmp_path):
    case = author.cases()["crr"]
    prev = tmp_path / "direct" / "crr"
    prev.mkdir(parents=True)
    out = tmp_path / "repair1" / "crr"
    patch = b"saved patch"
    (prev / "candidate.patch").write_bytes(patch)
    receipt = dict(case="crr", base=case["base"], arm="direct", patch_sha256=author.sha(patch))
    (prev / "receipt.json").write_text(json.dumps(receipt))
    (prev / "feedback.txt").write_text("diagnostic")
    assert author.previous(case, "repair1", out) == (patch, "diagnostic")
    (prev / "feedback.txt").write_text(" ")
    with pytest.raises(ValueError, match="new evidence"):
        author.previous(case, "repair1", out)
    (prev / "candidate.patch").write_bytes(b"changed")
    with pytest.raises(ValueError, match="do not match"):
        author.previous(case, "repair1", out)


def test_pins_and_transitive_rebuilds(tmp_path):
    base, trial = tmp_path / "image", tmp_path / "trial"
    (base / "MathFin").mkdir(parents=True)
    (base / check.LIB / "MathFin").mkdir(parents=True)
    for pin in ["lean-toolchain", "lake-manifest.json"]:
        (base / pin).write_text("fixed")
    for name, src in [("A", ""), ("B", "public import MathFin.A"),
                      ("C", "import MathFin.B\nimport MathFin.D"), ("D", "")]:
        (base / "MathFin" / f"{name}.lean").write_text(src)
        (base / check.LIB / "MathFin" / f"{name}.olean").touch()
    shutil.copytree(base, trial)
    (trial / "MathFin/A.lean").write_text("def n := 0")
    assert check.plan(trial, base, ["MathFin.C"]) == {
        "MathFin.A": True, "MathFin.B": True, "MathFin.D": False, "MathFin.C": True}
    (trial / "MathFin/B.lean").write_text("import MathFin.C")
    with pytest.raises(ValueError, match="cyclic"):
        check.plan(trial, base, ["MathFin.C"])
    (trial / "lean-toolchain").write_text("drift")
    with pytest.raises(ValueError, match="pin mismatch"):
        check.plan(trial, base, ["MathFin.C"])


def test_incomplete_or_dirty_axiom_probes_fail():
    clean = "'A' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
    assert check.axioms_clean(clean, ["A"])
    assert not check.axioms_clean(clean, ["A", "B"])
    assert not check.axioms_clean(clean.replace("propext", "sorryAx"), ["A"])
    assert not check.axioms_clean(clean.replace("propext", "myAxiom"), ["A"])


def test_interactive_requests_carry_only_a_module_name(tmp_path):
    from tools.replay import interactive as lab

    key = "0a1b2c3d4e5f6789"
    assert lab.request(key + ".MathFinLib.A") == (key, "MathFinLib.A")
    for mod in ["MathFinLib.A/../x", "MathFinLib..A", "MathFinLib.A --entry x",
                "MathFinLib.A;pwd", "Lean", "MathFinLib.\nA"]:
        with pytest.raises(ValueError):
            lab.request(key + "." + mod)
    cmd = lab.docker("local-image", tmp_path)
    assert cmd[cmd.index("--network") + 1] == "none"
    assert all(cmd[i + 1].endswith(":ro") for i, arg in enumerate(cmd) if arg == "-v")
    assert "docker.sock" not in str(cmd) and "--pull=never" in cmd
    assert lab.ignored(tmp_path, tmp_path, []) == {".requests", "MathFinProbe.lean"}
    assert lab.ignored(tmp_path, tmp_path / "tools", ["__pycache__", "x.py"]) == {"__pycache__"}


def test_independent_consumer_must_use_the_umbrella(tmp_path):
    consumer = tmp_path / "Bad.lean"
    consumer.write_text("import MathFinLib\nimport MathFinLibFrontier\n")
    with pytest.raises(ValueError, match="public"):
        check.check(tmp_path, tmp_path, [], [], tmp_path, [], consumer=consumer)
