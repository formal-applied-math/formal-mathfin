"""The unattended queue must be bounded, restartable and honest about review."""
from __future__ import annotations

import errno
import fcntl
import json
import shutil

import pytest

from tools.replay import author, integrate, interactive, queue, reach, research, reuse, review
from tools.verify.decl_index import DeclIndex


@pytest.fixture
def work(tmp_path, monkeypatch):
    root = tmp_path / "jobs/libor"
    root.mkdir(parents=True)
    context = tmp_path / "references"
    for sub in ("mathlib/Mathlib", "BrownianMotion/BrownianMotion"):
        (context / sub).mkdir(parents=True)
    (context / "decl-index.json").write_text("base")
    base = "0" * 40
    job = dict(base=base, ref="HEAD", context=str(context), attempts=2,
               image="ghcr.io/formal-applied-math/mathfinlib-verify:" + base,
               labels=["thm:test"], axioms=["MathFinLib.test"], api=[], entries=["mf-test"],
               files=["MathFinLib/Source.lean", "MathFinLibTest/Consumer.lean"])
    (root / "job.json").write_text(json.dumps(job))
    (root / "issues.json").write_text("[]")
    (root / "task.txt").write_text("Derive the martingale.")
    (root / "Consumer.lean").write_text("import MathFinLib\n")
    steps = []

    def run(base, image, context, task, out, prior, spec):
        steps.append(("author", task, prior))
        patch = prior + b"new"
        out.mkdir()
        (out / "candidate.patch").write_bytes(patch)
        receipt = dict(state="turn_completed", checks=1, patch_sha256=author.sha(patch),
                       changed=queue.read_job(out.parent)["files"])
        (out / "receipt.json").write_text(json.dumps(receipt))
        return receipt

    def assemble(job, root, out, source):
        steps.append(("check", source))
        for name in ("checks.log", "nodes.json", "candidate-index.json", "proposal.md",
                     "provenance.json"):
            (out / name).write_text("verified")
        return source + b" verified"

    def evaluate(job, root, out, patch, lens, decision="advance", upgrade="U", fixes=(), scope=""):
        steps.append((lens, patch))
        answer = dict(decision=decision, claim="martingale", evidence="T", fixes=list(fixes),
                      upgrade=upgrade)
        (out / f"{lens}.receipt.json").write_text(json.dumps(dict(
            state="turn_completed", report=json.dumps(answer), lens=lens,
            patch_sha256=author.sha(patch))))
        return answer

    monkeypatch.setattr(queue, "current", lambda job: True)
    monkeypatch.setattr(interactive, "run", run)
    monkeypatch.setattr(integrate, "assemble", assemble)
    monkeypatch.setattr(review, "evaluate", evaluate)
    return root, steps


def test_restart_between_readers_uses_same_checked_patch(work):
    root, steps = work
    assert queue.drain(root.parent, 2) == 3
    assert queue.load(root)["phase"] == "panel"
    assert queue.drain(root.parent, 2) == 0
    assert queue.drain(root.parent, 4) == 0
    assert [s[0] for s in steps] == ["author", "check", *review.LENSES]
    assert all(s[1] == b"new verified" for s in steps[2:])
    assert queue.load(root)["calls"] == 4
    assert queue.load(root)["phase"] == "maintainer_review"


def test_failed_verification_sends_evidence_then_stops_at_the_limit(work, monkeypatch):
    root, steps = work
    def reject(job, root, out, source):
        (out / "checks.log").write_text("failed on U")
        raise integrate.Rejected("type mismatch")
    monkeypatch.setattr(integrate, "assemble", reject)
    assert queue.drain(root.parent, 12) == 3
    # Two attempts, and two rounds that no reader saw.
    assert len(steps) == 4 and "failed on U" in steps[1][1] and steps[1][2] == b"new"
    assert queue.load(root)["phase"] == "exhausted"


@pytest.mark.parametrize("decision", ["stop", "revise", "advance"])
def test_negative_reading_is_never_outvoted(work, monkeypatch, decision):
    root, steps = work
    original = review.evaluate
    def examine(*args, **kwargs):
        if args[-1] == "economics" and args[-2] == b"new verified":
            return original(*args, decision=decision, fixes=["Missing stopping value"],
                            upgrade="An optional corollary", **kwargs)
        return original(*args, **kwargs)
    monkeypatch.setattr(review, "evaluate", examine)
    rc = queue.drain(root.parent, 12)
    if decision == "stop":
        assert rc == 3 and queue.load(root)["phase"] == "blocked"
        assert [s[0] for s in steps] == ["author", "check", "economics"]
    else:
        assert rc == 0 and queue.load(root)["calls"] == 8
        assert "Missing stopping value" in steps[5][1] and "optional corollary" not in steps[5][1]
        assert [s[0] for s in steps[6:]] == ["check", *review.LENSES]


def test_an_edit_to_another_assignments_module_goes_back_before_the_verifier(work, monkeypatch):
    root, steps = work
    other = root.parent / "other"
    other.mkdir()
    (other / "job.json").write_text(json.dumps(dict(
        queue.read_job(root), labels=["thm:other"], axioms=["MathFinLib.other"], entries=["mf-other"],
        files=["MathFinLib/Theirs.lean"])))  # no task yet, so it cannot run
    def widened(files, job):
        if len(steps) == 2:
            raise integrate.Rejected("Edits outside the limits: docs/references.bib")
        return ["MathFinLib/Theirs.lean" if len(steps) == 1 else "MathFinLib/Free.lean"]
    monkeypatch.setattr(integrate, "widened", widened)
    monkeypatch.setattr(integrate, "validate", lambda files, job: [])
    queue.drain(root.parent, 12)
    assert [s[0] for s in steps] == ["author", "author", "author", "check", *review.LENSES]
    assert "Undo your edits to MathFinLib/Theirs.lean" in steps[1][1]
    assert "docs/references.bib" in steps[2][1]
    assert queue.load(root)["phase"] == "maintainer_review" and queue.load(root)["repairs"] == 2


@pytest.mark.parametrize("target", ["branch", "controller", "job.json", "Consumer.lean", "issues.json",
                                     "round-1/verified.patch", "round-1/economics.json",
                                     "round-1/receipt.json", "round-1/economics.receipt.json",
                                     "round-1/provenance.json",
                                     "round-1/checks.log", "round-1/nodes.json",
                                     "round-1/candidate-index.json", "round-1/proposal.md"])
def test_external_change_invalidates_review(work, monkeypatch, target):
    root, steps = work
    queue.drain(root.parent, 2)
    if target == "branch":
        monkeypatch.setattr(queue, "current", lambda job: False)
    elif target == "controller":
        monkeypatch.setattr(queue, "controller", lambda: "new code")
    else:
        with (root / target).open("a") as f:
            f.write(" ")
    assert queue.drain(root.parent, 3) == 3
    assert queue.load(root)["phase"] == "stale"
    assert len(steps) == 3


def test_status_never_advertises_a_patch_on_a_partial_or_inconsistent_review(work):
    root, steps = work
    queue.drain(root.parent, 2)
    state = queue.load(root)
    queue.save(root, state, "maintainer_review", "round-1/verified.patch")
    assert queue.status(root.parent) == 3
    state["panel"]["economics"]["claim"] = "different claim"
    queue.save(root, state, "panel")
    assert queue.drain(root.parent, 2) == 3
    assert queue.load(root)["phase"] == "stale"
    assert len(steps) == 3


def test_base_change_during_review_preserves_verdict_and_stops_spending(work, monkeypatch):
    root, steps = work
    original = review.evaluate
    def change_head(*args, **kwargs):
        monkeypatch.setattr(queue, "current", lambda job: False)
        return original(*args, **kwargs)
    monkeypatch.setattr(review, "evaluate", change_head)
    assert queue.drain(root.parent, 4) == 3
    state = queue.load(root)
    assert state["phase"] == "stale" and state["calls"] == 2
    assert set(state["panel"]) == {"economics"}


def test_busy_lean_slot_and_stop_file_preserve_attempt(work, monkeypatch):
    root, steps = work
    (root / "source.patch").write_bytes(b"submitted")
    with monkeypatch.context() as patch:
        def occupied(*args):
            raise integrate.Busy()
        patch.setattr(integrate, "assemble", occupied)
        assert queue.drain(root.parent, 4) == queue.WAITING
    assert not steps and queue.load(root)["phase"] == "check"
    (root.parent / "STOP").touch()
    assert queue.drain(root.parent, 3) == 3 and not steps
    (root.parent / "STOP").unlink()
    assert queue.drain(root.parent, 0) == 3 and steps == [("check", b"submitted")]
    assert queue.drain(root.parent, 3) == 0


def test_busy_author_can_resume_without_losing_a_round_or_a_call(work, monkeypatch):
    root, steps = work
    with monkeypatch.context() as patch:
        def busy(*args, **kwargs):
            raise interactive.SlotBusy("occupied")
        patch.setattr(interactive, "run", busy)
        assert queue.drain(root.parent, 4) == queue.WAITING
    state = queue.load(root)
    assert state["phase"] == "author" and state["calls"] == state["round"] == 0
    assert not steps and not (root / "round-1").exists()
    assert queue.drain(root.parent, 4) == 0


@pytest.mark.parametrize("error, code, phase", [
    (OSError(errno.ENOSPC, "No space left on device"), 2, "check"),
    (FileNotFoundError(errno.ENOENT, "No such file", "docker"), 2, "check"),
    (FileNotFoundError(errno.ENOENT, "No such file", "/work/src/MathFinLib/Gone.lean"), 3, "blocked")])
def test_a_machine_that_fails_does_not_block_the_proof(work, monkeypatch, error, code, phase):
    root, steps = work
    (root / "source.patch").write_bytes(b"submitted")

    def fail(*args):
        raise error

    monkeypatch.setattr(integrate, "assemble", fail)
    assert queue.drain(root.parent, 4) == code and queue.load(root)["phase"] == phase


def turns(monkeypatch, *patches):
    """Authors who submit these sources in turn. None changes nothing and says why."""
    asked = []

    def run(base, image, context, task, out, prior, spec):
        patch = patches[len(asked)] if patches[len(asked)] is not None else prior
        asked.append(task)
        out.mkdir()
        (out / "candidate.patch").write_bytes(patch)
        receipt = dict(state="turn_completed", checks=0, requests=0, patch_sha256=author.sha(patch), changed=[],
                       report=f"Reason {len(asked)}: the statement fails at zero.")
        (out / "receipt.json").write_text(json.dumps(receipt))
        return receipt

    monkeypatch.setattr(interactive, "run", run)
    return asked


def test_two_authors_who_change_nothing_leave_the_decision_to_the_maintainer(work, monkeypatch):
    root, steps = work
    asked = turns(monkeypatch, None, None)
    assert queue.drain(root.parent, 8) == 3
    state = queue.load(root)
    assert state["phase"] == "blocked" and state["calls"] == 2 and not steps
    assert "Reason 2: the statement fails at zero." in state["note"]
    assert "Test each one" in asked[1] and "Reason 1" in asked[1]


def test_a_second_author_may_do_what_the_first_called_impossible(work, monkeypatch):
    root, steps = work
    asked = turns(monkeypatch, b"one", None, b"two")
    seen = []

    def assemble(job, folder, out, source):
        seen.append(source)
        (out / "checks.log").write_text("blueprint_islands: 1 > baseline 0")
        raise integrate.Rejected("Failed: ratchet") if source == b"one" else integrate.ScopeError("done")

    monkeypatch.setattr(integrate, "assemble", assemble)
    queue.drain(root.parent, 8)
    # A source is judged by the verifier even if its author never called Lean.
    assert seen == [b"one", b"two"] and "Failed: ratchet" in asked[2] and "Reason 2" in asked[2]
    assert "objection" not in queue.load(root)


def test_an_author_whose_lean_never_started_is_a_machine_fault(work, monkeypatch):
    root, steps = work

    def run(base, image, context, task, out, prior, spec):
        out.mkdir()
        (out / "candidate.patch").write_bytes(b"x")
        return dict(state="turn_completed", checks=0, requests=3, patch_sha256=author.sha(b"x"), changed=[])

    monkeypatch.setattr(interactive, "run", run)
    assert queue.drain(root.parent, 8) == 2 and queue.load(root)["phase"] == "interrupted"


def graph(tmp_path, **uses):
    index = tmp_path / "index.json"
    index.write_text(json.dumps(dict(decls=[dict(
        name=n, kind="theorem", module="MathFinLib." + n[0].upper(), path="", line=1, private=False, uses=u,
        type="", type_hash=n, type_uses=[], doc="", attrs=[]) for n, u in uses.items()])))
    return DeclIndex.load(index)


def test_a_question_on_an_island_is_refused_before_any_call(tmp_path, study, monkeypatch):
    index = graph(tmp_path, a1=["a2"], a2=[], b1=[], c1=["a1"])
    nodes = [dict(label="thm:a", name="a2"), dict(label="thm:c", name="c1")]
    assert reach.ground(index, nodes, "MathFinLib.A") == {"a2": "thm:a"}
    assert reach.ground(index, nodes, "MathFinLib.B") == {}
    # An object named in the statement counts as well as the module.
    assert reach.ground(index, nodes, "MathFinLib.B", "∀ x, 0 ≤ a1 x") == {"a2": "thm:a"}
    alone = [*nodes, dict(label="thm:b", name="b1")]
    assert "reaches no landmark" in reach.stranded(index, alone, [["thm:b"]])
    assert "a2 (thm:a)" in reach.stranded(index, [*nodes, dict(label="thm:x", name="a1")], [["thm:x"]])
    root, steps = study
    (root / "interface.txt").write_text("∀ x : ℝ, 0 ≤ x ^ 2")
    monkeypatch.setattr(reach, "proved", lambda base: nodes)
    monkeypatch.setattr(reach, "ground", lambda *a: {})
    with pytest.raises(ValueError, match="would stand alone"):
        queue.freeze(root.parent, 5)
    assert not steps and not (root.parent / "batch.json").exists()


def test_lock_contender_cannot_even_create_the_author_directory(tmp_path, monkeypatch):
    lock = tmp_path / "lock"
    monkeypatch.setenv("LEAN_CHECK_LOCK", str(lock))
    with lock.open("a") as holder:
        fcntl.flock(holder, fcntl.LOCK_EX)
        with pytest.raises(interactive.SlotBusy):
            interactive.run("", "", tmp_path, "", tmp_path / "author")
    assert not (tmp_path / "author").exists()


def test_no_second_supervisor_or_double_spend_on_lost_response(work):
    root, steps = work
    with (root.parent / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with pytest.raises(BlockingIOError):
            queue.drain(root.parent, 4)
    queue.drain(root.parent, 0)
    queue.save(root, queue.load(root), "calling", "uncertain")
    assert queue.drain(root.parent, 8) == 3
    assert queue.load(root)["phase"] == "interrupted" and not steps


def test_new_job_cannot_preempt_a_pending_contribution(work):
    root, steps = work
    queue.drain(root.parent, 1)
    second = root.parent / "aaa"
    second.mkdir()
    for name in queue.INPUTS:
        shutil.copy(root / name, second / name)
    assert queue.drain(root.parent, 8) == 3
    assert queue.load(root)["phase"] == "maintainer_review"
    assert queue.load(second)["phase"] == "blocked"
    assert len(steps) == 5


def test_new_revision_is_not_blocked_by_a_stale_owner(work, monkeypatch):
    root, steps = work
    queue.drain(root.parent, 1)
    replacement = root.parent / "next"
    replacement.mkdir()
    for name in queue.INPUTS:
        shutil.copy(root / name, replacement / name)
    job = queue.read_job(replacement)
    job.update(base="a" * 40, image=job["image"].replace("0" * 40, "a" * 40))
    (replacement / "job.json").write_text(json.dumps(job))
    monkeypatch.setattr(queue, "current", lambda j: j["base"] == "a" * 40)
    assert queue.drain(root.parent, 4) == 3
    assert queue.load(root)["phase"] == "stale"
    assert queue.load(replacement)["phase"] == "maintainer_review"
    assert len(steps) == 7


def test_corrupt_job_cannot_starve_an_independent_assignment(work):
    root, steps = work
    broken = root.parent / "aaa"
    broken.mkdir()
    (broken / "job.json").write_text("{")
    (broken / "state.json").write_text("{")
    assert queue.drain(root.parent, 4) == 3
    assert queue.load(root)["phase"] == "maintainer_review"
    assert len(steps) == 5


def test_model_failure_stops_the_queue_before_more_calls(work, monkeypatch):
    root, steps = work
    def unavailable(*args, **kwargs):
        raise RuntimeError("out of tokens")
    monkeypatch.setattr(interactive, "run", unavailable)
    assert queue.drain(root.parent, 4) == 2
    assert queue.load(root)["phase"] == "interrupted"
    assert queue.drain(root.parent, 4) == 3 and not steps


@pytest.mark.parametrize("file", ["scripts/build.sh", "tools/verify/trunk.toml", "docs/blueprint.md",
                                  "verification_ledger.json", "MathFinLib/../X.lean", "tests/test.py"])
def test_even_an_explicit_manifest_cannot_give_the_author_control_of_its_gates(file):
    paths = ["MathFinLib/T.lean", "MathFinLibTest/T.lean", file]
    with pytest.raises(ValueError):
        integrate.validate(paths, dict(files=paths))


def test_export_requires_a_complete_match_and_preserves_other_records():
    def node(label):
        return json.dumps(dict(leanOk=True, label=label, module="MathFinLib.A", file=""))
    old = "[" + node("a") + "]"
    new = "[" + node("b") + "]"
    result = integrate.merge_nodes(old, new, {"b"})
    assert len(json.loads(result)) == 2 and node("a") in result
    with pytest.raises(integrate.Rejected):
        integrate.merge_nodes(old, new, {"b", "c"})
    with pytest.raises(integrate.Rejected):
        integrate.merge_nodes(old, new.replace("true", "false"), {"b"})


def test_readers_cannot_edit_and_have_no_freeform_pass():
    cmd = author.command(writable=False)
    assert any('":workspace_roots"="read"' in s for s in cmd)
    with pytest.raises(ValueError):
        review.verdict({"decision": "advance"})
    answer = dict(decision="advance", claim="C", evidence="E", fixes=[], upgrade="U")
    assert review.decision(review.verdict(answer)) == "advance"
    assert review.decision(review.verdict(answer | dict(fixes=["Move it"]))) == "revise"
    for fixes in ("Move it", [""], [3], None):
        with pytest.raises(ValueError, match="Malformed"):
            review.verdict(answer | dict(fixes=fixes))


def test_reviewed_seed_and_feedback_repair_the_exact_source(work):
    root, steps = work
    (root / "source.patch").write_bytes(b"prior")
    (root / "feedback.txt").write_text("Make the moment assumption explicit")
    assert queue.drain(root.parent, 4) == 0
    assert steps[0][2] == b"prior" and "moment assumption" in steps[0][1]
    assert steps[1] == ("check", b"priornew")


@pytest.mark.parametrize("fault", ["comment", "internal", "unwired", "unrelated", "reduced", ""])
def test_one_result_has_to_reach_all_three_consumers(tmp_path, fault):
    for name in ("MathFinLib", "benchmarks", "MathFinLibTest"):
        (tmp_path / name).mkdir()
    (tmp_path / "MathFinLib/Libor.lean").write_text(
        "namespace MathFinLib\ntheorem price : True := trivial\nend MathFinLib\n")
    (tmp_path / "MathFinLibTest.lean").write_text(
        "" if fault == "unwired" else "public import MathFinLibTest.Use\n")
    src = "example : True := MathFinLib.price\n"
    use = "MathFinLibTest/Use.lean"
    module = "MathFinLib.Libor" if fault == "internal" else "MathFinLib"
    (tmp_path / use).write_text("import " + module + "\n" + src)
    consumer = tmp_path / "Consumer.lean"
    consumer.write_text("import MathFinLib\n" + ("-- " if fault == "comment" else "") + src)
    entry = {"id": "mf-test", "code": {"lean": src},
             "metadata": {"formalization_status": "reduced_core" if fault == "reduced" else "full"}}
    (tmp_path / "benchmarks/b.json").write_text(json.dumps({"theorems": [entry]}))
    task = {"entries": ["mf-test"], "axioms": ["other" if fault == "unrelated" else "MathFinLib.price"]}
    if fault:
        with pytest.raises(integrate.Rejected):
            integrate.check_use(tmp_path, [use], consumer, task)
    else:
        assert integrate.check_use(tmp_path, [use], consumer, task) == (
            {"MathFinLib.price"}, [{"MathFinLib.price"}] * 2)


def test_new_base_cannot_be_substituted_during_preparation(work, monkeypatch):
    from tools.replay import prepare
    root, _ = work
    monkeypatch.setattr(prepare.subprocess, "check_output", lambda *a, **k: "f" * 40)
    with pytest.raises(ValueError, match="stale"):
        prepare.prepare(root.parent.parent / "another", root)


def test_prepare_freezes_assignment_and_uses_the_matching_cached_sources(work, monkeypatch):
    from tools.replay import prepare
    root, _ = work
    parent = root.parent.parent / "private"
    base = "0" * 40
    shutil.copytree(root.parent.parent / "references", parent / base)
    monkeypatch.setattr(prepare.subprocess, "check_output", lambda *a, **k: base)
    monkeypatch.setattr(prepare.bi, "fetch_issues", lambda: [])
    job = prepare.prepare(parent, root)
    frozen = queue.read_job(job)
    assert frozen["ref"] == "origin/main" and frozen["live"]
    assert frozen["context"] == str(parent / base)
    (root / "task.txt").write_text("Replace the assignment")
    assert (job / "task.txt").read_text() == "Derive the martingale."
    with pytest.raises(FileExistsError):
        prepare.prepare(parent, root)


@pytest.fixture
def study(work, monkeypatch):
    root, steps = work
    job = queue.read_job(root)
    job.update(api=["MathFinLib.test"],
               research={"baseline": "MathFinLib.old", "target": "MathFinLib.test"})
    (root / "job.json").write_text(json.dumps(job))
    (root / "Consumer.lean").write_text("import MathFinLib\ntheorem usePrice : True := MathFinLib.test\n")
    index = root.parent.parent / "references/decl-index.json"
    index.write_text(json.dumps({"decls": [{"name": "MathFinLib.old", "kind": "theorem",
                                           "type_hash": "old", "module": "MathFinLib.Source"}]}))
    ordinary = interactive.run

    def turn(base, image, context, task, out, *, explore=False, prior=b"", spec="codex"):
        if not explore:
            return ordinary(base, image, context, task, out, prior=prior, spec=spec)
        steps.append(("search", task))
        (out / "src").mkdir(parents=True)
        (out / "src/MathFinProbe.lean").write_text("theorem MathFinProbe.result : True := trivial")
        (out / "candidate.patch").write_bytes(b"")
        receipt = dict(state="turn_completed", checks=2, report="Tested a smaller claim", changed=[])
        (out / "receipt.json").write_text(json.dumps(receipt))
        return receipt

    def compiler(job, out, source, *, audit):
        steps.append(("probe" if audit else "control", source))
        if audit:
            return 0, "'MathFinProbe.result' depends on axioms: [propext, Quot.sound]"
        return 1, "file.lean:5:3: error: Type mismatch"

    monkeypatch.setattr(interactive, "run", turn)
    monkeypatch.setattr(research, "compile_probe", compiler)
    return root, steps


def test_unseeded_research_restarts_at_each_boundary(study):
    root, steps = study
    assert queue.drain(root.parent, 0) == 3
    assert queue.load(root)["phase"] == "explore"
    assert len(steps) == 1 and "MathFinLib.old" in steps[0][1]
    assert queue.drain(root.parent, 1) == 3
    assert queue.load(root)["phase"] == "author"
    assert queue.load(root)["round"] == 0
    assert queue.drain(root.parent, 4) == 0
    assert [s[0] for s in steps] == ["control", "search", "probe", "author", "check", *review.LENSES]
    assert "Tested a smaller claim" in steps[3][1] and steps[2][1] in steps[3][1]
    assert "usePrice" not in steps[1][1] + steps[3][1]
    assert steps[3][2] == b""
    assert queue.load(root)["calls"] == 5


@pytest.mark.parametrize("outcome", ["pass", "fail", "missing_audit", "edit", "interruption"])
def test_post_review_experiment_uses_only_the_reviewed_patch_and_preserves_it(
        study, monkeypatch, outcome):
    root, steps = study
    job = queue.read_job(root)
    job["research"]["challenge"] = True
    (root / "job.json").write_text(json.dumps(job))
    assert queue.drain(root.parent, 5) == 3
    assert queue.load(root)["phase"] == "challenge"
    prior = (root / "round-1/verified.patch").read_bytes()
    original = interactive.run
    probes = []

    def run(*args, **kwargs):
        assert kwargs == {"prior": prior, "explore": True, "spec": "codex"}
        task = args[3]
        assert "usePrice" not in task and "Economics reader" in task
        if outcome == "interruption":
            raise RuntimeError("lost response")
        result = original(*args, **kwargs)
        if outcome == "edit":
            result["changed"] = ["MathFinLib/Source.lean"]
        probe = args[4] / "src/MathFinProbe.lean"
        probe.write_text("import MathFinLib\ntheorem MathFinProbe.result : True := MathFinLib.test")
        return result

    def check(job, out, source, *, audit, prior):
        assert audit and "let target := `MathFinLib.test" in source
        assert "getUsedConstants.contains target" in source
        probes.append(prior)
        if len(probes) == 1:
            raise interactive.SlotBusy("busy")
        log = "'MathFinProbe.result' depends on axioms: [propext]"
        if outcome != "missing_audit":
            log += "\nverified downstream proof MathFinProbe.result using MathFinLib.test"
        return int(outcome == "fail"), log

    monkeypatch.setattr(interactive, "run", run)
    monkeypatch.setattr(research, "compile_probe", check)
    assert queue.drain(root.parent, 1) == {"interruption": 2, "edit": 3}.get(outcome, queue.WAITING)
    if outcome in {"pass", "fail", "missing_audit"}:
        assert queue.load(root)["phase"] == "challenge_check"
        assert queue.drain(root.parent, 0) == (0 if outcome == "pass" else 3)
        assert probes == [prior, prior]
    else:
        assert not probes
    expected = {"pass": "maintainer_review", "interruption": "interrupted"}.get(outcome, "blocked")
    assert queue.load(root)["phase"] == expected
    assert queue.load(root)["calls"] == 6
    assert (root / "round-1/verified.patch").read_bytes() == prior
    assert [s[0] for s in steps].count("author") == 1
    if outcome == "pass":
        (root / "challenge/proof.lean").write_text("modified")
        assert queue.drain(root.parent, 0) == 3
        assert queue.load(root)["phase"] == "stale"


def test_challenge_requires_umbrella_import_and_explicit_opt_in(study):
    root, _ = study
    job = queue.read_job(root)
    proof = "import MathFinLib.Foo\ntheorem MathFinProbe.result : True := trivial"
    assert not research.verify(job, root, proof, prior=b"verified")[0]
    job["research"]["challenge"] = "false"
    (root / "job.json").write_text(json.dumps(job))
    with pytest.raises(ValueError, match="boolean"):
        queue.read_job(root)


@pytest.mark.parametrize("count", [0, 3, True, "2"])
def test_search_count_must_be_an_explicit_small_integer(study, count):
    root, steps = study
    job = queue.read_job(root)
    job["research"]["searches"] = count
    (root / "job.json").write_text(json.dumps(job))
    with pytest.raises(ValueError, match="independent searches"):
        queue.read_job(root)
    assert not steps


@pytest.mark.parametrize("accepted", [("research", "alternative"), ("research",),
                                       ("alternative",), ()])
def test_independent_routes_are_bounded_and_only_checked_results_reach_author(
        study, monkeypatch, accepted):
    root, steps = study
    job = queue.read_job(root)
    job["research"]["searches"] = 2
    (root / "job.json").write_text(json.dumps(job))
    original = interactive.run

    def run(*args, **kwargs):
        result = original(*args, **kwargs)
        if kwargs.get("explore"):
            out = args[4]
            result["report"] = f"finding-{out.name}"
            (out / "receipt.json").write_text(json.dumps(result))
            with (out / "src/MathFinProbe.lean").open("a") as f:
                f.write(f"\n-- proof-{out.name}\n")
        return result

    monkeypatch.setattr(interactive, "run", run)
    monkeypatch.setattr(research, "verify", lambda job, lab, proof, *, prior:
                        (lab.name in accepted, "checked " + lab.name))
    assert queue.drain(root.parent, 1) == 3
    assert queue.load(root)["phase"] == "explore"
    assert queue.drain(root.parent, 0) == 3
    assert queue.drain(root.parent, 1) == 3
    assert queue.load(root)["calls"] == 2
    first, second = [s[1] for s in steps if s[0] == "search"]
    assert first != second and "finding-research" not in second and "proof-research" not in second
    assert "usePrice" not in first + second
    if not accepted:
        assert queue.load(root)["phase"] == "blocked"
        assert queue.drain(root.parent, 4) == 3
        assert not any(s[0] == "author" for s in steps)
        return
    assert queue.load(root)["phase"] == "author"
    assert queue.drain(root.parent, 4) == 0
    assert queue.load(root)["calls"] == 6
    task, = [s[1] for s in steps if s[0] == "author"]
    for name in research.searches(job):
        assert (f"finding-{name}" in task) == (name in accepted)
        assert (f"proof-{name}" in task) == (name in accepted)
    (root / "alternative/proof.log").write_text("changed")
    assert queue.drain(root.parent, 0) == 3
    assert queue.load(root)["phase"] == "stale"


@pytest.mark.parametrize("rc,log", [(0, "compiled"), (1, "file: error: Unknown identifier"),
                                    (1, "file: error: Type mismatch\nfile: error: unknown constant"),
                                    (1, "file: error: failed to synthesize instance")])
def test_inconclusive_or_already_solved_task_costs_no_calls(study, monkeypatch, rc, log):
    root, steps = study
    monkeypatch.setattr(research, "compile_probe", lambda *a, **kw: (rc, log))
    assert queue.drain(root.parent, 9) == 3
    assert not steps and queue.load(root)["phase"] == "blocked"
    assert queue.load(root)["calls"] == 0


def test_unverified_result_is_not_passed_to_the_author(study, monkeypatch):
    root, steps = study
    assert queue.drain(root.parent, 0) == 3
    monkeypatch.setattr(research, "compile_probe", lambda *a, **kw:
                        (0, "'MathFinProbe.result' depends on axioms: [sorryAx]"))
    assert queue.drain(root.parent, 9) == 3
    assert queue.load(root)["phase"] == "blocked"
    assert [s[0] for s in steps] == ["control", "search"]


@pytest.mark.parametrize("filename", ["proof.lean", "proof.log", "receipt.json", "finding.txt"])
def test_no_reusing_tampered_research(study, filename):
    root, steps = study
    queue.drain(root.parent, 1)
    (root / "research" / filename).write_text("modified")
    assert queue.drain(root.parent, 4) == 3
    assert queue.load(root)["phase"] == "stale"
    assert len(steps) == 3


def test_must_not_pass_a_seed_or_only_name_target_in_comment(study):
    root, _ = study
    (root / "Consumer.lean").write_text("import MathFinLib\n-- MathFinLib.test\n")
    with pytest.raises(ValueError, match="consumer"):
        queue.read_job(root)
    (root / "source.patch").write_text("an answer")
    with pytest.raises(ValueError, match="without"):
        queue.read_job(root)


def test_no_research_credit_for_repeating_old_statement(study):
    root, _ = study
    index = root.parent.parent / "references/decl-index.json"
    with pytest.raises(integrate.Rejected, match="statement"):
        integrate.check_api(index, index, ["MathFinLib.old"], "MathFinLib.old")


def test_research_identifies_one_downstream_proof(study):
    root, _ = study
    path = root / "Consumer.lean"
    source = path.read_text()
    path.write_text("namespace Desk\n" + source + "end Desk\n")
    evidence = research.audited_consumer(path, "MathFinLib.test")
    assert "env.find? `Desk.usePrice" in evidence and "collectAxioms `Desk.usePrice" in evidence
    assert "let target := `MathFinLib.test" in evidence
    assert "getUsedConstants.contains target" in evidence
    path.write_text(source.replace("theorem usePrice", "example"))
    with pytest.raises(ValueError, match="one named"):
        queue.read_job(root)


def test_compiler_becoming_available_resumes_without_repeating_the_search(study, monkeypatch):
    root, steps = study
    monkeypatch.setenv("LEAN_CHECK_LOCK", str(root.parent / "slot.lock"))
    original = research.verify
    attempts, waits = [], []

    def busy_once(job, out, proof, *, prior):
        attempts.append(proof)
        if len(attempts) == 1:
            raise interactive.SlotBusy("busy")
        return original(job, out, proof)

    monkeypatch.setattr(research, "verify", busy_once)
    monkeypatch.setattr(interactive, "slot_available", lambda: True)
    monkeypatch.setattr(queue.time, "sleep", waits.append)
    assert queue.drain(root.parent, 5, 30) == 0
    assert waits == [10] and len(attempts) == 2 and attempts[0] == attempts[1]
    assert [s[0] for s in steps].count("search") == 1


def test_lean_wait_has_a_shared_bound_and_respects_stop(study, monkeypatch):
    root, steps = study
    monkeypatch.setenv("LEAN_CHECK_LOCK", str(root.parent / "slot.lock"))
    waits = []

    def busy(*args, **kwargs):
        raise interactive.SlotBusy("busy")

    monkeypatch.setattr(research, "discriminate", busy)
    monkeypatch.setattr(interactive, "slot_available", lambda: False)
    monkeypatch.setattr(queue.time, "sleep", waits.append)
    assert queue.drain(root.parent, 5, 23) == queue.WAITING
    assert waits == [10, 10, 3] and queue.load(root)["calls"] == 0

    def stop(seconds):
        waits.append(seconds)
        (root.parent / "STOP").touch()
    monkeypatch.setattr(queue.time, "sleep", stop)
    assert queue.drain(root.parent, 5, 100) == 3
    assert sum(waits) == 33 and not steps


def test_occupied_compiler_does_not_trigger_docker_inside_a_turn(tmp_path, monkeypatch):
    monkeypatch.setattr(interactive, "wait_for_slot", lambda seconds: False)
    monkeypatch.setattr(interactive, "docker", lambda *_: pytest.fail("ran while busy"))
    key = "a" * 16
    assert not interactive.reply(tmp_path, tmp_path, "image", key + ".MathFinProbe")
    assert json.loads((tmp_path / (key + ".json")).read_text())["exit"] == 2


def test_only_new_compiler_invocations_use_the_request_budget(tmp_path, monkeypatch):
    from types import SimpleNamespace
    runs = []
    def run(*args, **kwargs):
        runs.append(args)
        return SimpleNamespace(returncode=1, stdout=b"type mismatch")
    monkeypatch.setattr(interactive.subprocess, "run", run)
    monkeypatch.setattr(interactive, "wait_for_slot", lambda seconds: True)
    first = "c" * 16 + ".MathFinProbe"
    last = "b" * 16 + ".MathFinProbe"
    assert interactive.reply(tmp_path, tmp_path, "image", first, remaining=1)
    assert not interactive.reply(tmp_path, tmp_path, "image", first, remaining=1)
    assert not interactive.reply(tmp_path, tmp_path, "image", last, remaining=0)
    assert len(runs) == 1
    assert json.loads((tmp_path / ("b" * 16 + ".json")).read_text())["exit"] == 3


def test_queued_request_waits_for_an_actual_slot(monkeypatch):
    available = iter([False, False, True])
    monkeypatch.setattr(interactive, "slot_available", lambda: next(available))
    pauses = []
    monkeypatch.setattr(interactive.time, "sleep", pauses.append)
    assert interactive.wait_for_slot(15)
    assert pauses == [2, 2]


def test_search_looks_past_premises_without_claiming_proposition_equality(tmp_path):
    idx = tmp_path / "index.json"
    decl = dict(name="MathFinLib.integral_abs_le_sqrt_integral_sq", kind="theorem",
                module="MathFinLib.Analysis", line=20, type_hash="1",
                type="∀ {α : Type u} {f : α → ℝ}, MemLp f 2 ν → "
                     "∫ (a : α), |f a| ∂ν ≤ √(∫ (a : α), f a ^ 2 ∂ν)")
    idx.write_text(json.dumps({"decls": [decl, dict(decl, name="Secret", private=True)]}))
    proof = """private lemma rms {X : Ω → ℝ} (hi : Integrable (fun ω ↦ X ω ^ 2) μ) :
        (∫ ω, |X ω| ∂μ) ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
      exact proof
    """
    result = reuse.suggestions(idx, proof)
    assert "rms: compare MathFinLib.integral_abs_le_sqrt_integral_sq" in result
    assert "Secret" not in result
    assert not reuse.suggestions(idx, proof.replace("≤", "≥"))
    assert not reuse.suggestions(idx, "/- " + proof + " -/")


def test_ratchet_feedback_identifies_the_changed_helper_and_the_old_counterpart(tmp_path):
    idx = tmp_path / "index.json"
    old = dict(name="MathFinLib.old", kind="theorem", module="MathFinLib.A", type_hash="1")
    new = dict(old, name="_private.MathFinLib.B.0.MathFinLib.helper", module="MathFinLib.B",
               line=20, private=True, type_uses_mathfin=False)
    idx.write_text(json.dumps({"decls": [old, new]}))
    report = reuse.diagnostics(idx, ["MathFinLib/B.lean"])
    assert "MathFinLib.helper (MathFinLib/B.lean:20)" in report
    assert "Same compiled statement" in report and "MathFinLib.old" in report
    assert not reuse.diagnostics(idx, ["MathFinLib/C.lean"])


@pytest.mark.parametrize("passed", [True, False])
def test_repair_turn_never_receives_the_held_out_proof_or_its_name(study, monkeypatch, passed):
    root, steps = study

    def fail(job, root, out, source):
        log = "+ docker run -v /private/Consumer.lean\nchecking independent downstream use\n"
        if passed:
            log += ("verified downstream proof usePrice using MathFinLib.test\n"
                    "independent downstream use passed\nratchet: private_mathlib_shaped: 2\n")
        else:
            log += "/Consumer.lean:11: error: usePrice failed\n" + "hidden goal\n" * 700
        (out / "checks.log").write_text(log)
        raise integrate.Rejected("failed verification")

    monkeypatch.setattr(integrate, "assemble", fail)
    assert queue.drain(root.parent, 3) == 3
    repairs = [s[1] for s in steps if s[0] == "author"]
    assert len(repairs) == 2
    assert all(x not in repairs[-1] for x in ("usePrice", "/private/Consumer.lean", "hidden goal"))
    assert ("private_mathlib_shaped" if passed else "downstream use failed") in repairs[-1]
    assert "usePrice" in (root / "round-1/checks.log").read_text()


@pytest.fixture
def paired(study, monkeypatch):
    root, steps = study
    (root / "interface.txt").write_text("True /- hidden interface -/")
    monkeypatch.setattr(queue.reach, "forecast", lambda root, job: "Potential reach issue")
    original = research.compile_probe

    def compiler(job, out, source, *, audit):
        if audit:
            return original(job, out, source, audit=audit)
        if "variable (proposedResult" in source:
            steps.append(("proposed", source))
            return 0, "compiled"
        steps.append(("baseline", source))
        return 1, "file.lean:5:3: error(lean.invalidField): Invalid field `mp`"

    monkeypatch.setattr(research, "compile_probe", compiler)
    return root, steps


def test_paired_controls_are_private_and_check_both_the_use_and_the_whole_type(paired):
    root, steps = paired
    assert queue.drain(root.parent, 5) == 0
    assert [s[0] for s in steps[:2]] == ["proposed", "baseline"]
    assert "usePrice : True := proposedResult" in steps[0][1]
    assert "usePrice : True := MathFinLib.old" in steps[1][1]
    for name, task, *_ in steps:
        if name in ("search", "author"):
            assert "hidden interface" not in task and "usePrice" not in task
            assert "Potential reach issue" in task
    audit = research.audited_consumer(root / "Consumer.lean", "MathFinLib.test")
    assert "hidden interface" in audit and "⟨MathFinLib.test⟩" in audit
    assert "getUsedConstants.contains target" in audit


def test_same_inputs_checks_both_declarations_without_disclosing_the_design(paired):
    root, steps = paired
    job = queue.read_job(root)
    job["research"]["same_inputs"] = True
    (root / "job.json").write_text(json.dumps(job))
    assert queue.drain(root.parent, 5) == 0
    proposed = steps[0][1]
    assert "input binder mismatch" in proposed and "`MathFinLib.old" in proposed
    assert max(map(len, proposed.splitlines())) <= 100
    assert "mathFinExpectedInputs" not in steps[1][1]
    for name, task, *_ in steps:
        if name in ("search", "author"):
            assert "hidden interface" not in task and "mathFinExpectedInputs" not in task
    code = research.audited_consumer(root / "Consumer.lean", "MathFinLib.test", same_inputs=True)
    assert "input binder mismatch" in code and "mkConstWithFreshMVarLevels reference" in code
    assert "getUsedConstants.contains target" in code


def test_same_inputs_needs_a_boolean_and_paired_control(study):
    root, _ = study
    job = queue.read_job(root)
    for value, message in [("false", "boolean"), (True, "paired interface")]:
        job["research"]["same_inputs"] = value
        with pytest.raises(ValueError, match=message):
            research.validate(job, root)


def test_unsatisfied_input_audit_stops_before_search(paired, monkeypatch):
    root, steps = paired
    job = queue.read_job(root)
    job["research"]["same_inputs"] = True
    (root / "job.json").write_text(json.dumps(job))

    def mismatch(job, out, source, *, audit):
        assert "mathFinExpectedInputs" in source
        return 1, "file.lean:10:0: error: input binder mismatch against MathFinLib.old"

    monkeypatch.setattr(research, "compile_probe", mismatch)
    assert queue.drain(root.parent, 5) == 3
    assert queue.load(root)["phase"] == "blocked" and not steps
    (root / "interface.txt").write_text("False")
    assert queue.status(root.parent) == 3


@pytest.mark.parametrize("rc,log", [(1, "file:4:3: error: Type mismatch"),
                                    (0, "file:4:3: warning(test): warning")])
def test_proposed_interface_must_work_cleanly_before_any_call(paired, monkeypatch, rc, log):
    root, steps = paired
    monkeypatch.setattr(research, "compile_probe", lambda *a, **kw: (rc, log))
    assert queue.drain(root.parent, 5) == 3
    assert not steps and queue.load(root)["phase"] == "blocked"
    assert "Existing theorem" not in (root / "control.log").read_text()


def test_unrelated_named_error_prevents_credit_for_type_mismatch(study, monkeypatch):
    root, _ = study
    log = ("file:1:4: error: Type mismatch\n"
           "file:2:3: error(lean.unknownIdentifier): Unknown identifier")
    monkeypatch.setattr(research, "compile_probe", lambda *a, **kw: (1, log))
    assert queue.drain(root.parent, 5) == 3
    assert queue.load(root)["calls"] == 0


def test_search_and_author_receive_only_public_base_premises(paired):
    root, steps = paired
    idx = root.parent.parent / "references/decl-index.json"
    template = dict(kind="theorem", type_hash="1", module="MathFinLib.Source",
                    type="Premium X ≤ Premium Y", line=1, type_uses=[])
    idx.write_text(json.dumps({"decls": [dict(template, name="MathFinLib.old"),
                                          dict(template, name="MathFinLib.publicLemma"),
                                          dict(template, name="MathFinLib.secret", private=True)]}))
    assert queue.drain(root.parent, 2) == 3
    for _, task, *_ in [s for s in steps if s[0] in ("search", "author")]:
        assert "MathFinLib.publicLemma" in task and "MathFinLib.secret" not in task
        assert "hidden interface" not in task


def test_premise_replay_respects_imports_line_order_and_opaque_proofs(tmp_path):
    from tools.replay.evaluate_premises import examples, summary
    from tools.replay.premises import Premises

    modules = {"Risk.A": "import MathFinLib.B\n-- import MathFinLib.C",
               "B": "module\nimport MathFinLib.C\npublic import MathFinLib.D",
               "C": "", "D": ""}
    for name, text in modules.items():
        path = tmp_path / "MathFinLib" / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def theorem(name, module="Risk.A", line=2, **fields):
        return dict(kind="theorem", type_hash=name, name=name, module="MathFinLib." + module,
                    line=line, type="Premium X ≤ Premium Y", **({"type_uses": []} | fields))

    rows = [theorem("prior"), theorem("object"), theorem("secret", private=True),
            theorem("direct", "B"), theorem("hidden", "C"), theorem("exported", "D"),
            theorem("sibling", line=3), theorem("future", line=4)]
    target = theorem("query", line=3, type_uses=["object"], uses=[d["name"] for d in rows])
    idx = tmp_path / "index.json"

    def replay():
        idx.write_text(json.dumps({"decls": [*rows, target]}))
        records = list(examples(tmp_path, Premises(DeclIndex.load(idx)), {"Risk"}))
        assert summary(records)["all"]["queries"] == 1
        return next(x for x in records if x["name"] == "query")

    first = replay()
    assert first["gold"] == ["direct", "exported", "prior"]
    assert first["external"] == ["direct", "exported"]
    assert sorted(first["neighbours"]) == first["gold"]
    target["uses"] = ["direct"]
    assert replay()["neighbours"] == first["neighbours"]
    del target["type_uses"]
    with pytest.raises(ValueError, match="type_uses"):
        replay()


def test_frozen_budget_survives_restarts_and_zero_budget_still_verifies(paired, capsys):
    root, steps = paired
    queue.freeze(root.parent, 2)
    with pytest.raises(ValueError, match="fresh queue"):
        queue.freeze(root.parent, 20)
    assert queue.drain(root.parent, 1) == 3
    assert queue.drain(root.parent, 32) == 3
    assert queue.drain(root.parent, 32) == 3
    assert [s[0] for s in steps] == ["proposed", "baseline", "search", "probe", "author", "check"]
    capsys.readouterr()
    assert queue.status(root.parent) == 3
    result = json.loads(capsys.readouterr().out)
    assert result["assigned"] == 1 and result["remaining"] == result["first_round"] == 0
    assert result["jobs"][0]["phase"] == "panel"


@pytest.mark.parametrize("change", ["add", "drop", "plan", "budget", "rollback", "receipt", "interface"])
def test_no_paid_work_on_a_changed_batch_even_if_a_job_disappears(paired, change):
    root, steps = paired
    queue.freeze(root.parent, 6)
    assert queue.drain(root.parent, 1) == 3
    plan = root.parent / "batch.json"
    if change == "add":
        shutil.copytree(root, root.parent / "replacement")
    elif change == "drop":
        (root / "job.json").unlink()
    elif change == "plan":
        plan.unlink()
    elif change == "budget":
        plan.write_text(json.dumps(json.loads(plan.read_text()) | {"limit": 30}))
    elif change == "rollback":
        queue.save(root, queue.load(root) | {"calls": 0}, "author")
    elif change == "receipt":
        (root / "research/receipt.json").unlink()
    else:
        (root / "interface.txt").write_text("True")
    count = len(steps)
    assert queue.drain(root.parent, 6) == 3
    assert queue.status(root.parent) == 3
    assert len(steps) == count


def test_frozen_batch_requires_controls_and_preserves_the_denominator(paired, capsys):
    root, steps = paired
    other = root.parent / "more"
    shutil.copytree(root, other)
    with pytest.raises(ValueError, match="Overlapping"):
        queue.freeze(root.parent, 10)
    job = queue.read_job(other)
    for key in ("axioms", "entries", "labels", "files", "api"):
        job[key] = [s.replace("Source", "Next").replace("test", "second") for s in job[key]]
    job["research"]["target"] = "MathFinLib.second"
    (other / "job.json").write_text(json.dumps(job))
    use = other / "Consumer.lean"
    use.write_text(use.read_text().replace("MathFinLib.test", "MathFinLib.second"))
    queue.freeze(root.parent, 9)
    assert queue.drain(root.parent, 9) == 3
    capsys.readouterr()
    assert queue.status(root.parent) == 3
    result = json.loads(capsys.readouterr().out)
    assert result["assigned"] == 2 and result["first_round"] == result["maintainer_review"] == 1
    assert result["remaining"] == 0
    assert {x["phase"] for x in result["jobs"]} == {"maintainer_review", "panel"}


def test_frozen_run_does_not_count_a_repair_as_first_round(paired, capsys, monkeypatch):
    root, _ = paired
    assemble = integrate.assemble

    def fail_first(job, root, out, source):
        if out.name == "round-1":
            (out / "checks.log").write_text("failed")
            raise integrate.Rejected("repair")
        return assemble(job, root, out, source)

    monkeypatch.setattr(integrate, "assemble", fail_first)
    queue.freeze(root.parent, 6)
    assert queue.drain(root.parent, 8) == queue.drain(root.parent, 0) == 0
    capsys.readouterr()
    assert queue.status(root.parent) == 0
    result = json.loads(capsys.readouterr().out)
    assert result["first_round"] == 0 and result["maintainer_review"] == 1
    assert result["remaining"] == 0


def test_evidence_from_another_patch_is_rejected_at_the_reader(paired, monkeypatch):
    root, steps = paired
    original = review.evaluate
    monkeypatch.setattr(review, "evaluate",
                        lambda job, root, out, patch, lens, scope: original(job, root, out, b"old", lens))
    queue.freeze(root.parent, 5)
    assert queue.drain(root.parent, 5) == 3
    assert queue.load(root)["phase"] == "stale" and steps[-1] == ("economics", b"old")


def test_recovery_preserves_proof_and_evidence_but_does_not_skip_a_round(paired, monkeypatch):
    root, steps = paired
    assemble = integrate.assemble

    def damage(job, root, out, source):
        if out.name == "round-1":
            raise integrate.Damaged(["MathFinLib/AxiomAudit.lean"], b"retained proof")
        return assemble(job, root, out, source)

    monkeypatch.setattr(integrate, "assemble", damage)
    queue.freeze(root.parent, 6)
    assert queue.drain(root.parent, 2) == 3
    assert queue.load(root)["phase"] == "author"
    assert (root / "round-1/source.patch").read_bytes() == b"new"
    assert (root / "round-1/recovery.patch").read_bytes() == b"retained proof"
    assert queue.drain(root.parent, 4) == 0
    author_turns = [s for s in steps if s[0] == "author"]
    assert author_turns[-1][2] == b"retained proof"
    assert "Restored the base copies of MathFinLib/AxiomAudit.lean" in author_turns[-1][1]
    assert all(s[1] == b"retained proofnew verified" for s in steps[-3:])


def test_shared_files_preserve_the_history_and_unassigned_benchmarks(work):
    root, _ = work
    job = queue.read_job(root)
    for name, fmt in (("MathFinLib/AxiomAudit.lean", "#print axioms MathFinLib.{}"),
                      ("MathFinLib/Blueprint.lean", 'attribute [blueprint "thm:{}"'),
                      ("MathFinLibTest.lean", "import MathFinLibTest.{}"),
                      ("MathFinLibExamples.lean", "* `Applications.{}`: a use"),
                      ("docs/references.bib", "@article{{{},"),
                      ("docs/coverage.md", "### {}")):
        a, b, c = (fmt.format(key) + "\n" for key in ("old", "other", "test"))
        assert integrate.preserved(name, a + b, a + c + b, job)
        assert not integrate.preserved(name, a + b, c + b, job)
        assert not integrate.preserved(name, a + b, b + a + c, job)
    rows = [{"id": "mf-old", "description": "old"}, {"id": "mf-test"}]
    original = json.dumps({"theorems": rows})
    def check():
        return integrate.preserved("benchmarks/test.json", original,
                                   json.dumps({"theorems": rows}), job)
    rows[-1]["description"] = "new claim"
    assert check()
    rows[0]["description"] = "wrong"
    assert not check()
    assert not integrate.preserved("benchmarks/test.json", original, original[:14], job)


def test_new_credit_is_bound_to_assignment_and_old_credit_is_preserved(work):
    root, _ = work
    credit = "/-\nCopyright (c) 2026 A. Silva. All rights reserved.\nAuthors: A. Silva\n-/\n"
    integrate.check_credit("Test.lean", None, credit, "A. Silva")
    integrate.check_credit("Test.lean", credit, credit + "module\n", "Another")
    with pytest.raises(integrate.Rejected, match="declared contributor"):
        integrate.check_credit("Test.lean", None, credit, "Another")
    with pytest.raises(integrate.Rejected, match="original credit"):
        integrate.check_credit("Test.lean", credit, credit.replace("Silva", "Other"), None)
    data = dict(queue.read_job(root), contributor="Name\nother")
    (root / "job.json").write_text(json.dumps(data))
    with pytest.raises(ValueError, match="one line"):
        queue.read_job(root)


def test_reviewer_can_distinguish_authored_sources_from_verifier_outputs(work):
    root, _ = work
    job = queue.read_job(root)
    manifest = dict(authored=job["files"], regenerated=["verification_ledger.json"],
                    source_sha256=author.sha(b"original"), assembled_sha256=author.sha(b"built"))
    path = root / "provenance.json"
    path.write_text(json.dumps(manifest))
    text = review.provenance(job, root, b"built")
    assert "MathFinLib/Source.lean" in text.split("supervisor independently")[0]
    assert "verification_ledger.json" in text.split("supervisor independently")[1]
    with pytest.raises(ValueError, match="provenance"):
        review.provenance(job, root, b"edited")
    for key, change in [("regenerated", job["files"]), ("authored", ["verification_ledger.json"])]:
        path.write_text(json.dumps(manifest | {key: change}))
        with pytest.raises(ValueError, match="provenance"):
            review.provenance(job, root, b"built")


def test_chain_scenario_distinguishes_estimate_and_compiled_outcome():
    from types import SimpleNamespace

    def compute(rows):
        hops = {r["name"]: r["hop"] for r in rows}
        return SimpleNamespace(hops=hops, share=lambda k: sum(h <= k for h in hops.values()) / len(hops),
                               dist={"risk": 3}, mentioned=lambda row: {"risk"})

    chain = SimpleNamespace(compute=compute)
    old = [dict(name="baseline", hop=4), *(dict(name=str(n), hop=3) for n in range(3))]
    job = dict(api=["next", "gap"], files=[], research=dict(baseline="baseline"))
    estimate = queue.reach.report(chain, job, 250, old)
    assert "Possible" in estimate and "250 to 500" in estimate
    bad = old + [dict(name="next", hop=4), dict(name="gap", hop=4)]
    diagnosis = queue.reach.report(chain, job, 250, old, bad)
    assert "Compiled" in diagnosis and "next at hop 4" in diagnosis and "gap at hop 4" in diagnosis
    assert "baseline at hop" not in diagnosis and "risk (distance 3)" in diagnosis
    better = old + [dict(name="next", hop=2), dict(name="gap", hop=2)]
    assert not queue.reach.report(chain, job, 250, old, better)
    job["research"]["baseline"] = "1"
    assert not queue.reach.report(chain, job, 250, old)


def test_compiler_client_detects_lost_history_without_starting_lean(tmp_path):
    import subprocess
    import sys

    directory = tmp_path / "compiler"
    base = directory / "original/docs"
    base.mkdir(parents=True)
    for file in ("lean.py", "records.py"):
        shutil.copyfile(author.HERE / file, directory / file)
    src = tmp_path / "src"
    (src / "docs").mkdir(parents=True)
    (base / "coverage.md").write_text("## History\n## Older\n")
    for headings, code in (("## History\n", 1), ("## History\n## New\n## Older\n", 0)):
        (src / "docs/coverage.md").write_text(headings)
        result = subprocess.run([sys.executable, "-B", str(directory / "lean.py"), "--records"],
                                cwd=src, text=True, capture_output=True)
        assert result.returncode == code
        assert ("Restore from" in result.stdout) == bool(code)
        assert not (src / ".requests").exists()


def test_records_reports_multiple_failures_using_only_the_base_tests(tmp_path):
    import os
    import subprocess
    import sys

    client = tmp_path / "compiler"
    base = client / "original"
    src = tmp_path / "src"
    for folder in (base, src):
        (folder / "tests").mkdir(parents=True)
    for file in ("lean.py", "records.py"):
        shutil.copyfile(author.HERE / file, client / file)
    (base / "gate.py").write_text("from pathlib import Path\ndef edited(): return Path('claim').read_text()\n")
    for f, test, problem in [
        ("test_values.py", "test_benchmark_citations_resolve", "ambiguous citation"),
        ("test_ratchet.py", "test_source_metrics_do_not_rise", "unused input"),
    ]:
        (base / "tests" / f).write_text(
            f"from gate import edited\ndef {test}():\n    assert edited() == 'ok', '{problem}'\n")
        (src / "tests" / f).write_text("raise RuntimeError('candidate tests ran')\n")
    (src / "gate.py").write_text("raise RuntimeError('candidate tools ran')\n")
    for claim, code in (("broken", 1), ("ok", 0)):
        (src / "claim").write_text(claim)
        result = subprocess.run([sys.executable, "-B", str(client / "lean.py"), "--records"],
                                cwd=src, env=dict(os.environ, PYTHONPATH=str(src)),
                                text=True, capture_output=True)
        assert result.returncode == code and not result.stderr
        for problem in ("ambiguous citation", "unused input"):
            assert (problem in result.stdout) == bool(code)
        assert not (src / ".requests").exists()


def test_reach_advice_only_names_real_related_results_in_scope():
    from types import SimpleNamespace

    reach = SimpleNamespace(dist={"remote": 3, "market": 1, "near": 2},
                            mentioned=lambda d: set(d["concepts"]))
    theorem = dict(kind="theorem", module="MathFinLib.A", concepts=["remote", "market"])
    rows = {"before": dict(theorem, concepts=["remote"]),
            "consumer": theorem, "private": dict(theorem, private=True),
            "other": dict(theorem, module="MathFinLib.B"),
            "unrelated": dict(theorem, concepts=["market", "near"])}
    assert queue.reach.callers(reach, rows, ["before"], ["MathFinLib/A.lean"]) == [
        "consumer in MathFinLib/A.lean also concerns market"]


def test_forecast_keeps_legacy_and_compiled_distances_on_their_own_baselines(monkeypatch):
    legacy = "chain_beyond_r3_permille"
    compiled = "chain_beyond_r3_indexed_permille"
    calls = []

    def score(chain, job, limit, old, new):
        calls.append((limit, old[0]["type_uses"], new[0]["type_uses"]))
        return "regression" if limit == 245 else ""

    monkeypatch.setattr(queue.reach, "report", score)
    old, new = [{"type_uses": ["A"]}], [{"type_uses": ["B"]}]
    limits = {legacy: 245, compiled: 264}
    assert queue.reach.reports(None, {}, limits, old, new) == legacy + "\nregression"
    assert calls == [(264, ["A"], ["B"]), (245, None, None)]
    assert old[0]["type_uses"] == ["A"]
    with pytest.raises(ValueError, match="statement references"):
        queue.reach.reports(None, {}, limits, old, [{}])


def test_revalidation_checks_the_use_and_does_not_inherit_reviews(paired, monkeypatch):
    from tools.replay import recheck

    root, steps = paired
    source = root.parent.parent / "prior.patch"
    source.write_bytes(b"old source")
    monkeypatch.setattr(recheck, "transplant", lambda job, patch, out: patch + b" ported")
    out = root.parent.parent / "new-check"
    recheck.recheck(root, source, out)
    assert (out / "rechecked.patch").read_bytes() == b"old source ported verified"
    assert [s[0] for s in steps] == ["proposed", "baseline", "check"]
    assert not (root / "state.json").exists()
    assert not (out / "state.json").exists()
    assert json.loads((out / "inputs.json").read_text())["submitted"] == queue.digest(source)
    with pytest.raises(FileExistsError):
        recheck.recheck(root, source, out)


def test_main_advancing_during_revalidation_prevents_a_handoff(paired, monkeypatch):
    from tools.replay import recheck

    root, _ = paired
    source = root.parent.parent / "prior.patch"
    source.write_bytes(b"proof")
    monkeypatch.setattr(recheck, "transplant", lambda job, patch, out: patch)
    status = iter([True, False])
    monkeypatch.setattr(queue, "current", lambda job: next(status))
    out = root.parent.parent / "new-check"
    with pytest.raises(ValueError, match="changed during verification"):
        recheck.recheck(root, source, out)
    assert not (out / "rechecked.patch").exists()


def test_two_individually_tolerable_changes_can_exceed_the_combined_limit():
    from types import SimpleNamespace

    old = [dict(name="remote", hop=4), *(dict(name=str(i), hop=2) for i in range(9))]
    hops = {d["name"]: d["hop"] for d in old}
    chain = SimpleNamespace(compute=lambda _: SimpleNamespace(hops=hops, share=lambda _: 0.9))
    jobs = [dict(api=[n], research=dict(baseline="remote")) for n in ("A", "B")]
    assert not any(queue.reach.report(chain, job, 200, old) for job in jobs)
    warning = queue.reach.report(chain, {"cohort": jobs}, 200, old)
    assert "100 to 250" in warning and "combined sources" in warning


def test_new_blueprint_edges_must_survive_a_walk_through_the_proof(tmp_path):
    idx = tmp_path / "index.json"
    nodes = [dict(name=n, label="thm:" + n, uses=[]) for n in ("new", "old", "topic")]
    idx.write_text(json.dumps({"decls": [
        dict(name=n, kind="theorem", type_hash=n, module="MathFinLib.A", uses=uses,
             private=(n == "helper"))
        for n, uses in (("new", ["helper"]), ("helper", ["old"]), ("old", []), ("topic", []))
    ]}))
    labels = {"thm:new"}
    previous = [dict(n) for n in nodes]
    nodes[0]["uses"] = ["thm:old"]
    integrate.check_edges(previous, nodes, labels, idx)
    nodes[0]["uses"] = ["thm:topic"]
    with pytest.raises(ValueError, match="does not depend on topic"):
        integrate.check_edges(previous, nodes, labels, idx)
    # An unchanged historical link is outside this contribution.
    integrate.check_edges(nodes, nodes, labels, idx)
    nodes[0]["uses"] = ["thm:unknown"]
    with pytest.raises(ValueError, match="Unsupported blueprint edge"):
        integrate.check_edges(previous, nodes, labels, idx)


def test_every_file_the_formalization_generator_writes_counts_as_generated():
    """A corpus entry moves the counts in each registry entry's file too, and the author may not write those."""
    from tools import formalization_yaml
    written = formalization_yaml.documents(formalization_yaml.ROOT)
    assert len(written) > 1 and all(map(integrate.derived, written))
    assert not integrate.derived("Palomar/FTAP/Solution.lean") and not integrate.derived("docs/coverage.md")


def test_the_issue_check_counts_what_the_change_adds_and_not_what_the_base_already_had():
    """Issues move on after the base. On 2026-12-23 two changes were refused over nodes neither had touched."""
    last = "blueprint ↔ issues: 588 nodes (81 frontier), 395 issues/PRs naming nodes, {} problem(s)"
    before = "\n".join(["note (relabelled from main at merge): #1: x", "#910 names `thm:far`, which is not a node",
                        last.format(1)])
    after = "\n".join(["Preview with proposed PR links. No delivery has been recorded.",
                       "#910 names `thm:far`, which is not a node", "proposed PR names unknown node `thm:typo`",
                       last.format(2)])
    assert integrate.problems(after) - integrate.problems(before) == {"proposed PR names unknown node `thm:typo`"}
    for broken in ("", "Traceback (most recent call last):\nKeyError: 'state'"):
        with pytest.raises(RuntimeError, match="did not finish"):
            integrate.problems(broken)


def test_a_link_to_an_upstream_definition_is_not_judged_by_the_library_index(tmp_path):
    """The index lists the library's own names, so it never shows a use of `IsPreBrownianReal`."""
    idx = tmp_path / "index.json"
    idx.write_text(json.dumps({"decls": [dict(name="new", kind="theorem", type_hash="n", module="MathFinLib.A",
                                              uses=[])]}))
    nodes = [dict(name="new", label="thm:new", uses=["def:bm"]), dict(name="Upstream.IsBM", label="def:bm", uses=[])]
    integrate.check_edges([], nodes, {"thm:new"}, idx)


def test_false_blueprint_edge_names_the_real_shared_object_without_crossing_scope(tmp_path):
    idx = tmp_path / "index.json"
    rows = [dict(name=n, kind=k, type_hash=n, type_uses=uses, uses=uses,
                 module="MathFinLib.A") for n, k, uses in [
                     ("risk", "def", []), ("dual", "theorem", ["risk"]),
                     ("utility", "theorem", ["risk"])]]
    idx.write_text(json.dumps({"decls": rows}))
    nodes = [dict(name="dual", label="D", uses=["U"]), dict(name="utility", label="U", uses=[])]
    with pytest.raises(ValueError, match="Shared objects in both statements: risk"):
        integrate.check_edges([], nodes, {"D"}, idx)
    nodes.append(dict(name="risk", label="R", uses=[]))
    nodes[0]["uses"] = nodes[1]["uses"] = ["R"]
    integrate.check_edges([], nodes, {"D", "U", "R"}, idx)


def test_blueprint_context_distinguishes_shared_definitions_from_proof_references():
    rows = [
        dict(name="law", kind="def"), dict(name="payoff", kind="structure"),
        dict(name="privateObject", kind="def", private=True),
        dict(name="bound", kind="theorem", type_uses=["law", "payoff", "privateObject"],
             uses=["proofOnly"]),
        dict(name="other", kind="theorem", type_uses=["law", "privateObject"]),
    ]
    nodes = [dict(name=n, label="label-" + n) for n in ("other", "proofOnly", "payoff")]
    context = queue.reach.blueprint_context("bound", rows, nodes)
    assert "law (untagged). Also in other" in context
    assert "payoff (label-payoff)" in context and "axiom guard" in context
    assert "privateObject" not in context and "proofOnly" not in context
    rows[3]["type_uses"] = None
    assert not queue.reach.blueprint_context("bound", rows, nodes)
    nodes.append(dict(name="bound", label="original"))
    context = queue.reach.blueprint_context("bound", rows, nodes)
    assert "already has blueprint label original" in context and "untagged" not in context


def test_outer_notebook_stop_applies_during_solver(paired):
    root, steps = paired
    stop = root.parent.parent / "STOP"
    stop.touch()
    assert queue.drain(root.parent, 10, stop=stop) == 3
    assert not steps


def test_verified_refutation_prevents_positive_authoring(paired, monkeypatch):
    root, steps = paired
    job = queue.read_job(root)
    job["research"].update(classify=True, searches=2)
    (root / "job.json").write_text(json.dumps(job))
    (root / "Consumer.lean").write_text(
        "import MathFinLib\ntheorem ResearchUse : True := MathFinLib.test\n")
    original = research.compile_probe

    def compiler(job, out, source, *, audit):
        rc, log = original(job, out, source, audit=audit)
        if audit:
            log += "\n" + author.sha(source.encode()) + "-refutation"
        return rc, log

    monkeypatch.setattr(research, "compile_probe", compiler)
    assert queue.drain(root.parent, 12) == 3
    assert (root / "research/scope.txt").read_text() == "refutation"
    assert "negation" in queue.load(root)["note"]
    assert [s[0] for s in steps] == ["proposed", "baseline", "search", "probe"]


@pytest.mark.parametrize("roles,expected", [
    (["fragment", "fragment", "full"], 3), (["full", "fragment"], 2),
    (["fragment", "full"], 2), (["fragment", "refutation"], 2)])
def test_only_combine_verified_fragments_when_needed(paired, monkeypatch, roles, expected):
    root, steps = paired
    job = queue.read_job(root)
    job["research"].update(classify=True, searches=2)
    (root / "job.json").write_text(json.dumps(job))
    (root / "Consumer.lean").write_text(
        "import MathFinLib\ntheorem ResearchUse : True := MathFinLib.test\n")
    original = research.compile_probe
    which = iter(roles)

    def compile(job, out, source, *, audit):
        rc, log = original(job, out, source, audit=audit)
        return rc, log + ("\n" + author.sha(source.encode()) + "-" + next(which) if audit else "")

    monkeypatch.setattr(research, "compile_probe", compile)
    assert queue.drain(root.parent, expected) == 3
    tasks = [task for name, task, *_ in steps if name == "search"]
    assert len(tasks) == expected
    assert all("Tested a smaller claim" not in task for task in tasks[:2])
    if expected == 3:
        assert tasks[2].count("Tested a smaller claim") == 2
    assert queue.load(root)["phase"] == ("blocked" if "refutation" in roles else "author")
    assert queue.drain(root.parent, 0) == 3
    assert queue.load(root)["calls"] == expected


def test_busy_between_controls_preserves_only_matching_hypothesis(paired, monkeypatch):
    root, steps = paired
    original = research.compile_probe
    count = 0

    def compile(job, out, source, *, audit):
        nonlocal count
        if "variable (proposedResult" not in source:
            count += 1
            if count == 1:
                raise interactive.SlotBusy("busy")
        return original(job, out, source, audit=audit)

    monkeypatch.setattr(research, "compile_probe", compile)
    spec = queue.read_job(root)
    with pytest.raises(interactive.SlotBusy):
        research.discriminate(root, spec)
    assert research.discriminate(root, spec)[0]
    assert [step[0] for step in steps] == ["proposed", "baseline"]
    (root / "interface.txt").write_text("False")
    research.discriminate(root, spec)
    assert [step[0] for step in steps] == ["proposed", "baseline", "proposed", "baseline"]


def test_waiter_joins_the_same_os_lock_and_keeps_it_until_release(tmp_path):
    import threading

    slot = tmp_path / "shared.lock"
    idle = interactive.WaitBudget(8, lambda: False)
    with slot.open("a") as current, slot.open("a") as next_fd, slot.open("a") as other:
        fcntl.flock(current, fcntl.LOCK_EX)
        timer = threading.Timer(0.25, fcntl.flock, args=(current, fcntl.LOCK_UN))
        timer.start()
        try:
            with idle.active():
                interactive.acquire(next_fd)
            assert idle.seconds < 8
            with pytest.raises(BlockingIOError):
                fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
            next_fd.close()
            interactive.acquire(other)
        finally:
            timer.join()


def test_stop_while_waiting_does_not_take_the_slot(tmp_path):
    slot = tmp_path / "shared.lock"
    calls = []
    idle = interactive.WaitBudget(15, lambda: calls.append(True) or len(calls) >= 2)
    with slot.open("a") as current, slot.open("a") as next_fd:
        fcntl.flock(current, fcntl.LOCK_EX)
        with idle.active(), pytest.raises(BlockingIOError, match="Paused"):
            interactive.acquire(next_fd)
        assert idle.seconds < 15
        with pytest.raises(BlockingIOError):
            interactive.acquire(next_fd)


def test_maintainer_edit_appends_authorship_without_changing_existing_notices():
    old = "/-\nCopyright (c) 2025 A. Silva. All rights reserved.\nAuthors: A. Silva, B. Lima\n-/\n"
    name = integrate.MAINTAINER
    updated = old.replace("B. Lima", "B. Lima, " + name)
    integrate.check_credit("Source.lean", old, updated, name)
    integrate.check_credit("Source.lean", updated, updated, name)
    for wrong in (old, updated.replace("2025", "2026"), updated.replace("A. Silva, ", ""),
                  updated.replace("A. Silva, B. Lima", "B. Lima, A. Silva"),
                  updated.replace(name, name + ", " + name), updated.replace("Lima", "Other")):
        with pytest.raises(integrate.Rejected):
            integrate.check_credit("Source.lean", old, wrong, name)
    with pytest.raises(integrate.Rejected, match="original credit"):
        integrate.check_credit("Source.lean", old, updated, None)
    with pytest.raises(integrate.Rejected, match="Ambiguous"):
        integrate.check_credit("Source.lean", "module\n", "module\n", name)
