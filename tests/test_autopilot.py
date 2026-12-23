"""The unattended runner: what it does when a call is refused, a step keeps failing or main moves."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import time
from types import SimpleNamespace

import pytest

from tools.autopilot import desk, report, runner
from tools.discovery import session
from tools.replay import engine, integrate, interactive, queue

BASE, HEAD = "a" * 40, "b" * 40
PROPOSAL = dict(module="MathFinLib.Risk.X", question="How large is the loss?", baseline="MathFinLib.old",
                hypotheses="A finite horizon.", economic_use="A desk sizes its buffer.")


@pytest.fixture
def home(tmp_path, monkeypatch):
    root = tmp_path / "home"
    root.mkdir()
    (root / "config.json").write_text(json.dumps(dict(contributor="A Person", free_gb=0)))
    with desk.locked(root):
        pass
    monkeypatch.setattr(desk, "fetch", lambda: BASE)
    monkeypatch.setattr(desk, "references", lambda home, base: home / "work" / base)
    monkeypatch.setattr(desk, "consistent", lambda base, tracker: True)
    monkeypatch.setattr(desk, "next_area", lambda home, base, index: ("Risk", []))
    monkeypatch.setattr(runner.prepare, "tracker", lambda: b"[]")
    monkeypatch.setattr(runner.session, "plan", lambda book, *a, **k: (book / "plan.json").write_text("{}"))
    return root


def write(path: Path, value: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value))


def turn(book: Path, role: str, state: str = "turn_completed", **extra) -> None:
    write(book / f"turn-{role}/reservation.json", {})
    write(book / f"turn-{role}/receipt.json", dict(state=state, **extra))


def job(book: Path, phase: str, **extra) -> None:
    write(book / "jobs/investigation/state.json",
          dict(phase=phase, calls=0, round=1, note="", source="round-1/source.patch") | extra)


def plays(monkeypatch, *acts):
    """Each tick runs the next act on the open notebook. The last one repeats."""
    calls = []

    def run(book, wait):
        calls.append(book)
        return acts[min(len(calls), len(acts)) - 1](book)

    monkeypatch.setattr(runner.cycle, "run", run)
    return calls


def request(home: Path, name: str, remit: str = "Study a bound.", **files) -> None:
    folder = home / "inbox" / name
    folder.mkdir()
    (folder / "remit.txt").write_text(remit)
    for file, text in files.items():
        (folder / file.replace("_", ".")).write_text(text)


def only(home: Path) -> dict:
    (record,) = desk.records(home).values()
    return record


def test_a_request_comes_before_a_standing_question(home, monkeypatch):
    plays(monkeypatch, lambda b: write(b / "declined.json", dict(assessment="Already in the library.")) or 3)
    request(home, "kelly-costs")
    runner.tick(home)
    assert only(home)["outcome"] == "declined" and only(home)["area"] is None
    assert "Already in the library." in (home / "outbox/kelly-costs/REPORT.md").read_text()
    runner.tick(home)
    later = [n for n in desk.records(home) if n.startswith("risk-")]
    assert len(later) == 1 and desk.records(home)[later[0]]["area"] == "Risk"


def test_a_bad_request_is_set_aside_and_the_next_one_runs(home, monkeypatch):
    plays(monkeypatch, lambda b: turn(b, "propose-1") or 2)
    request(home, "Bad Name")
    request(home, "a-empty", "  ")
    request(home, "a-list", exclude_json='{"no": 1}')
    request(home, "b-good")
    runner.tick(home)
    assert list(desk.records(home)) == ["b-good"]
    assert {p.parent.name for p in home.glob("inbox/*/problem.txt")} == {"Bad Name", "a-empty", "a-list"}


def test_a_request_the_planner_cannot_accept_is_set_aside(home, monkeypatch):
    def plan(book, *a, **k):
        raise ValueError("Too few distinct eligible modules")

    monkeypatch.setattr(runner.session, "plan", plan)
    request(home, "narrow")
    runner.tick(home)
    assert not desk.records(home) and "Too few" in (home / "inbox/narrow/problem.txt").read_text()


def test_a_refused_call_waits_longer_each_time_and_is_never_a_fault(home, monkeypatch):
    def refuse(book):
        write(book / f"refused-{1 + len(list(book.glob('refused-*')))}-select/refusal.json", dict(cost_usd=0, commands=0))
        raise engine.Refused("usage limit")

    calls, waits = plays(monkeypatch, refuse), []
    for _ in range(8):
        runner.tick(home)
        name, record = next(iter(desk.records(home).items()))
        waits.append(round(record["not_before"] - time.time()))
        runner.tick(home)                                   # Too early. Nothing is asked.
        desk.save(home, name, record, not_before=0)
    assert len(calls) == 8 and record["stage"] == "research" and record["stalls"] == 0
    assert waits[:3] == pytest.approx([900, 1800, 3600], abs=5) and max(waits) <= runner.LONGEST


def test_three_steps_without_progress_end_the_investigation(home, monkeypatch):
    def fail(book):
        # The queue stamps a time on its checkpoint even when nothing was done.
        job(book, "check", time=time.time_ns(), note="Verifier unavailable")
        return 2

    plays(monkeypatch, fail)
    for _ in range(4):
        runner.tick(home)
    record = only(home)
    assert record["outcome"] == "stuck" and record["reason"] == "Verifier unavailable"


def test_progress_and_a_busy_compiler_do_not_count_as_stalls(home, monkeypatch):
    def busy(book):
        raise interactive.SlotBusy("Local Lean slot locked")

    def work(book):
        turn(book, f"draft-{1 + len(list(book.glob('turn-*')))}")
        raise RuntimeError("provider hiccup")

    plays(monkeypatch, busy, busy, busy, busy, work, work, work, work)
    for _ in range(8):
        runner.tick(home)
    assert only(home)["stage"] == "research" and only(home)["stalls"] == 0


@pytest.mark.parametrize("lose", [
    lambda b: write(b / "turn-select/reservation.json", {}),
    lambda b: turn(b, "select", "execution_error"),
    lambda b: job(b, "calling"),
    lambda b: job(b, "interrupted")])
def test_a_lost_paid_call_ends_the_investigation_and_is_not_repeated(home, monkeypatch, lose):
    calls = plays(monkeypatch, lambda b: lose(b) or 2)
    runner.tick(home)
    assert only(home)["outcome"] == "interrupted" and len(calls) == 1


def test_three_machine_faults_in_a_row_stop_the_runner_until_acknowledged(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: job(b, "interrupted") or 2)
    for _ in range(3):
        runner.tick(home)
    with pytest.raises(RuntimeError, match="Three machine faults"):
        runner.tick(home)
    assert len(calls) == 3 and len(runner.status(home)["faults"]) == 3
    runner.acknowledge(home)
    runner.tick(home)
    assert len(calls) == 4


def test_mathematical_failures_never_stop_the_runner(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: job(b, "exhausted") or 3)
    for _ in range(5):
        runner.tick(home)
    assert len(calls) == 5 and not desk.fault_run(home)


def test_limits_hold_a_new_question_but_never_an_open_one(home, monkeypatch):
    (home / "config.json").write_text(json.dumps(dict(contributor="A", free_gb=0, calls=13, weekly_calls=20)))

    def work(book):
        for i in range(10):
            turn(book, f"draft-{i}", cost_usd=1.5)
        return 2

    calls = plays(monkeypatch, work, lambda b: job(b, "blocked") or 3)
    runner.tick(home)
    assert desk.spending(home, time.time()) == dict(calls=10, usd=15.0)
    runner.tick(home)
    assert only(home)["outcome"] == "blocked" and len(calls) == 2
    runner.tick(home)
    assert len(calls) == 2 and "10 of 20 weekly calls" in runner.status(home)["obstacle"]
    old = time.time() - desk.WEEK - 60
    for path in home.rglob("receipt.json"):
        os.utime(path, (old, old))
    runner.tick(home)
    assert len(calls) == 3


def test_nothing_starts_on_a_base_whose_records_disagree(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: 2)
    monkeypatch.setattr(desk, "consistent", lambda base, tracker: False)
    runner.tick(home)
    assert not calls and not desk.records(home)


def test_stop_reaches_the_open_notebook_and_go_resumes_it(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: turn(b, "propose-1") or 2)
    runner.tick(home)
    runner.pause(home, True)
    (home / "STOP").unlink()
    runner.tick(home)
    assert len(calls) == 1 and only(home)["stalls"] == 0
    runner.pause(home, False)
    runner.tick(home)
    assert len(calls) == 2


def test_drain_finishes_the_open_investigation_and_starts_no_other(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: turn(b, "propose-1") or 2, lambda b: job(b, "exhausted") or 3)
    runner.tick(home)
    (home / "DRAIN").touch()
    for _ in range(3):
        runner.tick(home)
    assert len(calls) == 2 and only(home)["outcome"] == "exhausted"
    runner.pause(home, False)
    runner.tick(home)
    assert len(calls) == 3


@pytest.fixture
def advanced(home, monkeypatch):
    """An investigation whose readers advanced it."""
    def win(book):
        write(book / "selected.json", dict(proposal=PROPOSAL))
        write(book / "jobs/handoff.json", dict(selected="design-1"))
        write(book / "design-1/draft.json", dict(target="MathFinLib.new", interface="∀ x : ℝ, 0 ≤ x ^ 2"))
        write(book / "jobs/investigation/job.json", dict(base=BASE, files=[]))
        folder = book / "jobs/investigation/round-1"
        folder.mkdir(parents=True)
        (folder / "source.patch").write_bytes(b"source")
        (folder / "verified.patch").write_bytes(b"verified")
        for name in ("task.txt", "Consumer.lean", "interface.txt"):
            (folder.parent / name).write_text("x")
        for lens in ("economics", "reuse", "register"):
            write(folder / f"{lens}.json", dict(decision="advance", claim="C", evidence="E", fixes=[], upgrade="U"))
        job(book, "maintainer_review")
        return 0

    plays(monkeypatch, win)
    monkeypatch.setattr(runner.queue, "read_job", lambda root: {})
    monkeypatch.setattr(runner.queue, "check_state", lambda *a: None)
    monkeypatch.setattr(runner.prepare, "prepare", lambda parent, given, pin: (
        parent / "jobs" / given.name).mkdir(parents=True))
    return home


def test_a_result_on_current_main_is_delivered_with_its_evidence(advanced):
    runner.tick(advanced)
    record, name = only(advanced), next(iter(desk.records(advanced)))
    text = (advanced / "outbox" / name / "REPORT.md").read_text()
    assert record["outcome"] == "ready" and record["module"] == PROPOSAL["module"]
    assert Path(record["patch"]).read_bytes() == b"verified"
    assert all(s in text for s in ("MathFinLib.new", "0 ≤ x ^ 2", "Reader: economics (advance)", "git apply"))
    assert runner.status(advanced)["to_review"] == [name]
    (advanced / "outbox" / name / "reviewed").touch()
    assert not runner.status(advanced)["to_review"]


@pytest.mark.parametrize("error, outcome, patch", [
    (None, "ready", b"rechecked"),
    (integrate.ScopeError("Main changed the same lines of docs/coverage.md"), "merge by hand", b"verified"),
    (integrate.Rejected("Failed: ratchet"), "fails on main", b"verified")])
def test_main_moved_while_the_proof_was_written(advanced, monkeypatch, error, outcome, patch):
    monkeypatch.setattr(desk, "fetch", lambda: BASE if not desk.records(advanced) else HEAD)

    def check(root, source, out):
        assert source.read_bytes() == b"source"
        if error:
            raise error
        out.mkdir(parents=True)
        (out / "rechecked.patch").write_bytes(b"rechecked")

    monkeypatch.setattr(runner.recheck, "recheck", check)
    runner.tick(advanced)
    record = only(advanced)
    assert record["outcome"] == outcome and record["head"] == HEAD
    assert Path(record["patch"]).read_bytes() == patch


@pytest.mark.parametrize("step", ["fetch", "references", "consistent"])
def test_a_base_that_cannot_be_prepared_is_a_wait_and_not_a_crash(home, monkeypatch, step):
    good = getattr(desk, step)

    def fail(*args):
        raise subprocess.CalledProcessError(1, "docker pull")

    monkeypatch.setattr(desk, step, fail)
    runner.tick(home)
    first = runner.status(home)["idle"]
    assert "Cannot prepare main yet" in first["why"] and not desk.records(home)
    monkeypatch.setattr(runner.time, "time", lambda clock=time.time: clock() + 3600)
    runner.tick(home)
    assert runner.status(home)["idle"] == first
    monkeypatch.setattr(desk, step, good)
    runner.tick(home)
    assert runner.status(home)["idle"] is None and desk.records(home)


def test_a_long_wait_keeps_its_start_while_the_figures_move(home):
    queue.write(home / "idle.json", json.dumps(dict(since="Monday", why="34 GB of disk is free")).encode())
    assert runner.since(runner.idle(home), "33 GB of disk is free", 0) == "Monday"
    assert runner.since(runner.idle(home), "The inbox is empty", 0) != "Monday"


def test_a_recheck_waits_for_main_to_build_and_for_the_compiler(advanced, monkeypatch):
    monkeypatch.setattr(desk, "fetch", lambda: BASE if not desk.records(advanced) else HEAD)
    monkeypatch.setattr(runner.recheck, "recheck", lambda *a: (_ for _ in ()).throw(integrate.Busy("locked")))
    good = desk.references

    def unbuilt(home, base):
        raise RuntimeError("Main has no successful build at this commit yet")

    runner.tick(advanced)
    monkeypatch.setattr(desk, "references", unbuilt)
    for _ in range(5):
        runner.tick(advanced)
    assert only(advanced)["stage"] == "recheck" and only(advanced)["stalls"] == 0
    # A check that runs and breaks gets three tries.
    monkeypatch.setattr(desk, "references", good)
    monkeypatch.setattr(runner.recheck, "recheck", lambda *a: (_ for _ in ()).throw(RuntimeError("no space")))
    for _ in range(3):
        runner.tick(advanced)
    assert only(advanced)["outcome"] == "not rechecked" and only(advanced)["reason"] == "no space"


def test_housekeeping_removes_only_what_the_runner_brought(home, monkeypatch):
    removed = []

    def docker(cmd, **kw):
        removed.append(cmd[-1]) if cmd[2] == "rm" else None
        return subprocess.CompletedProcess(cmd, 0)

    monkeypatch.setattr(desk.subprocess, "run", docker)
    image = "ghcr.io/formal-applied-math/mathfinlib-verify:"
    write(home / "images.json", [image + BASE, image + HEAD])
    for sha in (BASE, HEAD, "c" * 40):
        write(home / "work" / sha / "decl-index.json", {})
    desk.save(home, "open-one", dict(stage="research", base=BASE))
    desk.save(home, "old-one", dict(stage="closed", base=HEAD))
    (home / "work/old-one").mkdir()
    desk.tidy(home)
    assert removed == [image + HEAD] and json.loads((home / "images.json").read_text()) == [image + BASE]
    assert {p.name for p in (home / "work").iterdir()} == {BASE, "old-one"}
    assert {p.stem for p in (home / "indexes").iterdir()} == {HEAD, "c" * 40}


def test_a_recheck_never_needs_two_images(home, monkeypatch):
    held, image = [], "ghcr.io/formal-applied-math/mathfinlib-verify:"
    monkeypatch.setattr(desk.subprocess, "run", lambda cmd, **kw: (
        held.append(cmd[-1]) if cmd[2] == "rm" else None, subprocess.CompletedProcess(cmd, 0))[1])
    write(home / "images.json", [image + BASE, image + HEAD])
    for sha in (BASE, HEAD):
        write(home / "work" / sha / "decl-index.json", {})
    desk.save(home, "open-one", dict(stage="recheck", base=BASE, head=HEAD))
    desk.tidy(home)
    assert held == [image + BASE] and {p.name for p in (home / "work").iterdir()} == {BASE, HEAD}


@pytest.mark.parametrize("free,present,starts", [(39, False, False), (40, False, True), (11, True, True)])
def test_an_image_is_pulled_only_with_room_for_it(tmp_path, monkeypatch, free, present, starts):
    pulls = []
    write(tmp_path / "config.json", dict(contributor="A Person"))
    monkeypatch.setattr(desk.shutil, "disk_usage", lambda p: SimpleNamespace(free=free * 10 ** 9 + 5))
    monkeypatch.setattr(desk, "has_image", lambda image: present or bool(pulls))
    monkeypatch.setattr(desk.prepare, "references", lambda work, base: pulls.append(base) or work / base)
    if starts:
        assert desk.references(tmp_path, BASE) == tmp_path / "work" / BASE
    else:
        with pytest.raises(RuntimeError, match="needs 30 GB, and 39 GB of disk is free with 10 GB to keep"):
            desk.references(tmp_path, BASE)
    assert bool(pulls) == starts


def tick(home: Path, monkeypatch) -> int:
    monkeypatch.setattr("sys.argv", ["autopilot", "tick", str(home)])
    return runner.main()


def test_a_receipt_cut_by_a_power_failure_still_counts_and_blocks_nothing(home, monkeypatch):
    def lose(book):
        turn(book, "propose-1", cost_usd=0.5)
        job(book, "interrupted", calls=1)
        (book / "jobs/investigation/round-1").mkdir()
        (book / "jobs/investigation/round-1/receipt.json").write_text("")
        return 2

    plays(monkeypatch, lose)
    assert tick(home, monkeypatch) == 0 and only(home)["outcome"] == "interrupted"
    assert runner.status(home)["week"] == dict(calls=2, usd=0.5 + desk.UNKNOWN_USD)


def test_every_paid_call_is_charged_whatever_became_of_it(tmp_path):
    book = tmp_path / "one"
    turn(book, "propose-1", cost_usd=0.25)
    turn(book, "select", "timeout", cost_usd=None)                   # Cut off, so no bill arrived.
    write(book / "turn-draft-1/reservation.json", {})                # Lost with the machine.
    job(book, "calling", calls=3)                                    # One of the three left nothing.
    write(book / "jobs/investigation/round-1/receipt.json", dict(cost_usd=1))
    write(book / "jobs/investigation/round-1/reuse.receipt.json", {"state": "turn_completed"})   # Codex
    write(book / "jobs/investigation/refused-1-round-1/refusal.json", dict(cost_usd=7.5, commands=40))
    write(book / "jobs/investigation/round-1/refused-1-economics.json", dict(cost_usd=0, commands=0))
    # What an author writes in its own workspace is no receipt.
    write(book / "jobs/investigation/round-1/src/x.receipt.json", dict(cost_usd=99))
    unknown = desk.UNKNOWN_USD
    assert sorted(usd for _, usd in desk.paid(book)) == sorted([0.25, unknown, unknown, unknown, 1, 0, 7.5])


def test_a_provider_that_cuts_off_paid_work_is_not_asked_for_ever(home, monkeypatch):
    def cut(book):
        n = 1 + len(list(book.glob("jobs/investigation/refused-*")))
        job(book, "author")
        write(book / f"jobs/investigation/refused-{n}-round-1/refusal.json", dict(cost_usd=2, commands=9))
        raise engine.Refused("usage limit")

    calls = plays(monkeypatch, cut)
    monkeypatch.setattr(runner.queue, "batch_budget", lambda jobs: ({}, 9))
    for _ in range(3):
        runner.tick(home)
        name, record = next(iter(desk.records(home).items()))
        if record["stage"] != "closed":
            assert "usage limit" in runner.status(home)["open"][name]["waiting"]["why"]
            desk.save(home, name, record, not_before=0)
    assert len(calls) == 3 and only(home)["outcome"] == "stuck" and desk.spending(home, time.time())["usd"] == 6


def test_a_stop_given_while_main_is_prepared_is_obeyed(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: turn(b, "propose-1") or 2)

    def slow(folder, base):
        runner.pause(folder, True)
        return folder / "work" / base

    monkeypatch.setattr(desk, "references", slow)
    runner.tick(home)
    assert not calls and runner.status(home)["stopped"]
    runner.pause(home, False)
    runner.tick(home)
    assert len(calls) == 1


@pytest.mark.parametrize("spend", ["queue", "design"])
def test_a_spent_budget_is_an_ordinary_ending(home, monkeypatch, spend):
    def run(book):
        if spend == "design":
            raise session.Spent("The design budget is used up")
        job(book, "author", note="Rework the last source")
        return 3

    plays(monkeypatch, run)
    monkeypatch.setattr(runner.queue, "batch_budget", lambda jobs: ({}, 0))
    for _ in range(4):
        runner.tick(home)
    assert {r["outcome"] for r in desk.records(home).values()} == {"exhausted"} and not desk.fault_run(home)


def test_evidence_that_changed_ends_the_recheck_without_a_patch(advanced, monkeypatch):
    def changed(*args):
        raise ValueError("Assignment, controller, index or base changed")

    monkeypatch.setattr(runner.queue, "check_state", changed)
    assert tick(advanced, monkeypatch) == 0
    assert only(advanced)["outcome"] == "stale" and "patch" not in only(advanced)


def test_an_unreachable_main_holds_a_finished_proof(advanced, monkeypatch):
    def fail():
        raise subprocess.TimeoutExpired("git fetch", 300)

    monkeypatch.setattr(desk, "fetch", lambda: BASE if not desk.records(advanced) else fail())
    assert tick(advanced, monkeypatch) == 0
    (shown,) = runner.status(advanced)["open"].values()
    assert shown["stage"] == "recheck" and "Cannot reach main" in shown["waiting"]["why"]


def test_docker_that_does_not_answer_forgets_no_image(home, monkeypatch):
    monkeypatch.setattr(desk.subprocess, "run", lambda cmd, **kw: subprocess.CompletedProcess(
        cmd, 1, "", "Cannot connect to the Docker daemon"))
    images = ["ghcr.io/formal-applied-math/mathfinlib-verify:" + HEAD]
    write(home / "images.json", images)
    assert tick(home, monkeypatch) == 0
    assert json.loads((home / "images.json").read_text()) == images
    assert "Docker does not answer" in runner.status(home)["idle"]["why"]


def test_housekeeping_resumes_after_a_cut_and_slims_what_is_closed(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: write(b / "jobs/investigation/round-1/src/A.lean", 1)
                  or write(b / "jobs/investigation/round-1/compiler/original/A.lean", 1)
                  or write(b / "jobs/investigation/round-1/source.patch", 1) or job(b, "blocked") or 3)
    (home / "work" / HEAD / "mathlib").mkdir(parents=True)            # Its index had already moved.
    (home / "work/tmpabc").mkdir()
    runner.tick(home)
    assert len(calls) == 1 and not (home / "work" / HEAD).exists() and not (home / "work/tmpabc").exists()
    left = {p.name for p in home.glob("work/*/jobs/investigation/round-1/*")}
    assert left == {"compiler", "source.patch"}


def test_a_new_request_under_a_used_name_is_answered(home, monkeypatch):
    plays(monkeypatch, lambda b: write(b / "declined.json", dict(assessment="Known.")) or 3)
    request(home, "kelly")
    runner.tick(home)
    assert not (home / "inbox/kelly/problem.txt").exists()
    (home / "inbox/kelly/remit.txt").write_text("Another question.")
    runner.tick(home)
    assert "Rename the folder" in (home / "inbox/kelly/problem.txt").read_text()


def test_a_compiler_busy_for_days_never_ends_a_proof(home, monkeypatch):
    """The queue waits out its budget by itself and reports a code, not an exception."""
    def busy(book):
        job(book, "check", calls=4, time=time.time_ns())
        return queue.WAITING

    calls = plays(monkeypatch, busy)
    for _ in range(6):
        runner.tick(home)
    (shown,) = runner.status(home)["open"].values()
    assert len(calls) == 6 and only(home)["stalls"] == 0 and "Waiting for Lean" in shown["waiting"]["why"]


@pytest.mark.parametrize("trouble", ["Docker does not answer", "Only 2 GB of disk is free"])
def test_an_open_proof_waits_while_the_machine_cannot_work(home, monkeypatch, trouble):
    calls = plays(monkeypatch, lambda b: turn(b, f"draft-{time.time_ns()}") or 2)
    runner.tick(home)
    good = desk.references

    def down(home, base):
        raise RuntimeError(trouble)

    monkeypatch.setattr(desk, "references", down)
    for _ in range(5):
        assert tick(home, monkeypatch) == 0
    (shown,) = runner.status(home)["open"].values()
    assert len(calls) == 1 and only(home)["stalls"] == 0 and trouble in shown["waiting"]["why"]
    monkeypatch.setattr(desk, "references", good)
    runner.tick(home)
    assert len(calls) == 2 and "waiting" not in only(home)


def test_a_full_disk_starts_no_step(tmp_path, monkeypatch):
    write(tmp_path / "config.json", dict(contributor="A Person", free_gb=0))
    monkeypatch.setattr(desk.shutil, "disk_usage", lambda p: SimpleNamespace(free=2 * 10 ** 9))
    monkeypatch.setattr(desk, "has_image", lambda image: True)
    with pytest.raises(RuntimeError, match="Only 2 GB"):
        desk.references(tmp_path, BASE)


@pytest.mark.parametrize("error, outcome", [
    (session.Changed("Changed notebook, controller, references or main"), "stale"),
    (session.Unusable("No valid set of proposals in two tries"), "design rejected")])
def test_an_upgrade_or_a_poor_answer_is_no_machine_fault(home, monkeypatch, error, outcome):
    def fail(book):
        raise error

    plays(monkeypatch, fail)
    runner.tick(home)
    assert only(home)["outcome"] == outcome and str(error) in only(home)["reason"] and not desk.fault_run(home)


def test_a_place_that_makes_everything_stale_stops_the_runner(home, monkeypatch):
    def fail(book):
        raise session.Changed("Changed notebook, controller, references or main")

    calls = plays(monkeypatch, fail)
    codes = [tick(home, monkeypatch) for _ in range(5)]
    assert codes == [0, 0, 0, 1, 1] and len(calls) == 3
    assert "Three machine faults" in runner.status(home)["idle"]["why"]


def test_a_wait_never_downloads_main_twice(home, monkeypatch):
    removed = []
    monkeypatch.setattr(desk.subprocess, "run", lambda cmd, **kw: (
        removed.append(cmd[-1]) if cmd[2] == "rm" else None, subprocess.CompletedProcess(cmd, 0))[1])
    monkeypatch.setattr(desk, "consistent", lambda base, tracker: False)
    image = "ghcr.io/formal-applied-math/mathfinlib-verify:"
    write(home / "images.json", [image + BASE, image + HEAD])
    for sha in (BASE, HEAD):
        write(home / "work" / sha / "decl-index.json", {})
    for _ in range(3):
        runner.tick(home)
    assert removed == [image + HEAD] and (home / "work" / BASE).is_dir() and not (home / "work" / HEAD).exists()
    # Short of disk, the newest main goes too.
    write(home / "config.json", dict(contributor="A Person", free_gb=10 ** 6))
    runner.tick(home)
    assert removed == [image + HEAD, image + BASE] and "disk" in runner.status(home)["idle"]["why"]


def test_an_investigation_named_like_a_leftover_keeps_its_evidence(home, monkeypatch):
    calls = plays(monkeypatch, lambda b: turn(b, "propose-1", cost_usd=3) or job(b, "blocked") or 3)
    request(home, "tmp-hedging")
    runner.tick(home)
    runner.tick(home)
    assert len(calls) == 2 and (home / "work/tmp-hedging/turn-propose-1").is_dir()
    assert desk.spending(home, time.time())["usd"] == 6


def test_a_reused_name_is_reported_when_only_requests_run(home, monkeypatch):
    (home / "config.json").write_text(json.dumps(dict(contributor="A Person", free_gb=0, standing=False)))
    plays(monkeypatch, lambda b: write(b / "declined.json", dict(assessment="Known.")) or 3)
    request(home, "kelly")
    runner.tick(home)
    (home / "inbox/kelly/remit.txt").write_text("Another question.")
    runner.tick(home)
    assert "Rename the folder" in (home / "inbox/kelly/problem.txt").read_text()


@pytest.mark.parametrize("where", ["plan", "work"])
def test_status_shows_what_broke_a_tick(home, monkeypatch, where):
    def broken(*args, **kw):
        raise ValueError("a half-written folder")

    plays(monkeypatch, lambda b: job(b, "blocked") or 3)
    monkeypatch.setattr(*((runner.session, "plan", broken) if where == "plan" else (report, "deliver", broken)))
    assert tick(home, monkeypatch) == 1
    shown = runner.status(home)
    why = shown["idle"]["why"] if where == "plan" else next(iter(shown["open"].values()))["waiting"]["why"]
    assert "a half-written folder" in why


def test_a_turn_without_a_patch_keeps_its_folder(home):
    work = home / "work/one/jobs/investigation"
    write(work / "round-1/src/A.lean", 1)
    write(work / "round-1/candidate.patch", 1)
    write(work / "refused-1-round-2/src/A.lean", 1)
    desk.slim(home / "work/one")
    assert not (work / "round-1/src").exists() and (work / "refused-1-round-2/src/A.lean").exists()


def test_two_runners_cannot_share_a_folder(home, capsys, monkeypatch):
    with desk.locked(home):
        monkeypatch.setattr("sys.argv", ["autopilot", "tick", str(home)])
        assert runner.main() == 0
        monkeypatch.setattr("sys.argv", ["autopilot", "acknowledge", str(home)])
        assert runner.main() == 1  # It was not done, and says so.
    assert "another runner" in capsys.readouterr().out


@pytest.mark.parametrize("change", [dict(calls=40), dict(weekly_usd=0), dict(author="gpt"), dict(contributor=" "),
                                    dict(surprise=1), dict(wait_lean=10 ** 6)])
def test_settings_are_checked_before_anything_runs(home, change):
    (home / "config.json").write_text(json.dumps(dict(contributor="A Person") | change))
    with pytest.raises(ValueError):
        desk.settings(home)


def test_a_report_never_prints_raw_records(home):
    book = home / "work/one"
    job(book, "exhausted")
    text = report.render("one", dict(outcome="exhausted", reason='{"economics": {"decision": "revise"}}', base=BASE), book)
    assert '{"economics"' not in text and "open findings" in text


def test_every_ending_has_a_headline():
    assert desk.FAULTS < set(report.HEADLINES)
