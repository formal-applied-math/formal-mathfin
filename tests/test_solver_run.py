"""The runner a timer calls: it continues, waits, stops on repeated faults and takes only what it was given."""
import json
import time
from types import SimpleNamespace

import pytest

from tools.replay import engine
from tools.solver import land, pick, run, solve
from tools.verify import blueprint_issues as bi


def put(home, number, **kw):
    state = dict(issue=number, phase="work", turns=1, checks=0, readings=0, usd=3.0, reader_usd=0.0, started=time.time()) | kw
    solve.write(home / f"{number}/state.json", json.dumps(state))


def read(home, number):
    return json.loads((home / f"{number}/state.json").read_text())


@pytest.fixture
def world(tmp_path, monkeypatch):
    """No network, no Docker and no model. ``begun`` lists the issues that were started."""
    begun, base = [], "b" * 40
    monkeypatch.setattr(land, "newest", lambda: base)
    monkeypatch.setattr(land.desk, "has_image", lambda image: True)
    monkeypatch.setattr(solve, "settled", lambda n: "closed by #924" if n == 873 else "")
    monkeypatch.setattr(land, "carry", lambda root: "ready")

    def start(root, number, commit, cfg):
        begun.append(number)
        put(tmp_path, number)
    monkeypatch.setattr(solve, "start", start)
    args = SimpleNamespace(auto=False, claim=False, weekly_usd=100.0, usd=20.0, author="a", reader="r")
    return SimpleNamespace(home=tmp_path, begun=begun, args=args, step=lambda: run.step(tmp_path, args))


def test_an_open_issue_continues_before_another_one_starts(world):
    (world.home / "next.txt").write_text("604\n")
    put(world.home, 891, phase="check")
    assert world.step() == "#891 ended: ready" and not world.begun
    put(world.home, 891, phase="ready")
    assert world.step() == "#891 ended: ready" and not world.begun  # finished, and not on today's main yet
    put(world.home, 891, phase="ready", branch="solver/891")
    assert world.step() == "#604 ended: ready" and world.begun == [604]


def test_the_list_is_read_in_order_and_a_taken_issue_blocks_nothing(world):
    (world.home / "next.txt").write_text("# after the pilot\n#873 taken\n604  Garman-Klass\n606\n")
    world.step()
    assert world.begun == [604]


def test_without_a_list_it_starts_nothing_unless_told_to_choose(world, monkeypatch):
    monkeypatch.setattr(pick, "free", lambda home: [(SimpleNamespace(number=611), 0)])
    with pytest.raises(run.Idle, match="names no other free issue"):
        world.step()
    world.args.auto = True
    world.step()
    assert world.begun == [611]


def test_a_restart_while_the_workspace_was_being_made_loses_nothing(world):
    (world.home / "next.txt").write_text("604")
    (world.home / "604/src").mkdir(parents=True)
    world.step()
    assert world.begun == [604] and not (world.home / "604/src").exists()


def test_faults_without_progress_stop_everything_and_progress_clears_them(world, monkeypatch):
    def broken(root):
        raise RuntimeError("Verifier unavailable")
    monkeypatch.setattr(land, "carry", broken)
    put(world.home, 891)
    for _ in range(3):
        world.step()
    (world.home / "next.txt").write_text("604")
    with pytest.raises(run.Idle, match="#891 failed 3 times"):
        world.step()
    assert not world.begun

    def half(root):
        put(world.home, 891, turns=2, faults=2)
        broken(root)
    monkeypatch.setattr(land, "carry", half)
    put(world.home, 891, faults=2)
    world.step()
    assert read(world.home, 891)["faults"] == 1


def test_a_refused_call_waits_longer_each_time(world, monkeypatch):
    def refused(root):
        raise engine.Refused("weekly limit")
    monkeypatch.setattr(land, "carry", refused)
    put(world.home, 891)
    world.step()
    first = read(world.home, 891)["not_before"] - time.time()
    with pytest.raises(run.Idle, match="Waiting after the provider"):
        world.step()
    put(world.home, 891, refused=1, not_before=0)
    world.step()
    second = read(world.home, 891)["not_before"] - time.time()
    assert 800 < first < 901 and 1700 < second < 1801 and read(world.home, 891)["phase"] == "work"


def test_the_claim_is_posted_once_and_only_when_asked(world, monkeypatch):
    comments, up = [], [False]

    def gh(cmd, **kw):
        if not up[0]:
            raise run.subprocess.CalledProcessError(1, "gh")
        return json.dumps(dict(comments=comments))
    monkeypatch.setattr(run.subprocess, "check_output", gh)
    monkeypatch.setattr(run.subprocess, "run", lambda cmd, **kw: comments.append(
        dict(author=dict(login=pick.MAINTAINER), body=cmd[-1])))
    put(world.home, 891)
    assert world.step() == "#891 ended: ready" and not comments
    world.args.claim = True
    with pytest.raises(run.Idle, match="comment can be posted"):
        world.step()
    up[0] = True
    world.step()
    world.step()
    put(world.home, 891)  # a crash after the comment and before the note
    world.step()
    assert [c["body"] for c in comments] == [run.CLAIM] and read(world.home, 891)["claimed"]


def test_the_weekly_limit_and_a_stop_file_hold_new_work(world):
    (world.home / "next.txt").write_text("604")
    put(world.home, 1, phase="ready", usd=60.0, branch="b")
    put(world.home, 2, phase="blocked", usd=45.0)
    put(world.home, 3, phase="ready", usd=500.0, started=0, branch="b")
    with pytest.raises(run.Idle, match="105.00 of 100 USD"):
        world.step()
    (world.home / "STOP").touch()
    with pytest.raises(run.Idle, match="STOP"):
        world.step()
    assert not world.begun


def test_a_build_of_main_that_is_missing_is_waited_for(world, monkeypatch):
    def none():
        raise RuntimeError("Main has no successful build")
    monkeypatch.setattr(land, "newest", none)
    (world.home / "next.txt").write_text("604")
    with pytest.raises(run.Idle, match="Cannot start the next issue yet"):
        world.step()


def test_only_images_the_runner_fetched_are_deleted(world, monkeypatch):
    removed = []
    monkeypatch.setattr(land.subprocess, "run", lambda cmd, **kw: (removed.append(cmd[-1]), SimpleNamespace(returncode=0))[1])
    (world.home / "images.json").write_text(json.dumps(["old", "new"]))
    (world.home / "refs/old").mkdir(parents=True)
    assert land.sweep(world.home, "new") == ["new"]
    assert removed == [solve.image("old")] and not (world.home / "refs/old").exists()


def test_the_picker_never_takes_an_issue_a_stranger_opened(monkeypatch):
    rows = [dict(number=n, assignees=[], author=dict(login=who)) for n, who in ((1, pick.MAINTAINER), (2, "somebody"))]
    monkeypatch.setattr(pick.subprocess, "check_output", lambda *a, **k: json.dumps(rows))
    monkeypatch.setattr(bi, "fetch_issues", lambda: [])
    monkeypatch.setattr(bi, "load_nodes", lambda: {})
    monkeypatch.setattr(pick, "ready", lambda issues, nodes, away: away)
    assert pick.free() == {2}


def test_the_first_issue_of_a_new_folder_finds_a_place_for_its_references(tmp_path, monkeypatch):
    """On 2026-12-23 the runner's first real job stopped here."""
    from tools.replay import prepare
    asked = []
    monkeypatch.setattr(prepare.subprocess, "check_output",
                        lambda *a, **k: json.dumps([dict(databaseId=1, headSha="c" * 40)]))

    def download(cmd, **kw):
        asked.append(cmd[:3])
        raise RuntimeError("no network in this test")
    monkeypatch.setattr(prepare.subprocess, "run", download)
    with pytest.raises(RuntimeError, match="no network"):
        prepare.references(tmp_path / "new/refs", "c" * 40)
    assert asked == [["gh", "run", "download"]]
