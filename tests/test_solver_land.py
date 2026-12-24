"""A finished result reaches today's main with both sides intact, and nothing leaves the machine by itself."""
import json
import os
import subprocess
from types import SimpleNamespace

import pytest

from tools.replay import author, integrate, prepare
from tools.solver import land, solve

NODE = '[[node]]\nlabel = "thm:a"\ntitle = "A"\n'
LIST = "import A\nimport B\n"


def git(tree, *cmd):
    return subprocess.run(["git", *cmd], cwd=tree, check=True, capture_output=True, text=True).stdout.strip()


@pytest.fixture
def world(tmp_path, monkeypatch):
    """A real repository with two commits of main, and an issue accepted on the first one."""
    for who in ("AUTHOR", "COMMITTER"):
        monkeypatch.setenv(f"GIT_{who}_NAME", "The Operator")
        monkeypatch.setenv(f"GIT_{who}_EMAIL", "operator@example.org")
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", os.devnull)
    repo, home = tmp_path / "repo", tmp_path / "home"
    root = home / "7"

    def main(**files):
        for path, text in files.items():
            solve.write(repo / path, text)
        git(repo, "add", "-A")
        git(repo, "commit", "-qm", "main")
        return git(repo, "rev-parse", "HEAD")
    repo.mkdir()
    git(repo, "init", "-q")
    old = main(**{"All.lean": LIST, "New.md": "1\n2\n3\n", solve.FRONTIER: NODE})
    monkeypatch.setattr(author, "REPO", repo)
    monkeypatch.setattr(prepare, "references", lambda parent, base: parent / base)
    monkeypatch.setattr(prepare, "tracker", lambda: b"[]")
    monkeypatch.setattr(solve, "assignment", lambda number, tree: ("the issue", ["thm:a"]))
    monkeypatch.setattr(land, "make_room", lambda home, base: None)

    def accepted(text):
        """The agent's change of the list, as the verifier left it."""
        solve.checkout(root, old)
        (root / "src/All.lean").write_text(text)
        (root / "src/Mine.lean").write_text("mine\n")
        (root / "checks/1").mkdir(parents=True)
        _, patch = solve.collect(root, dict(base=old, labels=["thm:a"]), root / "checks/1")
        (root / "contribution.patch").write_bytes(patch)
        solve.write(root / "checks/1/job.json", json.dumps(dict(labels=["thm:a"], advances=["thm:a", "thm:b"])))
        solve.write(root / "REPORT.md", "ready\n")
        solve.write(root / "PULL.md", "# the title\n\nwhat is proved.\n")
        solve.write(root / "state.json", json.dumps(dict(
            issue=7, labels=["thm:a"], base=old, phase="ready", checks=1, readings=1, usd=19.0, limit_usd=20.0, note="n")))
        return json.loads((root / "state.json").read_text())
    return SimpleNamespace(root=root, old=old, main=main, accepted=accepted, repo=repo)


def test_a_clean_merge_goes_straight_to_the_check(world):
    state = world.accepted("import A\nimport B\nimport Mine\n")
    new = world.main(**{"New.md": "1\n2\n3\n4\n"})
    land.move(world.root, state, new)
    src = world.root / "src"
    assert (src / "New.md").read_text().endswith("4\n") and (src / "All.lean").read_text().endswith("import Mine\n")
    assert (src / "Mine.lean").read_text() == "mine\n" and (src / "PULL.md").is_file()
    assert (state["phase"], state["base"], state["moves"], state["before"]) == ("check", new, 1, dict(checks=1, readings=1))
    files, _ = solve.collect(world.root, state, world.root / "checks/1")
    assert files == ["All.lean", "Mine.lean"]  # the change alone, compared with the new main


def test_a_conflict_returns_to_the_agent_with_both_sides_in_the_file(world):
    state = world.accepted("import A\nimport B\nimport Mine\n")
    new = world.main(**{"All.lean": "import A\nimport B\nimport Theirs\n"})
    land.move(world.root, state, new)
    text = (world.root / "src/All.lean").read_text()
    assert "<<<<<<<" in text and "import Mine" in text and "import Theirs" in text
    assert state["phase"] == "work" and "All.lean" in state["pending"] and new[:12] in state["news"]
    assert state["limit_usd"] == 19.0 + land.ROOM and (world.root / "src/Mine.lean").is_file()


def test_a_change_git_cannot_place_is_handed_over_as_a_patch(world):
    state = world.accepted("import A\nimport B\nimport Mine\n")
    git(world.repo, "mv", "All.lean", "Library.lean")
    land.move(world.root, state, world.main())
    assert state["phase"] == "work" and "by hand" in state["pending"]
    assert "import Mine" in (world.root / "tools/change.patch").read_text()


def test_a_stop_in_the_middle_of_a_move_loses_nothing(world, monkeypatch):
    state = world.accepted("import A\nimport B\nimport Mine\n")
    new = world.main(**{"New.md": "changed\n"})
    with monkeypatch.context() as m:
        m.setattr(land, "transplant", lambda *a: (_ for _ in ()).throw(KeyboardInterrupt))
        with pytest.raises(KeyboardInterrupt):
            land.move(world.root, dict(state), new)
    state = json.loads((world.root / "state.json").read_text())
    assert state["base"] == world.old
    land.move(world.root, state, new)
    assert state["phase"] == "check" and "import Mine" in (world.root / "src/All.lean").read_text()


def test_a_result_is_moved_until_it_stands_on_todays_main_and_then_committed(world, monkeypatch):
    world.accepted("import A\nimport B\nimport Mine\n")
    new = world.main(**{"New.md": "4\n"})
    monkeypatch.setattr(land, "newest", lambda: new)
    seen = []

    def again(root):
        """The solver, with a verifier and a reader that agree."""
        state = json.loads((root / "state.json").read_text())
        seen.append((state["phase"], state["base"]))
        solve.write(root / "state.json", json.dumps(state | dict(phase="ready")))
        return "ready"
    monkeypatch.setattr(solve, "carry", again)
    assert land.carry(world.root) == "ready" and seen == [("ready", world.old), ("check", new)]
    tree = world.root / "pull"
    assert git(tree, "rev-parse", "HEAD~1") == new and git(tree, "branch", "--show-current") == "solver/7"
    assert git(tree, "log", "-1", "--format=%an|%s") == "The Operator|the title"
    assert git(tree, "log", "-1", "--format=%b") == "what is proved.\n\nBlueprint: thm:a\n\ncloses #7"
    assert (tree / "New.md").read_text() == "4\n" and (tree / "Mine.lean").is_file() and not git(tree, "remote")
    assert land.carry(world.root) == "ready" and len(seen) == 3  # a later call does nothing more


def test_an_unreachable_main_waits_and_an_unfinished_issue_is_left_alone(world, monkeypatch):
    world.accepted("x\n")
    monkeypatch.setattr(solve, "carry", lambda root: "ready")

    def offline():
        raise subprocess.CalledProcessError(1, "gh")
    monkeypatch.setattr(land, "newest", offline)
    with pytest.raises(land.Idle, match="cannot be fetched yet"):
        land.carry(world.root)
    monkeypatch.setattr(solve, "carry", lambda root: "disputed")
    assert land.carry(world.root) == "disputed" and not (world.root / "pull").exists()


def test_a_partial_result_names_what_it_delivers_and_does_not_close_the_issue(world):
    state = world.accepted("x\n") | dict(phase="partial")
    assert land.words(world.root, state)[1].endswith("Blueprint: thm:a\n\npart of #7\n")
    solve.write(world.root / "checks/1/job.json", json.dumps(dict(labels=[], advances=["thm:a", "thm:b"])))
    assert "Blueprint: thm:a, thm:b" in land.words(world.root, state)[1]


def test_only_a_person_publishes_and_never_over_somebody_elses_solution(world, monkeypatch, capsys):
    state = world.accepted("import A\nimport B\nimport Mine\n")
    land.commit(world.root, state)
    sent, real = [], subprocess.run
    monkeypatch.setattr(land.subprocess, "run", lambda cmd, **kw: sent.append(cmd) if "push" in cmd else real(cmd, **kw))
    monkeypatch.setattr(land.subprocess, "check_output", lambda cmd, **kw: (sent.append(cmd), b"https://example.org/1\n")[1])
    monkeypatch.setattr("sys.argv", ["land", "7", str(world.root.parent)])
    assert land.main() == 0 and not sent and "closes #7" in capsys.readouterr().out
    monkeypatch.setattr("sys.argv", ["land", "7", str(world.root.parent), "--open"])
    monkeypatch.setattr(solve, "settled", lambda n: "closed by #9")
    with pytest.raises(integrate.Rejected, match="#9"):
        land.main()
    assert not sent
    monkeypatch.setattr(solve, "settled", lambda n: "")
    land.main()
    assert len(sent) == 2 and "--draft" in sent[1]
    with pytest.raises(SystemExit):
        land.main()  # it is open already
