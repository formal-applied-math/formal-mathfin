"""The solver on GitHub's machine: the order of its judges, what goes back to the agent, and what it may not do."""
import json
import os
from pathlib import Path
import re
import subprocess
import time
from types import SimpleNamespace

import pytest

from tools.solver import client, cloud, gates, pick, preview, solve, verifier

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = (ROOT / ".github/workflows/solver.yml").read_text()
FINE, PART = ("all", [], []), ("part", ["the instance is missing"], [])


def drive(root, monkeypatch, words, gate=(), read=(), build=(), clash=(), draft=True, **kw):
    """Run the loop with the model, the gates, the reader and GitHub replaced by their answers."""
    words, gate, read, build, clash = map(iter, (words, gate, read, build, clash))
    sent, log = [], []

    def turn(root, st, limit, seconds):
        st.setdefault("call_limits", []).append(limit)
        sent.append(st["pending"])
        st.update(turns=st["turns"] + 1, usd=st["usd"] + 1)
        if draft:
            solve.write(root / "src" / cloud.DRAFT, "theorem a : True := sorry")
        solve.write(root / "src/PULL.md", "a title\n\nwhat is proved.")
        solve.write(root / "src/REPORT.md", next(words))

    def check(root, st, word):
        log.append("gates")
        ok, said = next(gate)
        for name in ("source.patch", "verified.patch"):
            solve.write(root / f"checks/{st['checks'] + 1}/{name}", kw.get("same", str(len(log))))
        return ok, said

    def verdict(who):
        def read_(root, st):
            log.append(who)
            st["readings"] += 1
            st["reader_usd"] += kw.get("reader_cost", 0)
            return dict(claim="c", **dict(zip(("delivers", "gaps", "overstated"), next(read))))
        return read_

    def follow(root, st):
        log.append("follow")
        st.update(phase="check", pending="moved", moves=st.get("moves", 0) + 1)
    for where, name, new in ((solve, "turn", turn), (solve, "check", check), (solve, "reading", verdict("reader")),
                             (cloud, "statement", verdict("statement")), (cloud, "room", lambda *a: None), (cloud.land, "commit", lambda *a: None),
                             (cloud, "clashes", lambda tree: next(clash, False)), (cloud, "follow", follow),
                             (cloud, "draft", lambda *a: log.append("draft") or "sha"),
                             (cloud, "built", lambda sha: log.append("build") or next(build))):
        monkeypatch.setattr(where, name, new)
    st = dict(issue=1, limit_usd=10.0, usd=0.0, reader_usd=0.0, turns=0, checks=0, readings=0, started=time.time(),
              author="claude-sonnet-5-6", pending="the brief")
    st.update((k, v) for k, v in kw.items() if k in st)
    return cloud.work(root, st, kw.get("minutes", 60)), sent, log, st


def test_the_statement_is_read_before_the_proof_and_the_result_while_github_builds(tmp_path, monkeypatch):
    end, sent, log, _ = drive(tmp_path, monkeypatch, ["", "ready"], [(True, "")], [PART, FINE], [""])
    assert end == "ready" and log == ["statement", "gates", "draft", "reader", "build"]
    assert sent[0].startswith("the brief") and cloud.DRAFT in sent[0] and "the instance is missing" in sent[1]


def test_a_missing_statement_is_asked_for_again(tmp_path, monkeypatch):
    end, sent, log, _ = drive(tmp_path, monkeypatch, [""] * 9, draft=False, limit_usd=4.0)
    assert end == "exhausted" and log == [] and "There is no scratch/Statement.lean" in sent[1]


def test_each_judge_sends_its_finding_to_the_same_session(tmp_path, monkeypatch):
    end, sent, log, st = drive(tmp_path, monkeypatch, ["", "ready", "ready", "ready", "ready"],
                               [(False, "Two things.\n\nlint"), *[(True, "")] * 3], [FINE, PART, FINE, FINE],
                               ["build: failure\n\nline 3", ""], limit_usd=20.0)
    assert end == "ready" and "lint" in sent[2] and "the instance is missing" in sent[3] and "line 3" in sent[4]
    assert st["refused"] == ["Two things."] and log[-1] == "build"


def test_a_change_that_clashes_with_main_is_checked_again_without_a_turn(tmp_path, monkeypatch):
    end, sent, log, _ = drive(tmp_path, monkeypatch, ["", "ready"], [(True, "")] * 2, [FINE, FINE], [""], clash=[True, False])
    assert end == "ready" and log == ["statement", "gates", "follow", "gates", "draft", "reader", "build"] and len(sent) == 2


def test_an_answer_without_a_change_gets_one_more_build_and_then_a_person(tmp_path, monkeypatch):
    end, _, log, _ = drive(tmp_path, monkeypatch, ["", *["ready"] * 9], [(True, "")] * 9, [FINE] * 9, ["build: failure"] * 9,
                           same="x", limit_usd=30.0)
    assert end == "disputed" and log.count("build") == 2


def test_time_and_money_end_in_a_handover(tmp_path, monkeypatch):
    for kw in (dict(minutes=0), dict(limit_usd=1.0)):
        end, sent, _, _ = drive(tmp_path, monkeypatch, [""] * 3, **kw)
        assert end == "exhausted" and len(sent) == 1 and "whoever continues" in sent[0]


def test_resumed_calls_use_only_the_remaining_shared_budget(tmp_path, monkeypatch):
    end, _, _, st = drive(tmp_path, monkeypatch, ["", "", "ready"], [(True, "")], [FINE, FINE], [""],
                          reader_cost=0.75, limit_usd=8)
    assert end == "ready" and st["call_limits"] == [6.5, 4.75, 3.75]
    end, sent, _, st = drive(tmp_path / "small", monkeypatch, [""], limit_usd=0.25)
    assert end == "exhausted" and len(sent) == 1 and st["call_limits"] == [0.25]


def test_a_client_that_never_starts_stops_the_run(tmp_path, monkeypatch):
    for n in range(1, 4):
        solve.write(tmp_path / f"turns/{n}.json", '{"commands": 0}')
    with pytest.raises(RuntimeError, match="did no work"):
        drive(tmp_path, monkeypatch, [""] * 9, draft=False)


def test_only_sonnet_runs():
    assert solve.MODEL == "claude-sonnet-5-6" and "opus" not in WORKFLOW.lower()
    assert "claude -p " not in WORKFLOW  # all paid calls pass through the budgeted client
    done = dict(type="result", result="ok", total_cost_usd=1)
    said = dict(type="assistant", message=dict(content=[dict(type="tool_use", name="Read")]))

    def ran(*models):
        return "\n".join(map(json.dumps, [said, done | dict(modelUsage={m: {} for m in models})]))
    assert client.receipt(ran("claude-sonnet-5-6"), 0)["state"] == "turn_completed"
    with pytest.raises(RuntimeError, match="claude-opus-5-6"):
        client.receipt(ran("claude-sonnet-5-6", "claude-opus-5-6"), 0)


def test_the_solver_is_the_one_scheduled_agent_and_every_agent_is_sonnet():
    scheduled = []
    for path in sorted((ROOT / ".github/workflows").glob("*.yml")):
        text = path.read_text()
        if "claude -p" in text or "CLAUDE_CODE_OAUTH_TOKEN" in text:
            scheduled += [path.name] * len(re.findall(r"(?m)^\s*- cron:", text))
            if path.name == "solver.yml":
                assert "tools.solver.cloud" in text
            else:
                assert set(re.findall(r"claude-([a-z]+)-\d", text)) == {"sonnet"}, path.name
    assert scheduled == ["solver.yml"]
    for path in (ROOT / ".claude/agents").glob("*.md"):
        assert re.search(r"(?m)^model: (.*)$", path.read_text())[1] == "sonnet", path.name


def test_the_schedule_is_one_issue_a_week():
    assert re.findall(r'cron: "(.*)"', WORKFLOW) == ["17 9 * * 1"]
    assert "persist-credentials: false" in WORKFLOW and "contents: read" in WORKFLOW and "contents: write" not in WORKFLOW


def test_the_solver_passes_over_what_it_tried_before(monkeypatch):
    monkeypatch.setattr(pick, "free", lambda: [(SimpleNamespace(number=n), 0) for n in (5, 6)])
    monkeypatch.setattr(cloud.subprocess, "check_output", lambda cmd, **k: json.dumps(
        dict(comments=[dict(body=cloud.CLAIM if cmd[3] == "5" else "nice")])))
    assert cloud.choose(None) == 6
    monkeypatch.setattr(solve, "settled", lambda n: "closed by #9")
    with pytest.raises(SystemExit, match="closed by #9"):
        cloud.choose(5)


def test_the_claim_is_posted_once_and_with_the_operators_token(monkeypatch):
    comments = [dict(author=dict(login="somebody"), body=cloud.CLAIM)]
    monkeypatch.setenv("PUSH_TOKEN", "theirs")
    monkeypatch.setattr(cloud.subprocess, "check_output", lambda *a, **k: json.dumps(dict(comments=comments)))
    monkeypatch.setattr(cloud.subprocess, "run", lambda cmd, env, **k: comments.append(
        dict(author=dict(login=pick.MAINTAINER), body=cmd[-1], token=env["GH_TOKEN"])))
    cloud.claim(608)
    cloud.claim(608)
    assert [(c["body"], c["token"]) for c in comments[1:]] == [(cloud.CLAIM, "theirs")]


def test_the_agents_own_gates_stop_at_the_text_and_name_every_fault_after_the_build(tmp_path, monkeypatch, capsys):
    """``gates`` runs the rules of ``gates.py``. The run on GitHub tests it over the real library."""
    tools, src = tmp_path / "tools", tmp_path / "src"
    for path in (tools / "original" / preview.bi.NODES_JSON, src / preview.bi.NODES_JSON):
        solve.write(path, "[]")
    for path in ("docs/blueprint_frontier.toml", "MathFinLib/Blueprint.lean"):
        solve.write(tools / "original" / path, "")
        solve.write(src / path, "")
    solve.write(tools / "job.json", json.dumps(dict(issue=1, labels=["thm:a"], base="b", context=str(tmp_path))))
    solve.write(tmp_path / "decl-index.json", '{"decls": []}')
    solve.write(tools / "records.py", "raise SystemExit(1)")
    monkeypatch.chdir(src)
    monkeypatch.setattr("sys.argv", ["preview.py", str(tools)])
    ran, seen = [], []
    monkeypatch.setattr(preview, "run", lambda *cmd, **kw: ran.append(cmd) or b"[]")
    assert preview.main() == 1 and not ran and "nothing was built" in capsys.readouterr().out

    def broken(reason):
        seen.append((src / preview.bi.NODES_JSON).read_text())
        raise verifier.Rejected(reason)
    solve.write(tools / "records.py", "")
    monkeypatch.setattr(solve, "job", lambda *a: dict(labels=[], results=["A.x"], entries=[]))
    for name in ("scope", "check_use", "check_labels"):
        monkeypatch.setattr(verifier, name, lambda *a: [])
    monkeypatch.setattr(verifier, "exported", lambda raw, before: "[1]")
    monkeypatch.setattr(gates, "compiled", lambda *a: [lambda: broken("idle"), lambda: broken("counts")])
    assert preview.main() == 1
    text = capsys.readouterr().out
    assert "idle" in text and "counts" in text and seen == ["[1]"] * 2  # the counts read the new map
    assert (src / preview.bi.NODES_JSON).read_text() == "[]"
    monkeypatch.setattr(gates, "compiled", lambda *a: [])
    assert preview.main() == 0 and "accept" in capsys.readouterr().out


def test_a_count_that_rose_comes_back_with_what_to_do():
    def gate(tool, *args, **kw):
        if tool.endswith("ratchet"):
            raise verifier.Rejected("Failed\nratchet: private_mathlib_shaped: 2 > baseline 0\nratchet: improved, long_files: 0 < baseline 1")
        return b"- `helper` (MathFinLib/A.lean:3)\n"
    with pytest.raises(verifier.Rejected) as e:
        gates.counted(gate, Path("index.json"))
    first, second, *_ = str(e.value).splitlines()
    assert first.endswith("have risen: private_mathlib_shaped") and "Cite the lemma of Mathlib" in second and "helper" in str(e.value)
    assert gates.ADVICE.keys() <= json.loads((ROOT / "ratchet.json").read_text())["baseline"].keys()


def test_the_brief_names_each_rule_that_sent_work_back():
    """Lean accepts what these forbid, so the agent can only know them from here."""
    text = " ".join((ROOT / "tools/solver/brief.txt").read_text().split())
    for rule in ("has a user", "private lemma", "same thing", "(uses := …)", "stand apart from the map", "Price, Premium, Quote",
                 "carries the hypotheses", "100 characters", "Run `gates` until it accepts"):
        assert rule in text, rule


def test_a_conflict_with_main_is_seen_before_the_push(tmp_path, monkeypatch):
    def git(*args):
        subprocess.run(["git", "-c", "user.name=x", "-c", "user.email=x", *args], cwd=tmp_path, check=True, capture_output=True)
    git("init", "-q", "-b", "main")
    (tmp_path / "a").write_text("1\n")
    git("add", "a")
    git("commit", "-qm", "1")
    for branch, text in (("other", "2\n"), ("mine", "3\n")):
        git("checkout", "-q", "-b", branch, "main")
        (tmp_path / "a").write_text(text)
        git("commit", "-qam", text)
    real = subprocess.run
    monkeypatch.setattr(cloud.subprocess, "run", lambda cmd, **k: real(
        ["git", "fetch", "-q", ".", target] if cmd[1] == "fetch" else cmd, **k))
    for target, clash in (("other", True), ("main", False)):
        assert cloud.clashes(tmp_path) is clash


def test_draft_only_replaces_a_commit_published_by_this_run(tmp_path, monkeypatch):
    tree, remote = tmp_path / "pull", tmp_path / "remote.git"
    tree.mkdir()

    def git(*args):
        return subprocess.check_output(["git", "-c", "user.name=Tester", "-c", "user.email=test@example.org",
                                        *args], cwd=tree, text=True).strip()

    git("init", "--bare", "-q", str(remote))
    git("init", "-q", "-b", "main")
    monkeypatch.setenv("GIT_CONFIG_COUNT", "1")
    monkeypatch.setenv("GIT_CONFIG_KEY_0", f"url.{remote}.insteadOf")
    monkeypatch.setenv("GIT_CONFIG_VALUE_0", f"https://github.com/{cloud.bi.REPO}.git")
    monkeypatch.setenv("PUSH_TOKEN", "local-test")
    solve.write(tmp_path / "bin/gh", "#!/bin/sh\necho https://example.org/pull/7\n", 0o755)
    monkeypatch.setenv("PATH", str(tmp_path / "bin") + os.pathsep + os.environ["PATH"])
    monkeypatch.setattr(cloud.land, "words", lambda *a: ("title", "body"))
    state = {"branch": "solver/7", "phase": "ready"}
    ref = "refs/heads/solver/7"

    git("commit", "-q", "--allow-empty", "-m", "first draft")
    assert cloud.draft(tmp_path, state) == state["published_head"] == git("--git-dir", str(remote), "rev-parse", ref)
    git("commit", "-q", "--allow-empty", "-m", "new attempt")
    with pytest.raises(subprocess.CalledProcessError):
        cloud.draft(tmp_path, {"branch": "solver/7", "phase": "ready"})
    own = cloud.draft(tmp_path, state)
    git("commit", "-q", "--allow-empty", "-m", "maintainer edit")
    git("push", "-q", str(remote), f"HEAD:{ref}")
    theirs = git("rev-parse", "HEAD")
    git("commit", "-q", "--allow-empty", "-m", "solver retry")
    with pytest.raises(subprocess.CalledProcessError):
        cloud.draft(tmp_path, state)
    assert state["published_head"] == own
    assert git("--git-dir", str(remote), "rev-parse", ref) == theirs


def test_a_failed_build_comes_back_with_its_log(monkeypatch):
    monkeypatch.setattr(cloud.time, "sleep", lambda s: None)
    rows = [[], [dict(databaseId=1, name="build", status="in_progress", conclusion="")],
            [dict(databaseId=1, name="build", status="completed", conclusion="failure")]]
    answers = iter(rows)
    monkeypatch.setattr(cloud.subprocess, "check_output", lambda *a, **k: json.dumps(next(answers)))
    monkeypatch.setattr(cloud.subprocess, "run", lambda *a, **k: SimpleNamespace(
        stdout=b"build\tlint\t2026-12-24T18:00:00Z error: unused argument\n"))
    assert cloud.built("s") == "build: failure\n\nerror: unused argument"
    answers = iter([[dict(databaseId=1, name=n, status="completed", conclusion="success") for n in ("comparator", "build")]])
    assert cloud.built("s") == ""
    answers = iter([[dict(databaseId=1, name="build", status="completed", conclusion="skipped")]])
    assert cloud.built("s").startswith("build: skipped")


def test_the_summary_says_where_the_time_went(tmp_path):
    solve.write(tmp_path / "shell.log", "0.0 60.0\n30.0 120.0\n300.0 360.0\n")
    solve.write(tmp_path / "src/REPORT.md", "ready\n")
    st = dict(issue=608, started=time.time() - 1800, usd=2.0, reader_usd=0.5, author="claude-sonnet-5-6", turns=3, checks=1,
              readings=2, seconds=dict(agent=600, build=480), pull="https://x/1")
    text = cloud.summary(tmp_path, st, "ready")
    assert "| thinking and writing | 7 min |" in text and "| its Lean and shell commands | 3 min |" in text
    assert "30 minutes, 2.50 USD" in text and "Refusals: none" in text and "https://x/1" in text


def test_lakes_warnings_are_read_like_leans():
    log = gates.warnings("warning: MathFinLib/A.lean:3:0: This line exceeds the 100 character limit")
    with pytest.raises(verifier.Rejected, match="Resolve Lean warnings"):
        verifier.check_warnings("+++ b/MathFinLib/A.lean\n@@ -1 +1,5 @@\n", log)


def test_the_agents_container_reaches_neither_the_network_nor_a_credential(monkeypatch):
    ran = []
    monkeypatch.setattr(gates.subprocess, "run", lambda cmd, **k: ran.append(cmd))
    gates.box("x", "/a:/a")
    assert {"--network=none", "--cap-drop=ALL", "--security-opt=no-new-privileges"} <= set(ran[0])
    assert not {"-e", "--env", "--env-file", "--privileged"} & set(ran[0]) and not any("docker.sock" in x for x in ran[0])
