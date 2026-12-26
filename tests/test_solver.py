"""The issue solver's own rules: what it collects, what it claims, and how a finding returns to the session."""
import json
import sys
from types import SimpleNamespace

import pytest

from tools.solver import client, cloud, lab, pick, shell, solve, verifier, workspace
from tools.verify import blueprint_issues as bi

FRONTIER = '[[node]]\nlabel = "thm:a"\ntitle = "A"\n\n[[node]]\nlabel = "thm:b"\ntitle = "B"\n'
TAGS = 'attribute [blueprint "thm:old" (title := "Old")]\n  MathFinLib.old\n'
TAG = 'attribute [blueprint "thm:a" (statement := /-- A. -/)]\n  MathFinLib.New.a\n'


@pytest.fixture
def root(tmp_path, monkeypatch):
    def tree(at):
        for path, text in {"docs/blueprint_frontier.toml": FRONTIER, "MathFinLib/Blueprint.lean": TAGS,
                           "benchmarks/x.json": "[]", "verification_ledger.json": "derived\n"}.items():
            solve.write(at / path, text)
    monkeypatch.setattr(workspace, "snapshot", lambda base, dest: tree(dest))
    tree(tmp_path / "src")
    tree(tmp_path / "tools/original")
    (tmp_path / "src/.lake").symlink_to("/app/.lake")
    (tmp_path / "out").mkdir()
    return tmp_path


def state(**kw):
    return dict(dict(issue=1, labels=["thm:a"], base="b", context="c", container="x", author="claude-x", reader="claude-x",
                     limit_usd=10.0, usd=0.0, reader_usd=0.0, turns=0, checks=0, readings=0, opened=False, pending="go", phase="work"), **kw)


@pytest.mark.parametrize("text, word", [("ready\n\nIt is.", "ready"), ("# Partial.\n", "partial"),
                                        ("**blocked**", "blocked"), ("already done", ""), ("", "")])
def test_the_report_opens_with_one_of_three_words(root, text, word):
    (root / "src/REPORT.md").write_text(text)
    assert solve.ending(root) == word


def test_the_change_leaves_out_the_workspace_and_the_generated_files(root):
    for path in ("scratch/t.lean", "REPORT.md", "verification_ledger.json", "MathFinLib/New.lean"):
        solve.write(root / "src" / path, "new\n")
    files, patch = solve.collect(root, state(), root / "out")
    assert files == ["MathFinLib/New.lean"] and b"scratch" not in patch


def test_a_link_in_the_checkout_is_refused_before_anything_is_written_through_it(root):
    outside = root / "outside"
    outside.write_text("mine")
    (root / "src/verification_ledger.json").unlink()
    (root / "src/verification_ledger.json").symlink_to(outside)
    with pytest.raises(ValueError, match="Unsafe"):
        solve.collect(root, state(), root / "out")
    assert outside.read_text() == "mine"


def test_only_the_issues_own_node_leaves_the_frontier(root):
    path = root / "src/docs/blueprint_frontier.toml"
    path.write_text(FRONTIER.partition("\n\n")[2])
    assert solve.collect(root, state(), root / "out")[0] == [solve.FRONTIER]
    path.write_text(FRONTIER.partition("\n\n")[0])
    with pytest.raises(verifier.Rejected, match="thm:b"):
        solve.collect(root, state(), root / "out")


def contribute(root, tag=TAG):
    solve.write(root / "src/MathFinLib/Blueprint.lean", TAGS + tag)
    solve.write(root / "src/MathFinLib/New.lean", "namespace MathFinLib\ntheorem New.a : True := trivial\n")
    solve.write(root / "src/benchmarks/x.json",
                json.dumps([dict(id="e", code=dict(lean="example : True := MathFinLib.New.a"))]))
    return ["MathFinLib/Blueprint.lean", "MathFinLib/New.lean", "benchmarks/x.json"]


def test_a_ready_change_is_held_to_the_tagged_theorem_and_its_entry(root):
    item = solve.job(root, state(), contribute(root), set(), "ready")
    assert (item["results"], item["entries"], item["labels"]) == (["MathFinLib.New.a"], ["e"], ["thm:a"])


def test_the_tag_is_read_past_a_statement_that_looks_like_its_end(root):
    files = contribute(root, 'attribute [blueprint "thm:a"\n  (statement := /-- $E[f(T)] = g(T)$. -/)]\n  MathFinLib.New.a\n')
    assert solve.job(root, state(), files, set(), "ready")["results"] == ["MathFinLib.New.a"]


def test_a_partial_change_leaves_the_node_and_answers_for_what_its_entry_cites(root):
    files = contribute(root)
    with pytest.raises(verifier.Rejected, match="untagged"):
        solve.job(root, state(), files, set(), "partial")
    item = solve.job(root, state(), contribute(root, tag=""), set(), "partial")
    assert (item["results"], item["labels"], item["advances"]) == (["MathFinLib.New.a"], [], ["thm:a"])


def test_a_theorem_that_ties_the_node_to_the_map_is_named_in_the_pull_request_too(root):
    """The build of #1057 failed on 2026-12-24 because its text did not name that second node."""
    more = 'attribute [blueprint "thm:bridge" (title := "B")]\n  MathFinLib.New.b\n'
    item = solve.job(root, state(), contribute(root, TAG + more), set(), "ready")
    assert (item["labels"], item["bridge"], item["results"]) == (["thm:a"], ["thm:bridge"], ["MathFinLib.New.a"])
    assert verifier.links(1, item, True) == "Blueprint: thm:a, thm:bridge\n\ncloses #1\n"


def test_an_issue_with_several_nodes_can_be_delivered_one_at_a_time(root):
    """#1002 asks for three theorems that "can be separate pull requests"."""
    files, both = contribute(root), state(labels=["thm:a", "thm:b"])
    item = solve.job(root, both, files, set(), "partial")
    assert (item["results"], item["labels"], item["advances"]) == (["MathFinLib.New.a"], ["thm:a"], ["thm:a", "thm:b"])
    with pytest.raises(verifier.Rejected, match="not tagged.*thm:b"):
        solve.job(root, both, files, set(), "ready")


def test_ready_without_the_tag_or_without_an_entry_goes_back(root):
    with pytest.raises(verifier.Rejected, match="not tagged"):
        solve.job(root, state(), contribute(root, tag=""), set(), "ready")
    files = contribute(root)
    solve.write(root / "src/benchmarks/x.json", "[]")
    with pytest.raises(verifier.Rejected, match="entry"):
        solve.job(root, state(), files, set(), "ready")


def test_an_issue_is_settled_when_it_is_closed_or_a_pull_request_will_close_it(monkeypatch):
    """A merged pull request is no longer open, so the issue itself has to be asked too."""
    pulls = [dict(number=924, body="Closes #873"), dict(number=930, body="Refs #891")]
    monkeypatch.setattr(solve.subprocess, "check_output", lambda cmd, **k: json.dumps(
        dict(state="CLOSED" if cmd[3] == "890" else "OPEN", assignees=[],
             author=dict(login="other" if cmd[3] == "892" else pick.MAINTAINER)) if cmd[1] == "issue" else pulls))
    assert [solve.settled(n) for n in (873, 890, 891)] == ["closed by #924", "the issue is closed", ""]
    assert "opened by the maintainer" in solve.settled(892)


@pytest.mark.parametrize("pull, wrong", [("", "missing"), ("only a title", "missing"), ("t" * 101 + "\nbody", "at most 100"),
                                         ("a title\n\ndrafted with Claude.", "mentions 'Claude'")])
def test_the_text_that_goes_out_under_a_name_is_looked_at(root, pull, wrong):
    (root / "src/PULL.md").write_text(pull)
    assert wrong in solve.letter(root)


def test_a_paper_about_an_agent_with_a_utility_is_no_credit_to_an_ai(root):
    solve.write(root / "src/PULL.md", "a title\n\nan agent with exponential utility in the merton model.")
    assert solve.letter(root) == ""


def test_a_turn_that_was_cut_off_continues_in_its_own_session(root, monkeypatch):
    monkeypatch.setattr(solve.shutil, "which", lambda name: "/bin/true")
    calls, answers = [], iter([client.Refused("weekly limit"), dict(state="turn_completed", commands=3, cost_usd=1.0)])
    monkeypatch.setattr(solve.subprocess, "run", lambda cmd, *, input, stdout, **k: (
        calls.append((cmd, input.decode())), stdout.write(b'{"type":"system","subtype":"init"}\n'),
        SimpleNamespace(returncode=0))[2])

    def receipt(*_):
        if isinstance(answer := next(answers), Exception):
            raise answer
        return answer
    monkeypatch.setattr(client, "receipt", receipt)
    st = state(session="s", news="Main moved. ")
    with pytest.raises(client.Refused):
        solve.turn(root, st, 1.0, 60)
    assert st["turns"] == 0 and st["news"]
    solve.turn(root, st, 1.0, 60)
    (first, said), (second, again) = calls
    assert "--session-id" in first and said == "Main moved. go" and "news" not in st
    assert "--resume" in second and again.startswith("Your last turn was cut off") and again.endswith("Main moved. go")
    assert (st["turns"], st["usd"], (root / "turns/1.cut1.events").is_file()) == (1, 1.0, True)


def test_the_agent_has_file_tools_and_the_containers_shell_only(tmp_path):
    cmd = solve.command(tmp_path, state(session="s", context=str(tmp_path / "refs")), 3)
    assert "--restricted" in cmd and cmd[cmd.index("--tools") + 1] == "Read,Grep,Glob,Edit,Write"
    server = json.loads(cmd[cmd.index("--mcp-config") + 1])["mcpServers"]["box"]
    assert server["args"][-2:] == ["x", str(tmp_path / "src")]
    rules = json.loads(cmd[cmd.index("--settings") + 1])["permissions"]
    assert "Bash" in rules["deny"] and not any(r.startswith("Bash") for r in rules["allow"])
    assert f"Edit(/{tmp_path}/src/tests/**)" in rules["deny"] and f"Edit(/{tmp_path}/src/**)" in rules["allow"]


def test_the_reader_can_only_read(tmp_path, monkeypatch):
    monkeypatch.setenv("SECRET", "x")
    cmd = client.command("claude-x", [tmp_path / "src", tmp_path / "refs"])
    assert cmd[cmd.index("--tools") + 1] == "Read,Grep,Glob" and cmd[cmd.index("--add-dir") + 1] == str(tmp_path / "refs")
    assert json.loads(cmd[cmd.index("--mcp-config") + 1]) == dict(mcpServers={})
    assert not [r for r in json.loads(cmd[cmd.index("--settings") + 1])["permissions"]["allow"] if not r.startswith("Read(")]
    assert "SECRET" not in client.environment()


def events(calls=1, tool="Read", **result):
    rows = [dict(type="assistant", message=dict(content=[dict(type="tool_use", name=tool)]))] * calls
    return "\n".join(map(json.dumps, [*rows, dict(type="result", result="Proved it.", total_cost_usd=0.12345) | result]))


def test_a_turn_counts_only_when_it_ran_and_answered():
    done = client.receipt(events(), 0)
    assert (done["state"], done["report"], done["commands"], done["cost_usd"]) == ("turn_completed", "Proved it.", 1, 0.12345)
    assert json.loads(client.receipt(events(structured_output=dict(delivers="all")), 0)["report"]) == dict(delivers="all")
    for broken in (events(calls=0), events(result=""), events(tool="StructuredOutput"), "", '{"cut'):
        assert client.receipt(broken, 0)["state"] == "failed"
    assert client.receipt(events(), 124)["state"] == "timeout"


def test_only_the_provider_can_refuse_a_turn():
    limit = "You've hit your usage limit. Try again later."
    with pytest.raises(client.Refused, match="usage limit"):
        client.receipt(events(is_error=True, result=limit), 1)
    # A report that discusses a limit, or an ordinary crash, is not the provider's refusal.
    assert client.receipt(events(result=limit), 0)["state"] == "turn_completed"
    assert client.receipt(events(result=limit), 1)["state"] == "failed"


def test_the_shell_keeps_both_ends_of_a_long_log(monkeypatch):
    seen = {}
    monkeypatch.setattr(shell.subprocess, "run", lambda cmd, **k: seen.update(cmd=cmd) or SimpleNamespace(
        returncode=1, stdout=b"first error\n" + b"x" * 50_000 + b"\nlast line\n"))
    text, failed = shell.Shell("box", "/w").call("lake build; rm -rf /")
    assert seen["cmd"] == ["docker", "exec", "-w", "/w", "box", "/slot/shell", "lake build; rm -rf /"]
    assert failed and text.startswith("first error") and text.endswith("last line\n[exit 1]") and len(text) < 31_000


def test_the_shell_answers_the_protocol(monkeypatch):
    box = shell.Shell("box", "/w")
    monkeypatch.setattr(box, "call", lambda command: (command.upper(), False))
    ask = lambda method, **params: shell.answer(box, dict(id=1, method=method, params=params))  # noqa: E731
    assert ask("initialize", protocolVersion="v")["result"]["protocolVersion"] == "v"
    assert [t["name"] for t in ask("tools/list")["result"]["tools"]] == ["shell"]
    assert ask("tools/call", name="shell", arguments=dict(command="ls"))["result"]["content"][0]["text"] == "LS"
    assert ask("tools/call", name="other", arguments={})["result"]["isError"] and "error" in ask("resources/list")
    assert shell.answer(box, dict(method="notifications/initialized")) is None


def test_the_brief_leaves_no_placeholder(root):
    text = solve.brief(root, state())
    assert not solve.re.search(r"\b(?:NUMBER|ISSUE|TOOLS|CONTEXT|MAINTAINER|BOX)\b", text)


def test_the_picker_offers_open_unclaimed_issues_that_stand_on_proved_nodes():
    node = lambda label, status="frontier", uses=(): bi.Node(label, label, status, tuple(uses))  # noqa: E731
    nodes = {n.label: n for n in (node("thm:done", "proved"), node("thm:a", uses=["thm:done"]),
                                  node("thm:b", uses=["thm:a"]), node("thm:c", uses=["thm:done"]))}

    def issue(number, label, *labels, pr=False, body=""):
        return bi.Issue(number, "t", "open", frozenset(labels), f"{body}\nBlueprint: {label}\n", pr)
    issues = [issue(1, "thm:c", "difficulty:medium"), issue(2, "thm:a", "difficulty:medium"), issue(3, "thm:b"),
              issue(4, "thm:done"), issue(5, "thm:c", "status:blocked-upstream"), issue(6, "thm:c", "open-problem"),
              issue(7, "thm:c", "difficulty:hard"), issue(8, "thm:c")]
    assert [(i.number, n) for i, n in pick.ready(issues, nodes, {8})] == [(2, 1), (1, 0), (7, 0)]
    theirs = issue(9, "thm:a", pr=True, body="closes #1")
    assert [i.number for i, _ in pick.ready([*issues, theirs], nodes, {8})] == [7]


def test_the_picker_never_takes_an_issue_a_stranger_opened(monkeypatch):
    rows = [bi._issue(dict(number=n, title="x", state="open", author=author, assigned=assigned))
            for n, author, assigned in ((1, pick.MAINTAINER, False), (2, "somebody", False),
                                        (501, pick.MAINTAINER, True), (502, "", False))]
    monkeypatch.setattr(bi, "fetch_issues", lambda: rows)
    monkeypatch.setattr(bi, "load_nodes", lambda: {})
    monkeypatch.setattr(pick, "ready", lambda issues, nodes, away: away)
    assert pick.free() == {2, 501, 502}


def test_the_lab_shows_what_was_said_and_nothing_private(tmp_path):
    root = tmp_path / "home/7"
    say = lambda t, *parts: json.dumps(dict(type="assistant", timestamp=t, message=dict(content=list(parts))))  # noqa: E731
    solve.write(root / "turns/1.events", "\n".join([
        say("2026-12-23T10:00:00Z", dict(type="thinking", thinking="secret plan"),
            dict(type="tool_use", name="shell", input=dict(command="cat hidden"))),
        json.dumps(dict(type="user", message=dict(content="output of hidden"))),
        say("2026-12-23T10:01:00Z", dict(type="text", text=f"Edited `{root}/src/MathFinLib/A.lean`, not /home/me/x, asked a@b.org."
                                         ' <script>alert(1)</script> [go](https://e.org/"onclick="x)')), '{"cut']))
    solve.write(root / "checks/1/refused.txt", "Two rows are stale\n\n+ docker run /var/secret")
    solve.write(root / "checks/1/note.txt", "Our mistake.")
    solve.write(root / "tools/issue.md", "# a title\n\nbody")
    solve.write(root / "src/REPORT.md", "ready\n\n# What is proved\n")
    solve.write(root / "state.json", json.dumps(state(issue=7)))
    assert lab.build(tmp_path / "home", tmp_path / "out", preview=True) == 1 and any((tmp_path / "assets").iterdir())
    text = "".join(p.read_text().partition("<main")[2] for p in (tmp_path / "out").iterdir())
    assert all(x in text for x in ("<code>MathFinLib/A.lean</code>", "Two rows are stale", "Our mistake", "What is proved"))
    assert not any(x in text for x in ("secret", "hidden", "/home/me", "a@b.org", str(tmp_path), "<script>alert", 'href="https://e.org'))


def test_a_python_without_pytest_never_reaches_the_agent(tmp_path, monkeypatch):
    """The last gate runs pytest. On 2026-12-23 five sound changes were refused because it was missing."""
    monkeypatch.setattr(verifier.importlib.util, "find_spec", lambda name: None)
    monkeypatch.setattr(sys, "argv", ["cloud", str(tmp_path / "home")])
    with pytest.raises(RuntimeError, match="has no pytest"):
        cloud.main()
