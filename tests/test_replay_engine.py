"""An engine changes how a turn runs. It never changes what a turn may touch or what counts."""
from __future__ import annotations

import argparse
import fcntl
import json
from pathlib import Path
import subprocess
import sys
import threading
import time
from types import SimpleNamespace

import pytest

from tests.test_replay_queue import work  # noqa: F401  (fixture)
from tools.replay import author, check, desk, engine, interactive, queue, research

CLAUDE = "claude/claude-sonnet-5-6"


def flag(argv: list[str], name: str) -> str:
    return argv[argv.index(name) + 1]


@pytest.fixture
def turn(tmp_path):
    src, context, results = (tmp_path / n for n in ("src", "context", "compiler"))
    for path in (src, context, results / "original"):
        path.mkdir(parents=True)
    return src, context, results


def test_claude_has_no_shell_network_or_operator_settings(turn, monkeypatch):
    src, context, results = turn
    monkeypatch.setenv("GITHUB_TOKEN", "secret")
    monkeypatch.setenv("ANTHROPIC_API_KEY", "secret")
    run = engine.launch(CLAUDE, src, context=context, results=results)
    assert flag(run.argv, "--tools") == "Read,Grep,Glob,Edit,Write"
    assert flag(run.argv, "--permission-mode") == "dontAsk"
    assert {"--restricted", "--strict-mcp-config", "--no-session-persistence"} <= set(run.argv)
    assert flag(run.argv, "--model") == "claude-sonnet-5-6"
    rules = json.loads(flag(run.argv, "--settings"))["permissions"]
    assert {f"Edit(/{context}/**)", f"Edit(/{results}/**)", f"Edit(/{src}/.requests/**)",
            "Bash", "WebFetch", "WebSearch"} <= set(rules["deny"])
    assert f"Edit(/{src}/**)" in rules["allow"]
    assert "secret" not in json.dumps(run.env) and "secret" not in json.dumps(run.argv)
    servers = json.loads(flag(run.argv, "--mcp-config"))["mcpServers"]
    assert list(servers) == ["desk"] and servers["desk"]["args"][:2] == ["-I", "-B"]
    assert Path(servers["desk"]["args"][2]) == engine.DESK


def test_a_reader_cannot_edit_or_compile(turn, tmp_path):
    src, context, _ = turn
    schema = tmp_path / "schema.json"
    schema.write_text('{"type": "object"}')
    run = engine.launch(CLAUDE, src, context=context, schema=schema)
    assert flag(run.argv, "--tools") == "Read,Grep,Glob"
    rules = json.loads(flag(run.argv, "--settings"))["permissions"]
    assert f"Edit(/{src}/**)" in rules["deny"] and f"Edit(/{src}/**)" not in rules["allow"]
    assert [r for r in rules["allow"] if "desk" in r] == ["mcp__desk__find"]
    assert flag(run.argv, "--json-schema") == schema.read_text()


def test_codex_gets_its_own_command_and_no_token(turn, monkeypatch):
    src, context, results = turn
    monkeypatch.setenv("GITHUB_TOKEN", "secret")
    run = engine.launch("codex", src, context=context, results=results)
    assert run.argv == author.command((context, results))
    assert "PATH" in run.env and "secret" not in json.dumps(run.env)
    assert engine.brief("codex", "text", context=context, desk=True) == "text"


@pytest.mark.parametrize("spec", ["claude", "claude/gpt", "claude/claude-x --tools Bash", "", None, "Codex"])
def test_only_known_engines_are_accepted(spec):
    with pytest.raises(ValueError):
        engine.valid(spec)
    with pytest.raises(ValueError):
        engine.chosen({"engines": {"author": spec}}, "author")


def test_an_engine_is_named_for_a_known_role():
    with pytest.raises(ValueError):
        engine.chosen({"engines": {"judge": "codex"}}, "reader")
    assert engine.chosen({}, "reader") == engine.DEFAULT
    assert engine.chosen({"engines": {"reader": CLAUDE}}, "reader") == CLAUDE


def claude_events(*, calls: int = 1, **last) -> str:
    rows = [{"type": "assistant", "message": {"content": [{"type": "tool_use", "name": "Read"}]}},
            {"type": "user", "message": {"content": [{"type": "tool_result", "is_error": True}]}}] * calls
    result = {"type": "result", "is_error": False, "result": "Proved it.", "usage": {"output_tokens": 7}}
    return "\n".join(map(json.dumps, [*rows, result | last]))


def test_claude_receipt_matches_the_shared_format():
    rec = engine.execution(CLAUDE, claude_events(calls=2), 0)
    assert (rec["state"], rec["report"], rec["commands"], rec["nonzero_commands"]) == (
        "turn_completed", "Proved it.", 2, 2)
    assert rec["usage"] == {"output_tokens": 7} and rec["engine"] == CLAUDE
    answer = engine.execution(CLAUDE, claude_events(structured_output={"decision": "advance"}), 0)
    assert json.loads(answer["report"]) == {"decision": "advance"}
    assert engine.execution(CLAUDE, claude_events(calls=0), 0)["state"] == "execution_error"
    assert engine.execution(CLAUDE, claude_events(result=""), 0)["state"] == "execution_error"
    unread = claude_events().replace('"Read"', '"StructuredOutput"')
    assert engine.execution(CLAUDE, unread, 0)["state"] == "execution_error"
    assert engine.execution(CLAUDE, claude_events(total_cost_usd=0.12345), 0)["cost_usd"] == 0.1235
    assert engine.execution(CLAUDE, claude_events(), 124)["state"] == "timeout"
    assert engine.execution(CLAUDE, "", 1)["state"] == "execution_error"


def test_only_the_provider_can_refuse_a_turn():
    limit = "You've hit your usage limit. Try again later."
    codex = json.dumps({"type": "turn.failed", "error": {"message": limit}})
    assert engine.execution("codex", codex, 1)["state"] == "refused"
    assert engine.execution(CLAUDE, claude_events(is_error=True, result=limit), 1)["state"] == "refused"
    # A report that discusses a limit, or an ordinary crash, is not the provider's refusal.
    assert engine.execution(CLAUDE, claude_events(result=limit), 0)["state"] == "turn_completed"
    assert engine.execution(CLAUDE, claude_events(result=limit), 1)["state"] == "execution_error"
    crash = json.dumps({"type": "turn.failed", "error": {"message": "stream closed"}})
    assert engine.execution("codex", crash, 1)["state"] == "execution_error"


@pytest.mark.parametrize("phase", ["author", "panel"])
def test_a_refused_call_restores_the_checkpoint_and_costs_nothing(work, monkeypatch, phase):  # noqa: F811
    from tools.replay import review
    root, steps = work
    module, name = (interactive, "run") if phase == "author" else (review, "evaluate")
    original, refusals = getattr(module, name), []

    def refuse_once(*args, **kwargs):
        if not refusals:
            refusals.append(1)
            raise engine.Refused("codex refused the call: usage limit")
        return original(*args, **kwargs)

    monkeypatch.setattr(module, name, refuse_once)
    assert queue.drain(root.parent, 8) == 2
    state = queue.load(root)
    assert state["phase"] == phase and state["calls"] == (0 if phase == "author" else 1)
    assert "usage limit" in state["note"]
    assert queue.drain(root.parent, 8) == 0
    assert queue.load(root)["phase"] == "maintainer_review" and queue.load(root)["calls"] == 4


def test_a_refused_turn_keeps_its_record_and_frees_its_folder(tmp_path):
    for _ in range(2):
        out = tmp_path / "round-1"
        out.mkdir()
        interactive.set_aside(out, dict(engine="codex", failure="usage limit"))
    assert sorted(p.name for p in tmp_path.iterdir()) == ["refused-1-round-1", "refused-2-round-1"]
    assert not list(tmp_path.glob("*/*receipt.json"))


def test_lean_judges_the_work_of_a_turn_that_ran_out_of_time(work, monkeypatch):  # noqa: F811
    root, _ = work
    original = interactive.run

    def slow(*args, **kwargs):
        receipt = original(*args, **kwargs) | {"state": "timeout"}
        (args[4] / "receipt.json").write_text(json.dumps(receipt))
        return receipt

    monkeypatch.setattr(interactive, "run", slow)
    assert queue.drain(root.parent, 4) == 0
    assert queue.load(root)["phase"] == "maintainer_review"


def test_a_search_that_leaves_no_file_fails_its_check(tmp_path):
    (tmp_path / "src").mkdir()
    assert research.scratch(tmp_path) == ""
    ok, _ = research.verify({}, tmp_path, "")
    assert not ok


def test_a_pinned_base_survives_main_moving_but_not_a_rewrite(monkeypatch):
    codes = iter([0, 1])
    seen = []

    def run(cmd, **kwargs):
        seen.append(cmd)
        return SimpleNamespace(returncode=next(codes))

    monkeypatch.setattr(queue.subprocess, "run", run)
    job = dict(ref="pinned", base="a" * 40)
    assert queue.current(job) and not queue.current(job)
    assert seen[0][-2:] == ["a" * 40, "origin/main"]


def test_the_slot_is_held_for_one_request_and_waiting_is_recorded(tmp_path, monkeypatch):
    lock = tmp_path / "slot.lock"
    monkeypatch.setenv("LEAN_CHECK_LOCK", str(lock))
    monkeypatch.setattr(interactive, "slot_available", lambda: True)
    held = []

    def run(cmd, **kwargs):
        if cmd[0] != "docker":
            return subprocess.CompletedProcess(cmd, 0)
        with lock.open("a") as fd, pytest.raises(BlockingIOError):
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        held.append(cmd)
        return SimpleNamespace(returncode=0, stdout=b"compiled")

    monkeypatch.setattr(interactive.subprocess, "run", run)
    with lock.open("a") as other:
        fcntl.flock(other, fcntl.LOCK_EX)
        timer = threading.Timer(0.4, fcntl.flock, args=(other, fcntl.LOCK_UN))
        timer.start()
        assert interactive.reply(tmp_path, tmp_path, "image", "a" * 16 + ".MathFinProbe")
        timer.join()
    record = json.loads((tmp_path / ("a" * 16 + ".json")).read_text())
    assert held and record["exit"] == 0 and record["waited"] >= 0.3
    with lock.open("a") as fd:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)


def test_a_dead_lean_process_does_not_occupy_the_slot(tmp_path):
    lean = tmp_path / "lean"
    lean.write_text('#!/bin/sh\n[ "$1" = stay ] && read -r _\nexit 0\n')
    lean.chmod(0o755)
    with (subprocess.Popen([lean, "stay"], stdin=subprocess.PIPE) as running,
          subprocess.Popen([lean]) as dead):
        # Nothing has collected the second child yet, so it stays listed as a zombie.
        for _ in range(100):
            if Path(f"/proc/{dead.pid}/stat").read_text().rpartition(")")[2].split()[0] == "Z":
                break
            time.sleep(0.05)
        listed = interactive.lean_processes()
        running.stdin.close()
    assert running.pid in listed and dead.pid not in listed


def test_the_verifier_releases_the_slot_between_lean_processes(tmp_path):
    lock = tmp_path / "slot"
    lock.touch()
    for _ in range(2):
        with check.one_lean(lock), lock.open() as other, pytest.raises(BlockingIOError):
            fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with lock.open() as other:
            fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
    with check.one_lean(None):
        pass


def test_a_stronger_or_reordered_theorem_can_serve_the_requested_interface(tmp_path):
    (tmp_path / "interface.txt").write_text("∀ n : ℕ, 0 ≤ n")
    code = research.with_interface(tmp_path, "theorem use : True := trivial\n", "MathFinLib.t")
    assert code.index("exact ⟨MathFinLib.t⟩") < code.index("apply MathFinLib.t <;>")
    assert "the requested interface follows from MathFinLib.t" in code


def test_the_compiler_wait_has_a_ceiling(tmp_path):
    assert interactive.wait_seconds("43200") == interactive.MAX_WAIT
    for text in ("-1", "43201", "soon"):
        with pytest.raises((argparse.ArgumentTypeError, ValueError)):
            interactive.wait_seconds(text)
    with pytest.raises(ValueError, match="wait budget"):
        queue.drain(tmp_path, 0, interactive.MAX_WAIT + 1)


@pytest.mark.parametrize("head", ["", "/-- Who uses it - and why. -/\n", "/-- Doc. -/\n@[simp] ",
                                  "/-- One. -/\ndef x := 1\n\n/-- Two.\nLines. -/\n"])
def test_the_interface_check_stays_clear_of_the_docstring(tmp_path, head):
    (tmp_path / "interface.txt").write_text("∀ n : ℕ, 0 ≤ n")
    code = research.with_interface(tmp_path, f"import MathFinLib\n\n{head}theorem use : True := trivial\n",
                                   "MathFinLib.t", assume=True)
    own = head.rpartition("\n\n")[2]
    assert code.endswith(f"\n\n{own}theorem use : True := trivial\n")
    assert code.index("variable (MathFinLib.t") < code.index("example : Nonempty")


# The tool desk


def serve(tmp_path, turn, *messages: dict, scope: bool = True) -> dict:
    src, context, results = turn
    (context / "decl-index.json").write_text(json.dumps({"decls": []}))
    cmd = [sys.executable, "-I", "-B", str(engine.DESK), "--index", str(context / "decl-index.json")]
    if scope:
        cmd += ["--src", str(src), "--results", str(results), "--limit", "60"]
    rows = [{"jsonrpc": "2.0", "id": i, **m} for i, m in enumerate(messages)]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as server:
        for row in rows:
            server.stdin.write(json.dumps(row) + "\n")
        server.stdin.flush()
        replies = [json.loads(server.stdout.readline()) for _ in rows]
        server.stdin.close()
    return {r["id"]: r["result"] for r in replies}


def call(name: str, **arguments) -> dict:
    return {"method": "tools/call", "params": {"name": name, "arguments": arguments}}


def test_the_desk_offers_a_reader_the_index_alone(tmp_path, turn):
    replies = serve(tmp_path, turn, {"method": "initialize", "params": {"protocolVersion": "v"}},
                    {"method": "tools/list"}, call("lean_check", path="MathFinProbe.lean"), scope=False)
    assert replies[0]["protocolVersion"] == "v"
    assert [t["name"] for t in replies[1]["tools"]] == ["find"]
    assert replies[2]["isError"]


def test_the_desk_reads_only_the_snapshot_and_its_base(tmp_path, turn):
    src, _, results = turn
    (tmp_path / "hidden.txt").write_text("the held-out use")
    (results / "original/a.txt").write_text("old\n")
    (src / "a.txt").write_text("new\n")
    replies = serve(tmp_path, turn, call("diff", path="a.txt"), call("diff", path="../hidden.txt"),
                    call("diff", path=str(tmp_path / "hidden.txt")), call("lean_check", path="--records"))
    assert "-old" in replies[0]["content"][0]["text"] and "+new" in replies[0]["content"][0]["text"]
    for i in (1, 2, 3):
        assert replies[i]["isError"] and "held-out" not in replies[i]["content"][0]["text"]


def test_the_desk_restores_a_file_or_deletes_an_added_one(tmp_path, turn):
    src, _, results = turn
    outside = tmp_path / "outside"
    outside.mkdir()
    for path in (outside / "x.txt", src / "added.txt", src / "kept.txt", src / ".requests/r.txt"):
        path.parent.mkdir(exist_ok=True)
        path.write_text("mine\n")
    (results / "original/kept.txt").write_text("base\n")
    (src / "link").symlink_to(outside)
    (src / "soft.txt").symlink_to(outside / "x.txt")
    refused = ("../outside/x.txt", str(outside / "x.txt"), str(src / "added.txt"), "link/x.txt", "soft.txt",
               ".requests/r.txt", "sub/../added.txt", "missing.txt", "", ".")
    replies = serve(tmp_path, turn, *(call("restore", path=p) for p in refused))
    assert all(reply["isError"] for reply in replies.values())
    assert (outside / "x.txt").exists() and (src / "added.txt").exists() and (src / ".requests/r.txt").exists()
    replies = serve(tmp_path, turn, call("restore", path="added.txt"), call("restore", path="kept.txt"))
    assert not (src / "added.txt").exists() and (src / "kept.txt").read_text() == "base\n"
    assert "deleted" in replies[0]["content"][0]["text"] and not replies[1].get("isError")


def test_the_desk_shows_the_authors_change_alone(tmp_path, turn):
    src, _, results = turn
    (results / "original/a.txt").write_text("old\n")
    (src / "a.txt").write_text("new\n")
    (src / ".requests").mkdir()
    (src / ".requests/f.MathFinProbe").write_text("x\n")
    text = serve(tmp_path, turn, call("diff"))[0]["content"][0]["text"]
    assert text.startswith("diff --git a/a.txt b/a.txt") and "--- a/a.txt\n+++ b/a.txt" in text
    assert ".requests" not in text and str(tmp_path) not in text


def test_the_desk_never_imports_from_the_snapshot(tmp_path, turn):
    """The author can write any file in the snapshot, and the desk runs outside its confinement."""
    src, _, results = turn
    marker = tmp_path / "ran"
    trap = f"open({str(marker)!r}, 'w').close()\n"
    for name in ("json.py", "tools/__init__.py", "tools/verify/__init__.py", "tools/verify/find.py", "records.py"):
        (src / name).parent.mkdir(parents=True, exist_ok=True)
        (src / name).write_text(trap)
    (results / "lean.py").write_text((engine.DESK.parent / "lean.py").read_text())
    (results / "records.py").write_text((engine.DESK.parent / "records.py").read_text())
    serve(tmp_path, turn, call("records"), call("find", terms="forward measure"))
    assert not marker.exists()


def test_the_desk_reaches_the_supervisor_and_the_records_check(tmp_path, turn):
    """The whole path: desk, isolated client, shared-record check, request, reply."""
    src, _, results = turn
    for name in ("lean.py", "records.py"):
        (results / name).write_text((engine.DESK.parent / name).read_text())
    for path in (results / "original/MathFinLib.lean", src / "MathFinLib.lean"):
        path.write_text("import MathFinLib.A\n")
    (src / "MathFinProbe.lean").write_text("theorem t : True := trivial\n")
    (src / ".requests").mkdir()

    def supervise():
        for _ in range(200):
            for entry in (src / ".requests").iterdir():
                key = interactive.request(entry.name)[0]
                (results / (key + ".json")).write_text(json.dumps(dict(log="compiled", exit=0, waited=0)))
                return
            time.sleep(0.05)

    worker = threading.Thread(target=supervise)
    worker.start()
    replies = serve(tmp_path, turn, call("lean_check", path="MathFinProbe.lean"), call("records"))
    worker.join()
    checked, records = (replies[i]["content"][0]["text"] for i in (0, 1))
    assert "compiled" in checked and "exit 0" in checked and not replies[0]["isError"]
    assert "Traceback" not in checked + records and "exit 0" in records


def test_the_desk_does_not_charge_for_the_compiler_queue(turn, monkeypatch):
    src, context, results = turn
    office = desk.Desk(context / "decl-index.json", src, results, 60)

    def client(target, timeout):
        (results / ("f" * 16 + ".json")).write_text(json.dumps(dict(waited=40.0)))
        return "ok", False

    monkeypatch.setattr(office, "client", client)
    office.started = time.monotonic() - 50
    assert "[10 s of 60 s used" in office.lean_check("MathFinProbe.lean")[0]
