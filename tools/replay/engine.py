"""The model clients a turn can run on, behind one launch and one receipt format.

A turn names its engine as ``codex`` or ``claude/<model id>``. Codex gets a shell inside its own
permission profile. Claude gets no shell: file tools confined to the snapshot and the pinned
references, and the controller's tool desk (``desk.py``) for search, Lean and the records check.
No engine sees the network, the user's settings, the live checkout or another trial.

A provider that refuses a call (quota, sign-in, overload) has not judged anything. That is
``Refused``: the supervisor restores the checkpoint before the call, and a later run repeats it.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import sys

from . import author

DEFAULT = "codex"
SPEC = re.compile(r"codex|claude/claude-[a-z0-9][a-z0-9.-]*")
ROLES = ("author", "reader")
# Lean judges what an author leaves behind, so running out of time is still a submission.
CHECKABLE = ("turn_completed", "timeout")
DESK = Path(__file__).resolve().parent / "desk.py"
REFUSAL = re.compile(r"(?:usage|session|weekly|rate|spend(?:ing)?|credit)[ -]limit|hit your .{0,20}limit"
                     r"|rate_limit|overloaded|quota|not logged in|please run /login|authentication"
                     r"|oauth token|insufficient credits", re.I)
SHELL_FREE = """
You have no shell in this run. The controller gives you these tools in place of the commands named
in the brief.
- find: the declaration index, in place of `python3 -m tools.verify.find`.
- Read, Grep and Glob: the snapshot, and the read-only sources under CONTEXT.
Any other command the brief or CLAUDE.md names is not available here. Skip it. The operator runs it.
"""
DESK_NOTES = """- lean_check: compile one file, in place of `python3 CLIENT <path>`.
- records: the shared-record, ratchet, citation and doc checks, in place of `python3 CLIENT --records`.
- diff: your whole change against the pristine base.
- restore: put one file back as on the base, or delete a file you added.
- Edit and Write: files in the snapshot. Edit makes the small, exact replacements shared files need.
Each lean_check and records reply ends with the time used. Waiting for the compiler is not charged.
"""


class Refused(RuntimeError):
    """The provider declined to run the turn. No result exists and none was lost."""


@dataclass(frozen=True)
class Launch:
    argv: list[str]
    env: dict[str, str] | None


def valid(spec: object) -> str:
    if not isinstance(spec, str) or not SPEC.fullmatch(spec):
        raise ValueError("Name an engine as codex or claude/<model id>")
    return spec


def chosen(job: dict, role: str) -> str:
    """The engine a job assigns to its author (searches, submissions, challenge) or its readers."""
    engines = job.get("engines", {})
    if not isinstance(engines, dict) or set(engines) - set(ROLES):
        raise ValueError("Engines are named for the author and the reader")
    return valid(engines.get(role, DEFAULT))


def brief(spec: str, text: str, *, context: Path, desk: bool) -> str:
    """The instructions are the same for each engine. Only the way to run a check differs."""
    if spec == "codex":
        return text
    notes = SHELL_FREE + (DESK_NOTES if desk else "")
    return notes.replace("CONTEXT", str(context)) + "\n" + text


def launch(spec: str, src: Path, *, context: Path, results: Path | None = None,
           schema: Path | None = None, limit: int = 1200) -> Launch:
    """``results`` is the supervisor's side of an authoring turn. Without it a turn is read-only."""
    valid(spec)
    read_only = tuple(p for p in (context, results) if p)
    if spec == "codex":
        cmd = author.command(read_only, writable=results is not None)
        if schema:
            cmd[-1:-1] = ["--output-schema", str(schema)]
        # Its own sandbox filters files, not variables. A token in the operator's shell stays there.
        return Launch(cmd, {k: os.environ[k] for k in ("HOME", "USER", "LANG", "PATH", "CODEX_HOME")
                            if k in os.environ})
    tools = ["Read", "Grep", "Glob"] + (["Edit", "Write"] if results else [])
    # Without -I the server would import from the snapshot, which the author can edit.
    server = [sys.executable, "-I", "-B", str(DESK), "--index", str(context / "decl-index.json")]
    if results:
        server += ["--src", str(src), "--results", str(results), "--limit", str(limit)]
    names = ["find"] + (["lean_check", "records", "diff", "restore"] if results else [])
    closed = [f"Edit(/{p}/**)" for p in read_only] + [f"Edit(/{src}/.requests/**)"]
    settings = {
        "permissions": {
            "allow": [f"mcp__desk__{n}" for n in names] + [f"Read(/{p}/**)" for p in (src, *read_only)]
            + ([f"Edit(/{src}/**)"] if results else []),
            "deny": closed + ([] if results else [f"Edit(/{src}/**)"]) + ["WebFetch", "WebSearch", "Bash"],
        },
    }
    cmd = ["claude", "-p", "--restricted", "--strict-mcp-config", "--mcp-config",
           json.dumps({"mcpServers": {"desk": {"command": server[0], "args": server[1:]}}}),
           "--disable-slash-commands", "--no-session-persistence", "--no-chrome",
           "--tools", ",".join(tools), "--permission-mode", "dontAsk", "--permission-prompts", "none",
           "--settings", json.dumps(settings), "--model", spec.partition("/")[2],
           "--output-format", "stream-json", "--verbose"]
    for path in read_only:
        cmd += ["--add-dir", str(path)]
    if schema:
        cmd += ["--json-schema", schema.read_text()]
    # Nothing else of the operator's environment crosses, in particular no token.
    env = {k: os.environ[k] for k in ("HOME", "USER", "LANG", "CLAUDE_CODE_OAUTH_TOKEN") if k in os.environ}
    env.update(PATH=os.pathsep.join([str(Path(shutil.which("claude") or "claude").parent), "/usr/bin", "/bin"]),
               CLAUDE_CODE_DISABLE_AUTO_MEMORY="1", CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC="1",
               MCP_TOOL_TIMEOUT="3600000", MCP_TIMEOUT="60000")
    return Launch(cmd, env)


def execution(spec: str, events: str, exit_code: int) -> dict:
    """One receipt format. ``refused`` is the provider's decision, never the turn's result."""
    data = author.execution(events, exit_code) if spec == "codex" else _claude(events, exit_code)
    data["engine"] = spec
    if data["state"] == "execution_error":
        message = _failure(events)
        data["failure"] = message[:600]
        if REFUSAL.search(message):
            data["state"] = "refused"
    return data


def _rows(events: str) -> list[dict]:
    rows = []
    for line in events.splitlines():
        try:
            row = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(row, dict):
            rows.append(row)
    return rows


def _failure(events: str) -> str:
    """Only the provider's own error events. A model's report can also discuss limits and quotas."""
    parts = []
    for row in _rows(events):
        if row.get("type") in {"turn.failed", "error"}:
            parts.append(json.dumps(row.get("error") or row.get("message") or ""))
        elif row.get("type") == "result" and row.get("is_error"):
            parts.append(f"{row.get('api_error_status') or ''} {row.get('result') or ''}")
    return " ".join(parts)


def _claude(events: str, exit_code: int) -> dict:
    calls = errors = 0
    results = []
    for row in _rows(events):
        content = (row.get("message") or {}).get("content") if isinstance(row.get("message"), dict) else None
        for block in content if isinstance(content, list) else ():
            if not isinstance(block, dict):
                continue
            if row.get("type") == "assistant" and block.get("type") == "tool_use":
                # Handing in the answer is not evidence that anything was read.
                calls += block.get("name") != "StructuredOutput"
            elif row.get("type") == "user" and block.get("type") == "tool_result":
                errors += bool(block.get("is_error"))
        if row.get("type") == "result":
            results.append(row)
    last = results[-1] if results else {}
    structured = last.get("structured_output")
    report = json.dumps(structured, ensure_ascii=False) if structured is not None else last.get("result") or ""
    if exit_code in {124, 137}:
        state = "timeout"
    elif exit_code or len(results) != 1 or last.get("is_error") or not report.strip() or not calls:
        state = "execution_error"
    else:
        state = "turn_completed"
    usage = {k: v for k, v in (last.get("usage") or {}).items() if isinstance(v, int)}
    return dict(state=state, exit_code=exit_code, commands=calls, nonzero_commands=errors, usage=usage,
                denied=len(last.get("permission_denials") or []),
                cost_usd=round(last.get("total_cost_usd") or 0, 4) if last else None, report=report.strip())
