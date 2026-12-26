"""The model's client. It gets file tools on named folders, its login, and nothing else of the operator's machine."""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import re
import shutil

REFUSAL = re.compile(r"(?:usage|session|weekly|rate|spend(?:ing)?|credit)[ -]limit|hit your .{0,20}limit|rate_limit"
                     r"|overloaded|quota|not logged in|please run /login|authentication|oauth token|insufficient credits",
                     re.I)


# The operator pays for these and for no other. A session that ran on another model stops the work.
MODELS = re.compile(r"claude-(?:sonnet|haiku)-")


class Refused(RuntimeError):
    """The provider declined to run the turn. That judges nothing, and the same call can be made later."""


def command(model: str, folders: list[Path], *, edit: Path | None = None, closed: tuple[str, ...] = (),
            server: dict | None = None) -> list[str]:
    """The first folder is the one it works in. Its settings, and the operator's, are not loaded."""
    tools = ["Read", "Grep", "Glob"] + (["Edit", "Write"] if edit else [])
    rules = {"allow": [f"mcp__{name}" for name in server or {}] + [f"Read(/{p}/**)" for p in folders]
             + ([f"Edit(/{edit}/**)"] if edit else []),
             "deny": [f"Edit(/{edit}/{p}/**)" for p in closed] + ["WebFetch", "WebSearch", "Bash"]}
    return ["claude", "-p", "--restricted", "--strict-mcp-config", "--mcp-config", json.dumps({"mcpServers": server or {}}),
            "--disable-slash-commands", "--no-chrome", "--tools", ",".join(tools),
            "--settings", json.dumps({"permissions": rules}), "--permission-mode", "dontAsk", "--permission-prompts", "none",
            "--model", model, "--output-format", "stream-json", "--verbose",
            *(x for p in folders[1:] for x in ("--add-dir", str(p)))]


def environment() -> dict[str, str]:
    env = {k: os.environ[k] for k in ("HOME", "USER", "LANG", "CLAUDE_CODE_OAUTH_TOKEN") if k in os.environ}
    return env | dict(PATH=os.pathsep.join([str(Path(shutil.which("claude") or "claude").parent), "/usr/bin", "/bin"]),
                      CLAUDE_CODE_DISABLE_AUTO_MEMORY="1", CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC="1",
                      MCP_TOOL_TIMEOUT="6100000", MCP_TIMEOUT="60000")


def receipt(events: str, exit_code: int) -> dict:
    """What a turn left behind: its answer, its cost, and whether it ran at all."""
    calls, results = 0, []
    for line in events.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue  # a line cut off with its session
        if row.get("type") == "assistant":
            # Handing in the answer is not evidence that anything was read.
            calls += sum(b.get("type") == "tool_use" and b.get("name") != "StructuredOutput"
                         for b in row["message"]["content"])
        elif row.get("type") == "result":
            results.append(row)
    last = results[-1] if results else {}
    if other := [m for m in last.get("modelUsage") or {} if not MODELS.match(m)]:
        raise RuntimeError(f"This session ran on {', '.join(other)}, which nobody asked for")
    said = last.get("structured_output")
    said = json.dumps(said, ensure_ascii=False) if said is not None else (last.get("result") or "").strip()
    cost = last.get("total_cost_usd")
    if not isinstance(cost, (int, float)) or not math.isfinite(cost) or cost < 0:
        cost = None
    out = dict(state="turn_completed", exit_code=exit_code, commands=calls, report=said,
               cost_usd=cost)
    if exit_code in (124, 137):
        return out | dict(state="timeout")
    if not exit_code and len(results) == 1 and not last.get("is_error") and said and calls:
        return out
    # Only the provider's own error counts as a refusal. A report can also discuss limits and quotas.
    failure = f"{last.get('api_error_status') or ''} {last.get('result') or ''}".strip() if last.get("is_error") else ""
    if REFUSAL.search(failure):
        raise Refused(failure[:300])
    return out | dict(state="failed", failure=failure[:600])
