"""The solver's one shell, as an MCP server on stdio. Every command runs in the sealed container.

The model's client runs on this machine with file tools only. It reaches no process here, so no rule
about the text of a command has to hold.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import threading
import time

CLIP = 30_000
SECONDS = 6000  # a wait for the Lean slot and the 15 minutes a command may then use it
TOOL = dict(name="shell", description="Run one bash command in the sealed container, from the root of your checkout. "
            "The library is compiled there. No network. Lean commands wait for the machine's one slot.",
            inputSchema=dict(type="object", properties=dict(command=dict(type="string")), required=["command"],
                             additionalProperties=False))


class Shell:
    def __init__(self, container: str, src: str):
        self.start = ["docker", "exec", "-w", src, container, "/slot/shell"]

    def call(self, command: str) -> tuple[str, bool]:
        began = time.time()
        p = subprocess.run([*self.start, command], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=SECONDS)
        if log := os.environ.get("SHELL_LOG"):  # how long the agent waited for its commands, and nothing they said
            with open(log, "a") as stream:
                stream.write(f"{began:.1f} {time.time():.1f}\n")
        text = p.stdout.decode(errors="replace")
        if len(text) > CLIP:  # the first error and the last line are the ones that matter
            text = f"{text[:CLIP // 2]}\n[{len(text) - CLIP} characters cut]\n{text[-CLIP // 2:]}"
        return f"{text.rstrip()}\n[exit {p.returncode}]", p.returncode != 0


def answer(shell: Shell, message: dict) -> dict | None:
    """One JSON-RPC reply, or nothing for a notification."""
    if "id" not in message:
        return None
    method, params = message.get("method"), message.get("params") or {}
    reply = dict(jsonrpc="2.0", id=message["id"])
    if method == "initialize":
        return reply | dict(result=dict(protocolVersion=params.get("protocolVersion", "2025-06-18"),
                                        capabilities=dict(tools={}), serverInfo=dict(name="mathfinlib-shell", version="1")))
    if method == "ping":
        return reply | dict(result={})
    if method == "tools/list":
        return reply | dict(result=dict(tools=[TOOL]))
    if method != "tools/call":
        return reply | dict(error=dict(code=-32601, message=f"unknown method {method}"))
    try:
        if params["name"] != TOOL["name"]:
            raise ValueError(f"no tool {params['name']}")
        text, failed = shell.call(params["arguments"]["command"])
    except (OSError, TypeError, ValueError, KeyError, subprocess.SubprocessError) as error:
        text, failed = f"The tool did not run: {type(error).__name__}: {error}", True
    return reply | dict(result=dict(content=[dict(type="text", text=text)], isError=failed))


def serve(shell: Shell) -> None:
    lock = threading.Lock()

    def handle(message: dict) -> None:
        if (reply := answer(shell, message)) is not None:
            with lock:
                print(json.dumps(reply), flush=True)

    # A search must not wait behind a compile, so each call has its own thread.
    for line in sys.stdin:
        if line.strip():
            threading.Thread(target=handle, args=(json.loads(line),), daemon=True).start()


if __name__ == "__main__":
    serve(Shell(*sys.argv[1:]))
