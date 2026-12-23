"""The solver's one shell, as an MCP server on stdio. Every command runs in the sealed container.

The model's client runs on this machine with file tools only. It reaches no process here, so no rule
about the text of a command has to hold.
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.replay import desk  # noqa: E402

CLIP = 30_000
SECONDS = 6000  # a wait for the Lean slot and the 15 minutes a command may then use it
SHELL = desk.tool("shell", "Run one bash command in the sealed container, from the root of your checkout. "
                  "The library is compiled there. No network. Lean commands wait for the machine's one slot.",
                  ("command",), command=desk.TEXT)


class Shell:
    def __init__(self, container: str, src: str):
        self.start = ["docker", "exec", "-w", src, container, "/slot/shell"]

    def tools(self) -> list[dict]:
        return [SHELL]

    def call(self, name: str, args: dict) -> tuple[str, bool]:
        p = subprocess.run([*self.start, args["command"]], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=SECONDS)
        text = p.stdout.decode(errors="replace")
        if len(text) > CLIP:  # the first error and the last line are the ones that matter
            text = f"{text[:CLIP // 2]}\n[{len(text) - CLIP} characters cut]\n{text[-CLIP // 2:]}"
        return f"{text.rstrip()}\n[exit {p.returncode}]", p.returncode != 0


if __name__ == "__main__":
    desk.serve(Shell(*sys.argv[1:]))
