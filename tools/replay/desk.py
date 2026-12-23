"""The controller's tools for an author without a shell, as an MCP server on stdio.

The server runs outside the author's confinement, so it never runs or imports anything from the
snapshot. ``lean_check`` leaves a module name for the supervisor, whose container has no network.
``records`` runs the pristine base's own checks and reads the author's files as data. ``find``
reads the pinned declaration index with the controller's copy of the search tool.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import threading
import time

REPO = Path(__file__).resolve().parents[2]
CLIP = 60_000
TEXT = {"type": "string"}


def tool(name: str, description: str, required: tuple[str, ...] = (), **properties: dict) -> dict:
    return {"name": name, "description": description,
            "inputSchema": {"type": "object", "properties": properties, "required": list(required),
                            "additionalProperties": False}}


FIND = tool("find", "Search the library's declaration index by words in a name, docstring or statement. "
            "Leave terms empty to list by mentions or used_by alone.",
            terms=TEXT, kind={**TEXT, "description": "theorem, def, structure, ..."},
            mentions={**TEXT, "description": "a constant the statement or proof uses"},
            used_by={**TEXT, "description": "a declaration, to list what uses it"},
            types={"type": "boolean", "description": "print each statement"},
            limit={"type": "integer", "minimum": 1, "maximum": 100})
AUTHOR = [
    tool("lean_check", "Compile one Lean file of the snapshot with its changed imports, offline. "
         "Use MathFinProbe.lean for scratch work.", ("path",), path=TEXT),
    tool("records", "Check shared records, source ratchets, benchmark citations, forbidden text and "
         "module docstrings against the base. Uses no compiler request."),
    tool("diff", "The snapshot's change against the pristine base, for one path or all of them.", path=TEXT),
    tool("restore", "Put one file back as it is on the base. A file you added is deleted.", ("path",), path=TEXT),
]


class Desk:
    def __init__(self, index: Path, src: Path | None, results: Path | None, limit: int):
        self.index, self.src, self.results, self.limit = index, src, results, limit
        self.started, self.waited = time.monotonic(), 0.0
        self.lean = threading.Lock()

    def tools(self) -> list[dict]:
        base = self.results and (self.results / "original").is_dir()
        return [FIND, *(t for t in AUTHOR if self.results and (base or t["name"] == "lean_check"))]

    def clock(self) -> str:
        used = int(time.monotonic() - self.started - self.waited)
        return f"\n[{used} s of {self.limit} s used, compiler queue excluded]"

    def call(self, name: str, args: dict) -> tuple[str, bool]:
        if name not in {t["name"] for t in self.tools()}:
            return f"No tool {name} in this turn", True
        return getattr(self, name)(**args)

    def process(self, cmd: list[str], cwd: Path, timeout: int) -> tuple[str, int]:
        p = subprocess.run(cmd, cwd=cwd, timeout=timeout, stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        text = p.stdout.decode(errors="replace")
        if len(text) > CLIP:
            text = text[:CLIP] + f"\n[{len(text) - CLIP} characters cut. Narrow the request.]"
        return text, p.returncode

    def find(self, terms: str = "", kind: str = "", mentions: str = "", used_by: str = "",
             types: bool = False, limit: int = 40) -> tuple[str, bool]:
        cmd = [sys.executable, "-B", "-m", "tools.verify.find", "--index", str(self.index),
               "--limit", str(int(limit))]
        cmd += [f"--{flag}={value}" for flag, value in
                (("kind", kind), ("mentions", mentions), ("used-by", used_by)) if value]
        cmd += (["--types"] if types else []) + ["--", *terms.split()]
        text, code = self.process(cmd, REPO, 120)
        return text or "No match.", code not in (0, 1)

    def client(self, target: str, timeout: int) -> tuple[str, bool]:
        # The supervisor's copy of lean.py, isolated from the snapshot it runs in.
        text, code = self.process([sys.executable, "-I", "-B", str(self.results / "lean.py"), target],
                                  self.src, timeout)
        return (text.strip() or "No diagnostics.") + f"\nexit {code}", code != 0

    def lean_check(self, path: str) -> tuple[str, bool]:
        if path.startswith("-"):
            return "Give a relative path to a Lean file.", True
        with self.lean:
            known = set(self.results.glob("*.json"))
            text, failed = self.client(path, 3500)
            for reply in set(self.results.glob("*.json")) - known:
                self.waited += json.loads(reply.read_text()).get("waited", 0)
        return text + self.clock(), failed

    def records(self) -> tuple[str, bool]:
        text, failed = self.client("--records", 200)
        return text + self.clock(), failed

    def diff(self, path: str = "") -> tuple[str, bool]:
        before, after = roots = self.results / "original", self.src
        if path:
            before, after = before / path, after / path
            if not all(p.resolve().is_relative_to(root) for p, root in
                       ((before, self.results / "original"), (after, self.src))):
                return "Give a path inside the snapshot.", True
            before = before if before.exists() else Path("/dev/null")
        text, code = self.process(["git", "diff", "--no-index", "--no-ext-diff", "--no-textconv",
                                   "--no-prefix", "--", str(before), str(after)], self.results, 60)
        # The supervisor's requests are not the author's work, and full paths only cost context.
        head, *files = text.split("diff --git ")
        text = head + "".join("diff --git " + f for f in files if "/.requests/" not in f.split("\n")[0])
        for root, short in zip(roots, ("a", "b")):
            text = text.replace(str(root).lstrip("/") + "/", short + "/")
        return text or "No change.", code not in (0, 1)

    def restore(self, path: str) -> tuple[str, bool]:
        # This server is not confined, so a link in the snapshot must not lead it elsewhere.
        root, target = self.src.resolve(), self.src / path
        if (not target.is_relative_to(self.src) or target.parent.resolve() / target.name != root / path
                or target.is_symlink() or Path(path).parts[:1] == (".requests",)):
            return "Give the plain path of a file inside the snapshot.", True
        original = self.results / "original" / path
        if original.is_file():
            shutil.copyfile(original, target)
            return f"{path} is as on the base.", False
        if not target.is_file():
            return f"No file {path}.", True
        target.unlink()
        return f"{path} is deleted.", False


def answer(desk: Desk, message: dict) -> dict | None:
    """One JSON-RPC reply, or nothing for a notification."""
    if "id" not in message:
        return None
    method, params = message.get("method"), message.get("params") or {}
    reply = {"jsonrpc": "2.0", "id": message["id"]}
    if method == "initialize":
        return reply | {"result": {"protocolVersion": params.get("protocolVersion", "2025-06-18"),
                                   "capabilities": {"tools": {}},
                                   "serverInfo": {"name": "mathfinlib-desk", "version": "1"}}}
    if method == "ping":
        return reply | {"result": {}}
    if method == "tools/list":
        return reply | {"result": {"tools": desk.tools()}}
    if method != "tools/call":
        return reply | {"error": {"code": -32601, "message": f"unknown method {method}"}}
    try:
        text, failed = desk.call(params["name"], params.get("arguments") or {})
    except (OSError, TypeError, ValueError, KeyError, subprocess.SubprocessError) as error:
        text, failed = f"The tool did not run: {type(error).__name__}: {error}", True
    return reply | {"result": {"content": [{"type": "text", "text": text}], "isError": failed}}


def serve(desk: Desk) -> None:
    lock = threading.Lock()

    def handle(message: dict) -> None:
        reply = answer(desk, message)
        if reply is not None:
            with lock:
                sys.stdout.write(json.dumps(reply) + "\n")
                sys.stdout.flush()

    # A search must not wait behind a compile, so each call has its own thread.
    for line in sys.stdin:
        if line.strip():
            threading.Thread(target=handle, args=(json.loads(line),), daemon=True).start()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--index", type=Path, required=True)
    cli.add_argument("--src", type=Path)
    cli.add_argument("--results", type=Path)
    cli.add_argument("--limit", type=int, default=1200)
    options = cli.parse_args()
    serve(Desk(options.index, options.src, options.results, options.limit))
