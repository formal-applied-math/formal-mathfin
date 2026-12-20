"""Run Codex against a clean snapshot with a disposable offline Lean checker.

Only a validated module name crosses from the author to the supervisor. Each request gets a
fresh container and output path. Diagnostics are for editing, never evidence of final success.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
import fcntl
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
from typing import Callable

from . import author

LIMIT = 1200
HERE = author.HERE
SLOT_WAIT = 75
CHECK_LIMIT = 40


class SlotBusy(BlockingIOError):
    """No output directory was made and no model process was started."""


@dataclass
class WaitBudget:
    seconds: int
    stopped: Callable[[], bool]

    @contextmanager
    def active(self):
        token = _wait.set(self)
        try:
            yield
        finally:
            _wait.reset(token)


_wait: ContextVar[WaitBudget | None] = ContextVar("lean_wait", default=None)


def acquire(fd) -> None:
    """Join the same kernel lock queue as other Lean clients, within the idle budget."""
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return
    except BlockingIOError:
        budget = _wait.get()
        if not budget or not budget.seconds or budget.stopped():
            raise
    # flock on this inherited file description remains held by the parent.
    # A loop of nonblocking attempts can starve behind even a small queue.
    started = time.monotonic()
    try:
        with subprocess.Popen(["flock", "-w", str(budget.seconds), "-E", "75", str(fd.fileno())],
                              pass_fds=(fd.fileno(),)) as waiter:
            try:
                while True:
                    if budget.stopped():
                        raise BlockingIOError("Paused while waiting for Lean")
                    try:
                        code = waiter.wait(timeout=1)
                        break
                    except subprocess.TimeoutExpired:
                        continue
            finally:
                if waiter.poll() is None:
                    waiter.terminate()
        if code == 75 or budget.stopped():
            raise BlockingIOError("Lean wait expired or paused")
        if code:
            raise RuntimeError(f"Could not acquire the compiler lock ({code})")
    finally:
        elapsed = math.ceil(time.monotonic() - started)
        budget.seconds = max(0, budget.seconds - elapsed)


def request(name: str) -> tuple[str, str]:
    key, _, module = name.partition(".")
    if (not re.fullmatch("[0-9a-f]{16}", key) or not module.startswith("MathFin")
            or not all(s.isidentifier() for s in module.split("."))):
        raise ValueError("invalid compiler request")
    return key, module


def ignored(src: Path, directory: Path, entries: list[str]) -> set[str]:
    """Exclude the scratch protocol and interpreter caches, including in repair runs."""
    skip = {name for name in entries if name == "__pycache__"}
    if Path(directory) == src:
        skip.update({".requests", "MathFinProbe.lean"})
    return skip


def docker(image: str, src: Path) -> list[str]:
    return ["docker", "run", "--rm", "--pull=never", "--network", "none", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", "--cpus=2", "--memory=6g", "--pids-limit=256",
            "-v", f"{src}:/trial:ro", "-v", f"{HERE}/check.py:/helper/check.py:ro",
            "-v", f"{HERE.parent}/verify/library.py:/helper/library.py:ro",
            "--entrypoint", "timeout", image, "--kill-after=5s", "225s", "python3",
            "/helper/check.py", "--lint"]


def slot_available() -> bool:
    return subprocess.run(["pgrep", "-x", "lean|lean-repl|leanchecker|lake"],
                          stdout=subprocess.DEVNULL).returncode == 1


def wait_for_slot(seconds: float) -> bool:
    deadline = time.monotonic() + seconds
    while not slot_available():
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return False
        time.sleep(min(2, remaining))
    return True


def reply(src: Path, results: Path, image: str, name: str, *, remaining: int = CHECK_LIMIT) -> bool:
    """Return whether this request started a container, including failed invocations."""
    key, module = request(name)
    output = results / (key + ".json")
    if output.exists():
        return False
    # No author-supplied paths are opened by the host. In particular, no candidate
    # Python, Lake configuration or shell code runs here.
    started = False
    if not remaining:
        rc, log = 3, "Compiler budget used. Finish the work with the evidence already available."
    elif not wait_for_slot(SLOT_WAIT):
        rc, log = 2, "Local Lean slot occupied. No check ran."
    else:
        started = True
        result = subprocess.run([*docker(image, src), module], timeout=250,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        rc, log = result.returncode, result.stdout.decode(errors="replace")
    payload = {"module": module, "exit": rc, "log": log, "started": started}
    tmp = output.with_suffix(".tmp")
    tmp.write_text(json.dumps(payload))
    tmp.replace(output)
    return started


@contextmanager
def lean_slot():
    lock = Path(os.environ.get("LEAN_CHECK_LOCK", "/tmp/mathfinlib-lean-repl.lock"))
    with lock.open("a") as fd:
        try:
            acquire(fd)
        except BlockingIOError as e:
            raise SlotBusy("Local Lean slot locked") from e
        if not slot_available():
            raise SlotBusy("Local Lean slot occupied")
        yield


def slot_ready() -> bool:
    """A running author can own the lock between requests to the compiler."""
    try:
        with lean_slot():
            return True
    except SlotBusy:
        return False


def run(base: str, image: str, context: Path, task: str, out: Path, *, prior: bytes = b"",
        explore: bool = False) -> dict:
    with lean_slot():
        return _turn(base, image, context, task, out, prior, explore)


def _turn(base: str, image: str, context: Path, task: str, out: Path, prior: bytes, explore: bool) -> dict:
    if not all((context / name).exists() for name in
               ("decl-index.json", "mathlib/Mathlib", "BrownianMotion/BrownianMotion")):
        raise ValueError("Missing build index or pinned dependency sources")
    if context in out.parents or context == out:
        raise ValueError("read-only references must not include the trial directory")
    out.mkdir(mode=0o700, parents=True)
    src, results = out / "src", out / "compiler"
    archive = author.snapshot(base, src)
    results.mkdir()
    if not explore:
        # The writable snapshot has no Git history. Keep an independent, read-only
        # recovery source for the author, including on a repair of an older patch.
        shutil.copytree(src, results / "original")
        shutil.copyfile(HERE / "records.py", results / "records.py")
    if prior:
        author.apply_patch(src, prior)
    review_log = src / "docs/values-review.md"
    prior_review = review_log.read_bytes()
    shutil.copyfile(HERE / "lean.py", results / "lean.py")
    queue = src / ".requests"
    queue.mkdir()
    template = "explore.txt" if explore else "interactive.txt"
    brief = (HERE / template).read_text().replace("ORIGINAL", str(results / "original")).replace(
        "CONTEXT", str(context)).replace(
        "CLIENT", str(results / "lean.py")) + "\n" + task.strip() + "\n"
    (out / "prompt.txt").write_text(brief)
    start = time.monotonic()
    events = out / "events.jsonl"
    remaining = CHECK_LIMIT
    with events.open("wb") as stdout, (out / "cli.log").open("wb") as stderr:
        cmd = ["timeout", "--kill-after=10s", f"{LIMIT}s", *author.command((context, results))]
        with (out / "prompt.txt").open("rb") as stdin, subprocess.Popen(
                cmd, cwd=src, stdin=stdin, stdout=stdout, stderr=stderr) as proc:
            try:
                while proc.poll() is None:
                    if queue.is_symlink():
                        raise ValueError("request directory replaced")
                    requests = sorted(queue.iterdir())
                    for entry in requests:
                        if proc.poll() is not None:
                            break
                        if reply(src, results, image, entry.name, remaining=remaining):
                            remaining -= 1
                    time.sleep(0.25)
            except BaseException:
                proc.terminate()
                raise
    data = author.execution(events.read_text(), proc.returncode)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        clean, candidate = Path(tmp) / "base", Path(tmp) / "candidate"
        author.snapshot(base, clean)
        if explore and prior:
            # A post-review experiment may read the assembled contribution, never edit it.
            author.apply_patch(clean, prior)
        if src.is_symlink():
            raise ValueError("unexpected workspace symlink")
        shutil.copytree(src, candidate, symlinks=True, ignore=lambda p, files: ignored(src, p, files))
        changed, patch = author.difference(clean, candidate)
        if (candidate / "docs/values-review.md").read_bytes() != prior_review:
            raise ValueError("An author cannot certify its own review")
    (out / "candidate.patch").write_bytes(patch)
    responses = [json.loads(p.read_text()) for p in results.glob("*.json")]
    data.update(base=base, archive_sha256=archive, image=image, elapsed_s=int(time.monotonic() - start),
                changed=changed, patch_sha256=author.sha(patch), prompt_sha256=author.sha(brief.encode()),
                index_sha256=author.sha((context / "decl-index.json").read_bytes()),
                requests=len(responses), started=CHECK_LIMIT - remaining,
                checks=sum(r["exit"] in (0, 1) for r in responses),
                successful_checks=sum(r["exit"] == 0 for r in responses),
                input_patch_sha256=author.sha(prior))
    (out / "receipt.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    return data


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("base")
    cli.add_argument("image")
    cli.add_argument("context", type=Path)
    cli.add_argument("task", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--prior", type=Path, help="previously reviewed patch against the same base")
    args = cli.parse_args()
    result = run(args.base, args.image, args.context.resolve(), args.task.read_text(),
                 args.out.resolve(), prior=args.prior.read_bytes() if args.prior else b"")
    print(json.dumps(result, ensure_ascii=False))
    return int(result["state"] != "turn_completed" or not result["changed"] or not result["checks"])


if __name__ == "__main__":
    raise SystemExit(main())
