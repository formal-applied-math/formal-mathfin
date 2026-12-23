"""Run one author turn against a clean snapshot with a disposable offline Lean checker.

Only a validated module name crosses from the author to the supervisor. Each request gets a
fresh container and output path. Diagnostics are for editing, never evidence of final success.
The machine's one Lean slot is held for a single request, so other work can use it while the
author reads and writes. Time spent waiting for it is not charged to the author.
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

from . import author, engine

LIMIT = 1800
HERE = author.HERE
SLOT_WAIT = 1500
SETTLE = 75
MAX_WAIT = 12 * 3600  # all the time one unattended run may spend queueing for Lean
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


def helpers() -> tuple[tuple[Path, str], ...]:
    """The controller's own checker, never the candidate's copy."""
    return ((HERE / "check.py", "/helper/check.py"), (HERE / "Axioms.lean", "/helper/Axioms.lean"),
            (HERE.parent / "verify/library.py", "/helper/library.py"))


def docker(image: str, src: Path, seconds: int = 225) -> list[str]:
    return ["docker", "run", "--rm", "--pull=never", "--network", "none", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", "--cpus=2", "--memory=6g", "--pids-limit=256",
            "-v", f"{src}:/trial:ro",
            *(x for source, dest in helpers() for x in ("-v", f"{source}:{dest}:ro")),
            "--entrypoint", "timeout", image, "--kill-after=5s", f"{seconds}s", "python3",
            "/helper/check.py", "--lint"]


def lean_processes() -> list[int]:
    """Lean processes that can still use memory. A container whose first process never reaps its
    children keeps the dead ones listed for days."""
    found = subprocess.run(["pgrep", "-r", "R,S,D,T", "-x", "lean|lean-repl|leanchecker|lake"],
                           stdout=subprocess.PIPE, text=True)
    if found.returncode not in (0, 1):
        raise RuntimeError("Cannot list the running Lean processes")
    return [int(pid) for pid in found.stdout.split()]


def slot_available() -> bool:
    return not lean_processes()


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
    started, asked, waited = False, time.monotonic(), 0.0
    if not remaining:
        rc, log = 3, "Compiler budget used. Finish the work with the evidence already available."
    else:
        try:
            with WaitBudget(SLOT_WAIT, lambda: False).active(), lean_slot():
                waited, started = time.monotonic() - asked, True
                result = subprocess.run([*docker(image, src), module], timeout=250,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            rc, log = result.returncode, result.stdout.decode(errors="replace")
        except SlotBusy:
            waited = time.monotonic() - asked
            rc, log = 2, "Local Lean slot occupied. No check ran."
    payload = {"module": module, "exit": rc, "log": log, "started": started, "waited": round(waited, 1)}
    tmp = output.with_suffix(".tmp")
    tmp.write_text(json.dumps(payload))
    tmp.replace(output)
    return started


def wait_seconds(text: str) -> int:
    """A command-line wait for the compiler, within the ceiling."""
    seconds = int(text)
    if not 0 <= seconds <= MAX_WAIT:
        raise argparse.ArgumentTypeError(f"use 0 to {MAX_WAIT} seconds")
    return seconds


def wait_option(parser: argparse.ArgumentParser) -> None:
    """For a one-shot check, which would otherwise give up when the compiler is busy."""
    parser.add_argument("--wait-lean", type=wait_seconds, default=900, metavar="SECONDS",
                        help="Total time to wait for the compiler, at most 12 hours")


def lock_file() -> Path:
    """The lock every Lean client on this machine shares. A container can hold it too."""
    path = Path(os.environ.get("LEAN_CHECK_LOCK", "/tmp/mathfinlib-lean-repl.lock"))
    path.touch(exist_ok=True)
    return path


@contextmanager
def lean_slot(settle: float = SETTLE):
    """Hold the slot for one Lean process, never across a model turn.

    The process before this one can still be closing when its lock is already free.
    """
    with lock_file().open("a") as fd:
        try:
            acquire(fd)
        except BlockingIOError as e:
            raise SlotBusy("Local Lean slot locked") from e
        if not wait_for_slot(settle):
            raise SlotBusy("Local Lean slot occupied")
        yield


def slot_ready() -> bool:
    """A running author can own the lock between requests to the compiler."""
    try:
        with lean_slot(0):
            return True
    except SlotBusy:
        return False


def run(base: str, image: str, context: Path, task: str, out: Path, *, prior: bytes = b"",
        explore: bool = False, spec: str = engine.DEFAULT) -> dict:
    # Do not spend a turn while another process has the compiler for good.
    with lean_slot():
        pass
    return _turn(base, image, context, task, out, prior, explore, spec)


def _turn(base: str, image: str, context: Path, task: str, out: Path, prior: bytes, explore: bool,
          spec: str) -> dict:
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
        "CLIENT", str(results / "lean.py")).replace("MINUTES", str(LIMIT // 60)) + "\n" + task.strip() + "\n"
    brief = engine.brief(spec, brief, context=context, desk=True)
    (out / "prompt.txt").write_text(brief)
    start, began = time.monotonic(), int(time.time())
    events = out / "events.jsonl"
    remaining = CHECK_LIMIT
    with events.open("wb") as stdout, (out / "cli.log").open("wb") as stderr:
        turn = engine.launch(spec, src, context=context, results=results, limit=LIMIT)
        # The supervisor ends the turn on working time. The outer limit only catches a hang.
        cmd = ["timeout", "--kill-after=10s", f"{LIMIT * 4}s", *turn.argv]
        waited, expired = 0.0, False
        with (out / "prompt.txt").open("rb") as stdin, subprocess.Popen(
                cmd, cwd=src, env=turn.env, stdin=stdin, stdout=stdout, stderr=stderr) as proc:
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
                    if requests:
                        waited = sum(json.loads(p.read_text()).get("waited", 0)
                                     for p in results.glob("*.json"))
                    if not expired and time.monotonic() - start - waited > LIMIT:
                        expired = True
                        proc.terminate()
                    time.sleep(0.25)
            except BaseException:
                proc.terminate()
                raise
    data = engine.execution(spec, events.read_text(), 124 if expired else proc.returncode)
    if data["state"] == "refused":
        raise engine.Refused(set_aside(out, data))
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
    data.update(base=base, archive_sha256=archive, image=image, elapsed_s=int(time.monotonic() - start), began=began, waited_s=int(waited),
                changed=changed, patch_sha256=author.sha(patch), prompt_sha256=author.sha(brief.encode()),
                index_sha256=author.sha((context / "decl-index.json").read_bytes()),
                requests=len(responses), started=CHECK_LIMIT - remaining,
                checks=sum(r["exit"] in (0, 1) for r in responses),
                successful_checks=sum(r["exit"] == 0 for r in responses),
                input_patch_sha256=author.sha(prior))
    author.write(out / "receipt.json", (json.dumps(data, indent=2, ensure_ascii=False) + "\n").encode())
    return data


def set_aside(out: Path, data: dict) -> str:
    """Keep the record of a refused call, and free its folder for the call that replaces it."""
    n = 1 + sum(1 for _ in out.parent.glob(f"refused-*-{out.name}"))
    author.write(out / "refusal.json", (json.dumps(data, indent=2, ensure_ascii=False) + "\n").encode())
    out.rename(out.with_name(f"refused-{n}-{out.name}"))
    return f"{data['engine']} refused the call: {data['failure'][:300]}"


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("base")
    cli.add_argument("image")
    cli.add_argument("context", type=Path)
    cli.add_argument("task", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--prior", type=Path, help="previously reviewed patch against the same base")
    cli.add_argument("--engine", type=engine.valid, default=engine.DEFAULT)
    args = cli.parse_args()
    result = run(args.base, args.image, args.context.resolve(), args.task.read_text(),
                 args.out.resolve(), prior=args.prior.read_bytes() if args.prior else b"",
                 spec=args.engine)
    print(json.dumps(result, ensure_ascii=False))
    return int(result["state"] != "turn_completed" or not result["changed"] or not result["checks"])


if __name__ == "__main__":
    raise SystemExit(main())
