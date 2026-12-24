"""The machine's one Lean slot. Two processes that load Mathlib do not fit in its memory."""
from __future__ import annotations

from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import subprocess
import time

SETTLE = 75  # seconds a Lean process may take to close after its lock is free
PAUSE = 60


def lock_file() -> Path:
    """The lock every Lean client on this machine shares. A container can hold it too."""
    path = Path(os.environ.get("LEAN_CHECK_LOCK", "/tmp/mathfinlib-lean-repl.lock"))
    path.touch(exist_ok=True)
    return path


def running() -> list[int]:
    """Lean processes that still use memory. A container whose first process never reaps its children keeps the dead
    ones listed for days."""
    found = subprocess.run(["pgrep", "-r", "R,S,D,T", "-x", "lean|lean-repl|leanchecker|lake"], stdout=subprocess.PIPE,
                           text=True, timeout=30)
    if found.returncode not in (0, 1):
        raise RuntimeError("Cannot list the running Lean processes")
    return [int(pid) for pid in found.stdout.split()]


def quiet(seconds: float) -> bool:
    deadline = time.monotonic() + seconds
    while running():
        if time.monotonic() >= deadline:
            return False
        time.sleep(2)
    return True


@contextmanager
def lean_slot():
    """Hold the slot for one Lean process, however long the queue is. Never hold it while a model works.

    Not every process takes the lock. While one runs without it, the lock goes back, so that nobody waits behind us."""
    with lock_file().open("a") as lock:
        while True:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if quiet(SETTLE):
                break
            fcntl.flock(lock, fcntl.LOCK_UN)
            time.sleep(PAUSE)
        yield
