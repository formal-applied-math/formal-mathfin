"""Continue a financial research notebook through a private, reviewed contribution."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile
import time

from tools.replay import interactive, queue
from .formalize import assess, shared_levels, sweep_evidence
from .session import Notebook, Spent, encoded, locked, read


def design(book: Notebook, wait: int) -> Path | None:
    selected = book.choose()
    if not selected:
        return None
    idle = interactive.WaitBudget(wait, lambda: (book.root / "STOP").exists())
    # The planner never holds the compiler while reading or deciding. A busy slot
    # may interrupt the controls, but completed calls are recovered by digest.
    while True:
        try:
            with idle.active():
                return assess(book, selected)
        except interactive.SlotBusy:
            while idle.seconds > 0 and not idle.stopped():
                delay = min(idle.seconds, 15)
                time.sleep(delay)
                idle.seconds -= delay
                if interactive.slot_ready():
                    break
            else:
                raise


def evidence(book: Notebook, chosen: Path) -> dict:
    files = [*book.root.glob("turn-*/receipt.json"), *book.root.glob("turn-*/reservation.json"),
             *book.root.glob("turn-*/prompt.txt"), book.root / "selected.json",
             *sweep_evidence(chosen),
             *(chosen / f for f in ("controls.log", "controls.json", "draft.json", "submitted.json"))]
    if len(list(book.root.glob("turn-*/receipt.json"))) != book.spent():
        raise ValueError("Incomplete design evidence")
    for folder in book.root.glob("turn-*"):
        book.completed(folder)
    version = chosen.name[-1]
    submitted = read(chosen / "submitted.json")
    if (book.completed(book.root / f"turn-assess-{version}")["decision"] != "proceed"
            or book.completed(book.root / f"turn-draft-{version}") != submitted
            or shared_levels(submitted) != read(chosen / "draft.json")
            or not book.completed(book.root / f"turn-reconstruct-{version}")
            or read(chosen / "controls.json")["result"] is not True
            or read(chosen / "controls.json")["log"] != queue.digest(chosen / "controls.log")):
        raise ValueError("Design has no accepted fidelity review and controls")
    fingerprints = {str(f.relative_to(book.root)): queue.digest(f) for f in files}
    return dict(plan=book.digest, selected=chosen.name, evidence=fingerprints,
                design_calls=book.spent(), solve_limit=book.data["limit"] - book.spent())


def promote(book: Notebook, chosen: Path) -> Path:
    """An atomic handoff. Only the question and permitted edits reach the proof authors."""
    jobs = book.root / "jobs"
    record = evidence(book, chosen)
    if record["solve_limit"] < 8:
        raise Spent("Too few calls are left for two searches, synthesis, author, three readings and challenge")
    with tempfile.TemporaryDirectory(dir=book.root) as tmp:
        work = Path(tmp) / "jobs"
        dst = work / "investigation"
        dst.mkdir(mode=0o700, parents=True)
        for name in (*queue.INPUTS, "interface.txt"):
            shutil.copyfile(chosen / name, dst / name)
        queue.freeze(work, record["solve_limit"])
        record["batch"] = queue.digest(work / "batch.json")
        queue.write(work / "handoff.json", encoded(record))
        work.rename(jobs)
    return jobs


def check_handoff(book: Notebook, jobs: Path) -> None:
    book.check()
    handoff = read(jobs / "handoff.json")
    chosen = handoff["selected"]
    if chosen not in {"design-1", "design-2", "design-3"}:
        raise ValueError("Unrecognized design")
    record = evidence(book, book.root / chosen)
    record["batch"] = queue.digest(jobs / "batch.json")
    if record != handoff or read(jobs / "batch.json")["limit"] != record["solve_limit"]:
        raise ValueError("Review, budget or batch changed")
    for name in (*queue.INPUTS, "interface.txt"):
        if queue.digest(jobs / "investigation" / name) != queue.digest(book.root / chosen / name):
            raise ValueError("Accepted design and frozen job differ")


def run(root: Path, wait: int, prepare_only: bool = False) -> int:
    with locked(root):
        book = Notebook(root)
        jobs = root / "jobs"
        if not jobs.exists():
            chosen = design(book, wait)
            if chosen is None:
                print("No accepted design. See the notebook for the objections.")
                return 3
            jobs = promote(book, chosen)
        check_handoff(book, jobs)
        if prepare_only:
            print("Design frozen. No proof work requested.")
            return 0
        result = queue.drain(jobs, book.data["limit"] - book.spent(), wait, stop=root / "STOP")
        check_handoff(book, jobs)
        _, remaining = queue.batch_budget(jobs)
        print(json.dumps(dict(design_calls=book.spent(), remaining=remaining,
                              total_calls=book.data["limit"] - remaining,
                              release="private_only")))
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--wait-lean", type=interactive.wait_seconds, default=900,
                        metavar="SECONDS")
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    try:
        raise SystemExit(run(args.root.resolve(), args.wait_lean, args.prepare_only))
    except (OSError, RuntimeError, ValueError, KeyError, TypeError) as exc:
        print(f"Paused. {exc}", file=sys.stderr)
        raise SystemExit(2)
