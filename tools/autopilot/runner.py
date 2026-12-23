"""One bounded step: continue the open investigation, or start the next one. Never publishes."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import time

from tools.discovery import cycle, session
from tools.replay import integrate, interactive, prepare, queue, recheck
from . import desk, report

STALLS = 3
# After a refusal the next attempt waits 15 minutes, then 30, up to six hours.
BACKOFF, LONGEST = 900, 6 * 3600
PATIENCE = 48 * 3600
BUSY = (interactive.SlotBusy, integrate.Busy)
FAILURES = (OSError, RuntimeError, ValueError, KeyError, TypeError, subprocess.SubprocessError)


class Idle(Exception):
    """Nothing to start now. The reason stays in ``status`` until something starts."""


def say(name: str, text: str) -> None:
    print(time.strftime("%Y-%m-%d %H:%M"), name, text, flush=True)


def mark(book: Path) -> str:
    """A fingerprint of finished work. A checkpoint's time and note change even when nothing did."""
    done = [*book.glob("turn-*/receipt.json"), *book.glob("design-*/controls.json"),
            *book.glob("design-*/reason.txt"), *book.glob("jobs/handoff.json")]
    state = book / "jobs/investigation/state.json"
    data = json.loads(state.read_text()) if state.exists() else {}
    step = {k: v for k, v in data.items() if k not in {"time", "note"}}
    return json.dumps([{str(p.relative_to(book)): queue.digest(p) for p in done}, step], sort_keys=True)


def running(book: Path) -> bool:
    """An operator, or a child that outlived its runner, may still hold the notebook."""
    try:
        with session.locked(book):
            return False
    except BlockingIOError:
        return True


def ending(book: Path) -> tuple[str, str] | None:
    """Read the notebook's own records. Nothing here guesses from printed text."""
    if (book / "declined.json").exists():
        return "declined", ""
    state = book / "jobs/investigation/state.json"
    if state.exists():
        data = json.loads(state.read_text())
        phase = data["phase"]
        if phase in {"blocked", "exhausted", "stale"}:
            return phase, data.get("note", "")
        if phase in {"calling", "interrupted"}:
            return "interrupted", data.get("note", "")
        return ("ready", "") if phase == "maintainer_review" else None
    lost = [p.parent.name for p in book.glob("turn-*/reservation.json")
            if not desk.loads(p.parent / "receipt.json")]
    if lost:
        return "interrupted", "No answer was saved for " + ", ".join(lost)
    failed = [p.parent.name for p in book.glob("turn-*/receipt.json")
              if desk.loads(p).get("state") != "turn_completed"]
    return ("interrupted", "The model failed at " + ", ".join(failed)) if failed else None


def choose(home: Path, cfg: dict, now: float, base: str, context: Path) -> dict | None:
    """The next usable request, or a standing question. A bad request never blocks the ones behind it."""
    for folder in desk.waiting(home):
        try:
            topic, source, exclude = desk.request(folder)
            return dict(name=folder.name, area=None, topic=topic, source=source, exclude=exclude,
                        inquiry=desk.inquiry(folder))
        except (ValueError, OSError) as e:
            set_aside(home, folder.name, e)
    if not cfg["standing"]:
        return None
    found = desk.next_area(home, base, context / "decl-index.json")
    if not found:
        return None
    area, exclude = found
    stem = f"{area.lower()}-{time.strftime('%Y%m%d', time.localtime(now))}"
    past = desk.records(home)
    name = next(n for n in (stem, *(f"{stem}-{i}" for i in range(2, 1000))) if n not in past)
    return dict(name=name, area=area, source="", exclude=exclude,
                topic=desk.REMIT.format(area=area, topic=desk.AREAS[area]))


def set_aside(home: Path, name: str, error: Exception) -> None:
    (home / "inbox" / name / "problem.txt").write_text(f"{error}\nFix the request, then delete this file.\n")
    say(name, f"set aside. {error}")


def begin(home: Path, cfg: dict, now: float) -> str:
    if halted := desk.fault_run(home):
        raise RuntimeError("Three machine faults in a row: " + ", ".join(halted)
                           + ". Read their reports, then run `acknowledge`")
    for name in desk.reused(home):
        set_aside(home, name, ValueError("This name belongs to an earlier investigation. Rename the folder"))
    try:
        base = desk.fetch()
        desk.tidy(home, base)
    except FAILURES as e:
        raise Idle(f"Cannot prepare main yet. {e}") from e
    if why := desk.obstacle(home, cfg, now):
        raise Idle(why)
    if not desk.waiting(home) and not cfg["standing"]:
        raise Idle("The inbox is empty")
    tracker = home / "work" / ".tracker"
    try:
        context = desk.references(home, base)
        queue.write(tracker, prepare.tracker())
        agree = desk.consistent(base, tracker)
    except FAILURES as e:
        # The network, GitHub or a build that has not finished. No model has been asked.
        raise Idle(f"Cannot prepare main yet. {e}") from e
    if not agree:
        raise Idle(f"The blueprint and the issues disagree on {base[:12]}, so no submission could pass")
    task = choose(home, cfg, now, base, context)
    if task is None:
        raise Idle("No usable request, and no area with three unused modules")
    name = task["name"]
    book = home / "work" / name
    if book.exists():
        # Nothing was recorded for this name, so no model has seen it. A half-written plan is no evidence.
        if any(book.glob("turn-*")):
            raise RuntimeError(f"{book} has model turns but no record")
        shutil.rmtree(book)
    try:
        with session.locked(book):
            session.plan(book, context, tracker, task["topic"], cfg["contributor"], set(task["exclude"]),
                         cfg["calls"], task["source"], pin=True,
                         engines=dict(author=cfg["author"], reader=cfg["reader"]))
    except ValueError as e:
        if task["area"]:
            raise RuntimeError(f"Cannot plan a standing question on {task['area']}. {e}") from e
        set_aside(home, name, e)
        raise Idle(f"The request {name} was set aside") from e
    desk.save(home, name, dict(opened=now, stage="research", base=base, area=task["area"],
                               source=bool(task["source"]), inquiry=task.get("inquiry"), stalls=0, refused=0,
                               not_before=0))
    say(name, f"started on {base[:12]}")
    return name


def close(home: Path, name: str, record: dict, outcome: str, reason: str = "", patch: bytes | None = None) -> None:
    book = home / "work" / name
    chosen = book / "selected.json"
    if chosen.exists():
        record["module"] = json.loads(chosen.read_text())["proposal"]["module"]
    record.update(stage="closed", outcome=outcome, reason=reason, closed=time.time())
    record.pop("waiting", None)
    report.deliver(home, name, record, book, patch)
    desk.save(home, name, record)
    desk.slim(book)
    say(name, f"closed: {outcome}. {home / 'outbox' / name / 'REPORT.md'}")


def hold(home: Path, name: str, record: dict, why: str, **changes) -> None:
    """The open investigation waits. ``status`` says for what and since when."""
    waiting = dict(since=since(record.get("waiting"), why, time.time()), why=why[:600])
    desk.save(home, name, record, waiting=waiting, **changes)
    say(name, why)


def exhausted(book: Path) -> bool:
    """No call is left for a step that needs one. This is an ordinary ending, not a fault."""
    state = desk.loads(book / "jobs/investigation/state.json")
    return state.get("phase") in {"author", "panel", "explore", "challenge"} and queue.batch_budget(book / "jobs")[1] <= 0


def research(home: Path, cfg: dict, name: str, record: dict) -> None:
    book = home / "work" / name
    if any((folder / "STOP").exists() for folder in (home, book)) or running(book):
        hold(home, name, record, "Held by an operator")
        return
    try:
        # Docker is down, the image was removed or the disk is full. None of this is the proof's fault.
        desk.references(home, record["base"])
    except FAILURES as e:
        hold(home, name, record, f"Cannot work now. {e}")
        return
    before, refused, note, busy, changed, code = mark(book), len(desk.refusals(book)), "", False, "", None
    try:
        code = cycle.run(book, cfg["wait_lean"])
        busy = code == queue.WAITING
    except BUSY as e:
        busy, note = True, str(e)
    except session.Changed as e:
        changed = str(e)
    except session.Unusable as e:
        close(home, name, record, "design rejected", str(e))
        return
    except session.Spent as e:
        close(home, name, record, "exhausted", str(e))
        return
    except FAILURES as e:
        note = f"{type(e).__name__}: {e}"
    done = ending(book)
    if done and done[0] == "ready":
        record.pop("waiting", None)
        desk.save(home, name, record, stage="recheck", finished=time.time(), stalls=0, not_before=0)
        say(name, "advanced by its readers, now checking it on main")
    elif done:
        close(home, name, record, *done)
    elif changed:
        close(home, name, record, "stale", changed)
    elif (book / "STOP").exists():
        hold(home, name, record, "Held by an operator")
    elif len(desk.refusals(book)) > refused:
        if sum(desk.begun(desk.loads(p)) for p in desk.refusals(book)) >= STALLS:
            close(home, name, record, "stuck", f"The provider cut off {STALLS} calls that had begun work. {note}")
            return
        count = record["refused"] + 1
        wait = min(BACKOFF * 2 ** (count - 1), LONGEST)
        hold(home, name, record, f"The provider refused the call. Attempt {count + 1} comes in {wait // 60} "
             f"minutes. {note}", refused=count, not_before=time.time() + wait)
    elif code == 3 and not (book / "jobs").exists():
        close(home, name, record, "design rejected")
    elif code is not None and exhausted(book):
        close(home, name, record, "exhausted", "Every call was used before the work was complete.")
    elif busy:
        hold(home, name, record, f"Waiting for Lean. {note}".strip(), stalls=0, refused=0)
    elif mark(book) != before:
        record.pop("waiting", None)
        desk.save(home, name, record, stalls=0, refused=0)
        say(name, note or "paused with progress")
    else:
        state = book / "jobs/investigation/state.json"
        note = note or (json.loads(state.read_text()).get("note", "") if state.exists() else "")
        stalls = record["stalls"] + 1
        hold(home, name, record, f"No progress ({stalls} of {STALLS}). {note}", stalls=stalls)
        if stalls >= STALLS:
            close(home, name, record, "stuck", note)


def finish(home: Path, cfg: dict, name: str, record: dict) -> None:
    """Main moves while a proof is written. Deliver only what was verified on the newest build."""
    book = home / "work" / name
    job = book / "jobs/investigation"
    try:
        state = json.loads((job / "state.json").read_text())
        queue.check_state(job, queue.read_job(job), state)
        folder = job / f"round-{state['round']}"
        verified = (folder / "verified.patch").read_bytes()
    except (OSError, ValueError, KeyError, TypeError) as e:
        # The evidence no longer matches its record, so no patch is handed over as verified.
        close(home, name, record, "stale", f"{e}. The last patch is under {job}")
        return
    try:
        head = desk.fetch()
    except FAILURES as e:
        hold(home, name, record, f"Cannot reach main. {e}")
        return
    if head == record["base"]:
        close(home, name, dict(record, head=head), "ready", patch=verified)
        return
    late, started = time.time() - record["finished"] > PATIENCE, False
    try:
        desk.save(home, name, record, head=head)
        desk.tidy(home)
        desk.references(home, head)
        again = home / "work/jobs" / f"{name}-{head[:12]}"
        if not again.exists():
            given = home / "work/.assignment" / again.name
            shutil.rmtree(given, ignore_errors=True)
            given.mkdir(parents=True)
            for part in ("task.txt", "Consumer.lean", "interface.txt"):
                shutil.copyfile(job / part, given / part)
            spec = {k: v for k, v in json.loads((job / "job.json").read_text()).items()
                    if k not in {"base", "image", "ref", "context", "live"}}
            (given / "job.json").write_text(json.dumps(spec, indent=2))
            prepare.prepare(home / "work", given, pin=True)
        tries = 1 + sum(1 for _ in (home / "work").glob(f"check-{again.name}-*"))
        out = home / "work" / f"check-{again.name}-{tries}"
        started = True
        with interactive.WaitBudget(cfg["wait_lean"], lambda: (home / "STOP").exists()).active():
            recheck.recheck(again, job / state["source"], out)
    except BUSY as e:
        hold(home, name, record, f"Waiting for Lean. {e}")
    except integrate.ScopeError as e:
        close(home, name, record, "merge by hand", str(e), verified)
    except integrate.Rejected as e:
        close(home, name, record, "fails on main", str(e), verified)
    except FAILURES as e:
        # Main may have no finished build yet, which resolves by itself. A check that ran and broke
        # gets three tries, because each one takes the shared compiler for many minutes.
        hold(home, name, record, f"Cannot check on main yet. {type(e).__name__}: {e}",
             stalls=record["stalls"] + started)
        if late or record["stalls"] >= STALLS:
            close(home, name, record, "not rechecked", str(e), verified)
    else:
        close(home, name, record, "ready", patch=(out / "rechecked.patch").read_bytes())


def idle(home: Path) -> dict | None:
    path = home / "idle.json"
    return json.loads(path.read_text()) if path.exists() else None


def since(last: dict | None, why: str, now: float) -> str:
    """The first tick that gave this reason, whatever its figures, so a wait that never ends is visible."""
    if last and re.sub(r"\d", "", last["why"]) == re.sub(r"\d", "", why):
        return last["since"]
    return time.strftime("%Y-%m-%d %H:%M", time.localtime(now))


def tick(home: Path) -> None:
    cfg = desk.settings(home)
    with desk.locked(home):
        if (home / "STOP").exists():
            say("idle", "STOP is present")
            return
        now = time.time()
        active = next((n for n, r in desk.records(home).items() if r["stage"] != "closed"), None)
        if active is None:
            try:
                active = begin(home, cfg, now)
            except (Idle, *FAILURES) as e:
                say("idle", str(e))
                queue.write(home / "idle.json",
                            json.dumps(dict(since=since(idle(home), str(e), now), why=str(e))).encode())
                if isinstance(e, Idle):
                    return
                raise
            (home / "idle.json").unlink(missing_ok=True)
        try:
            work(home, cfg, active, now)
        except FAILURES as e:
            hold(home, active, desk.records(home)[active], f"The step broke. {type(e).__name__}: {e}")
            raise


def work(home: Path, cfg: dict, name: str, now: float) -> None:
    record = desk.records(home)[name]
    if record["stage"] == "research":
        if now < record["not_before"]:
            say(name, "waiting after a refusal")
            return
        research(home, cfg, name, record)
        record = desk.records(home)[name]
    if record["stage"] == "recheck":
        finish(home, cfg, name, record)


def status(home: Path) -> dict:
    cfg, past, now = desk.settings(home), desk.records(home), time.time()
    done = [r for r in past.values() if r["stage"] == "closed"]
    return dict(open={n: dict(stage=r["stage"], waiting=r.get("waiting")) for n, r in past.items()
                      if r["stage"] != "closed"},
                inbox=[p.name for p in desk.waiting(home)],
                week=desk.spending(home, now), obstacle=desk.obstacle(home, cfg, now), idle=idle(home),
                stopped=(home / "STOP").exists(), faults=desk.fault_run(home),
                endings={o: sum(r["outcome"] == o for r in done) for o in sorted({r["outcome"] for r in done})},
                to_review=[n for n, r in past.items() if r.get("outcome") in
                           {"ready", "merge by hand", "fails on main", "not rechecked"}
                           and not (home / "outbox" / n / "reviewed").exists()])


def pause(home: Path, on: bool) -> None:
    """The open investigation stops at its next step boundary, so no paid call is lost."""
    if on:
        # First here, so that an investigation being started this moment sees it.
        (home / "STOP").touch()
    for folder in (home, *(home / "work" / n for n, r in desk.records(home).items() if r["stage"] == "research")):
        if on:
            (folder / "STOP").touch()
        else:
            (folder / "STOP").unlink(missing_ok=True)
            (folder / "DRAIN").unlink(missing_ok=True)


def acknowledge(home: Path) -> None:
    with desk.locked(home):
        for name in desk.fault_run(home):
            desk.save(home, name, desk.records(home)[name], seen=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("tick", "status", "stop", "drain", "go", "acknowledge"))
    parser.add_argument("home", type=Path)
    args = parser.parse_args()
    home = args.home.absolute()
    try:
        if args.command == "tick":
            tick(home)
        elif args.command == "status":
            print(json.dumps(status(home), indent=2, ensure_ascii=False))
        elif args.command == "acknowledge":
            acknowledge(home)
        elif args.command == "drain":
            (home / "DRAIN").touch()
        else:
            pause(home, args.command == "stop")
    except BlockingIOError:
        say("idle", "another runner holds this folder")
        return int(args.command != "tick")  # Anything else asked for was not done.
    except FAILURES as e:
        print(f"Stopped. {type(e).__name__}: {e}", flush=True)
        return 1
    return 0
