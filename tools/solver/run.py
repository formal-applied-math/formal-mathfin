"""Continue the open issue, or take the next one. A timer calls this, so a restart loses nothing. Publishes nothing."""
from __future__ import annotations

import argparse
import fcntl
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time

from tools.replay import author, engine, integrate
from tools.verify import blueprint_issues as bi
from . import lab, land, pick, solve
from .land import Idle

OPEN = ("work", "check", "read")
FAULTS = 3  # in a row without progress. The cause is then this machine or the verifier, and a person has to look.
BACKOFF, LONGEST = 900, 6 * 3600  # after the provider refuses a call
WEEK = 7 * 86400
CLAIM = "working on this one now. i'll write here if i get stuck."
FAILURES = (OSError, RuntimeError, ValueError, KeyError, TypeError, subprocess.SubprocessError)


def rooms(home: Path) -> list[tuple[Path, dict]]:
    return [(p.parent, json.loads(p.read_text())) for p in sorted(home.glob("[0-9]*/state.json"))]


def upcoming(home: Path, auto: bool) -> int:
    """The operator's list first. Only ``auto`` lets the picker choose, and then only the maintainer's issues."""
    listed = home / "next.txt"
    lines = listed.read_text().splitlines() if listed.is_file() else []
    for number in (int(m[1]) for x in lines if (m := re.match(r"\s*#?(\d+)\b", x))):
        if (home / str(number) / "state.json").exists():
            continue
        if not (taken := solve.settled(number)):
            return number
        print(f"#{number} is passed over: {taken}", flush=True)
    if auto and (rows := pick.free(home)):
        return rows[0][0].number
    raise Idle("No issue is left to take" if auto else f"Nothing is open, and {listed} names no other free issue")


def begin(home: Path, past: list[dict], args: argparse.Namespace) -> Path:
    spent = sum(s["usd"] + s["reader_usd"] for s in past if s.get("started", 0) > time.time() - WEEK)
    if spent >= args.weekly_usd:
        raise Idle(f"{spent:.2f} of {args.weekly_usd:.0f} USD is spent this week")
    number = upcoming(home, args.auto)
    base, root = land.newest(), home / str(number)
    land.make_room(home, base)
    if root.exists():  # this machine stopped while the workspace was being made, and no agent has seen it
        shutil.rmtree(root)
    solve.start(root, number, base, dict(contributor=integrate.MAINTAINER, author=args.author, reader=args.reader,
                                         limit_usd=args.usd))
    return root


def claim(number: int) -> None:
    """Tell people that the issue is being worked on, once, from the operator's account."""
    raw = json.loads(subprocess.check_output(
        ["gh", "issue", "view", str(number), "--repo", bi.REPO, "--json", "comments"], timeout=120))
    if not any(c["author"]["login"] == pick.MAINTAINER and c["body"].strip() == CLAIM for c in raw["comments"]):
        subprocess.run(["gh", "issue", "comment", str(number), "--repo", bi.REPO, "--body", CLAIM], check=True,
                       stdout=subprocess.DEVNULL, timeout=120)


def step(home: Path, args: argparse.Namespace) -> str:
    """One issue at a time, to its ending or to the first thing that stops it."""
    if (home / "STOP").exists():
        raise Idle("STOP is present")
    past = rooms(home)
    live = [(r, s) for r, s in past if s["phase"] in OPEN or s["phase"] in land.DONE and not s.get("branch")]
    if halted := [str(s["issue"]) for _, s in live if s.get("faults", 0) >= FAULTS]:
        raise Idle(f"#{', #'.join(halted)} failed {FAULTS} times without progress. Read its log, then set faults to 0")
    if live and not (due := [r for r, s in live if s.get("not_before", 0) <= time.time()]):
        raise Idle("Waiting after the provider refused a call")
    try:
        root = due[0] if live else begin(home, [s for _, s in past], args)
    except FAILURES as e:  # the network, GitHub, Docker or a build of main that has not finished
        raise Idle(f"Cannot start the next issue yet. {type(e).__name__}: {e}") from e
    before = json.loads((root / "state.json").read_text())
    if args.claim and before["phase"] in OPEN and not before.get("claimed"):
        try:
            claim(before["issue"])
        except FAILURES as e:
            raise Idle(f"#{root.name} waits until its comment can be posted. {type(e).__name__}: {e}") from e
        solve.save(root, before, claimed=True)
    try:
        return f"#{root.name} ended: {land.carry(root)}"
    except BlockingIOError:
        raise Idle(f"#{root.name} is being worked on by another process") from None
    except engine.Refused as e:
        now = json.loads((root / "state.json").read_text())
        times = now.get("refused", 0) + 1 if progress(now) == progress(before) else 1
        wait = min(BACKOFF * 2 ** (times - 1), LONGEST)
        solve.save(root, now, refused=times, not_before=time.time() + wait,
                   note=f"the provider refused the call, next attempt in {wait // 60} minutes. {e}")
    except FAILURES as e:
        now = json.loads((root / "state.json").read_text())
        faults = now.get("faults", 0) + 1 if progress(now) == progress(before) else 1
        solve.save(root, now, faults=faults, note=f"stopped by {type(e).__name__}: {e} ({faults} of {FAULTS})"[:600])
    return f"#{root.name} waits for the next call"


def progress(state: dict) -> tuple:
    return state["turns"], state["checks"], state["readings"]


def show(home: Path, out: Path, done: threading.Event) -> None:
    """Keep the lab's pages current while the agent works. A page that fails never stops the work."""
    while True:
        try:
            lab.build(home, out, preview=True)
        except FAILURES as e:
            print(f"The lab was not updated. {type(e).__name__}: {e}", flush=True)
        if done.wait(60):
            return


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("home", type=Path, help="a private folder outside any checkout. next.txt in it lists issues")
    cli.add_argument("--auto", action="store_true", help="when next.txt is used up, let the picker choose")
    cli.add_argument("--claim", action="store_true", help="comment on an issue from your account when its work starts")
    cli.add_argument("--weekly-usd", type=float, default=100.0)
    cli.add_argument("--usd", type=float, default=20.0, help="spending limit for one issue")
    cli.add_argument("--author", default="claude/claude-sonnet-5-6")
    cli.add_argument("--reader", default="claude/claude-sonnet-5-6")
    cli.add_argument("--lab", type=Path, help="keep a private preview of the lab in this folder")
    args = cli.parse_args()
    integrate.equipped()
    home = args.home.resolve()
    if home.is_relative_to(author.REPO):
        cli.error("choose a folder outside the checkout")
    done = threading.Event()
    with (home / ".run.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("Another call is still working")
            return 0
        if args.lab:
            page = threading.Thread(target=show, args=(home, args.lab, done))
            page.start()
        try:
            said = step(home, args)
            print(time.strftime("%Y-%m-%d %H:%M"), said, flush=True)  # the time it ended, not the time it began
        except Idle as e:
            print(time.strftime("%Y-%m-%d %H:%M"), e, flush=True)
        finally:
            done.set()
            if args.lab:
                page.join()
    return 0


if __name__ == "__main__":
    sys.exit(main())
