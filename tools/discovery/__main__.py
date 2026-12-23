"""Investigate a financial research remit or a specific source in a private notebook."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from tools.replay import author, engine, interactive, prepare, queue
from . import cycle, session


def start(root: Path, args: argparse.Namespace) -> None:
    if any(p.name != ".lock" for p in root.iterdir()):
        raise ValueError("Use a fresh workspace or resume the original run")
    topic = args.remit.read_text()
    excerpt = args.source.read_text() if args.source else ""
    if not topic.strip() or (args.source and not excerpt.strip()):
        raise ValueError("Empty remit or source")
    exclude = session.read(args.exclude) if args.exclude else []
    if not isinstance(exclude, list) or any(not isinstance(name, str) for name in exclude):
        raise ValueError("Expected a JSON array of modules to exclude")
    base = subprocess.check_output(["git", "rev-parse", "origin/main"], cwd=author.REPO,
                                   text=True, timeout=30).strip()
    if not queue.current(dict(base=base, ref="origin/main", live=True)):
        raise ValueError("Fetch current origin/main before starting")
    with tempfile.TemporaryDirectory(dir=root.parent) as tmp:
        # The notebook must not contain the reference sources or vice versa.
        ctx = prepare.references(root.parent, base)
        issues = Path(tmp) / "tracker"
        issues.write_bytes(prepare.tracker())
        session.plan(root, ctx, issues, topic, args.contributor, set(exclude), args.max_calls, excerpt,
                     engines=dict(author=args.author, reader=args.reader), pin=args.pin)


def status(root: Path) -> int:
    plan = session.read(root / "plan.json")
    turns = list(root.glob("turn-*/reservation.json"))
    pending = [p.parent.name for p in root.glob("turn-*/reservation.json")
               if not (p.parent / "receipt.json").exists()]
    item = root / "selected.json"
    jobs = root / "jobs"
    print(json.dumps(dict(base=plan["job"]["base"], limit=plan["limit"], design_calls=len(turns),
                          incomplete=pending, stopped=(root / "STOP").exists(),
                          question=session.read(item)["proposal"]["question"] if item.exists() else None,
                          designs=len(list(root.glob("design-*"))), private=True), ensure_ascii=False))
    if pending or (root / "STOP").exists():
        return 3
    book = session.Notebook(root)
    if not jobs.is_dir():
        return 3
    cycle.check_handoff(book, jobs)
    return queue.status(jobs)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("start", "resume", "status"):
        sub = commands.add_parser(command)
        sub.add_argument("workspace", type=Path, help="A new private notebook outside the checkout")
        if command != "status":
            sub.add_argument("--wait-lean", type=interactive.wait_seconds, default=900,
                             metavar="SECONDS")
            sub.add_argument("--prepare-only", action="store_true", help="Stop before proof search")
        if command == "start":
            sub.add_argument("--remit", type=Path, required=True)
            sub.add_argument("--source", type=Path, help="Translate this particular source excerpt")
            sub.add_argument("--exclude", type=Path, help="JSON list of unassigned modules")
            sub.add_argument("--contributor", required=True)
            for part in engine.ROLES:
                sub.add_argument("--" + part, type=engine.valid, default=engine.DEFAULT,
                                 metavar="ENGINE", help="codex or claude/<model id>")
            sub.add_argument("--pin", action="store_true",
                             help="keep this base while main moves, and recheck before any handoff")
            sub.add_argument("--max-calls", type=int, choices=range(13, 33), required=True,
                             metavar="13..32")
    args = parser.parse_args()
    root = args.workspace.resolve()
    if args.command == "status":
        return status(root)
    if args.command == "start":
        with session.locked(root):
            start(root, args)
    return cycle.run(root, args.wait_lean, args.prepare_only)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        print(f"Paused. {exc}", file=sys.stderr)
        raise SystemExit(2)
