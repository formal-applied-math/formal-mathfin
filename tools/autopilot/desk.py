"""The runner's private folder: settings, one record per investigation, limits and housekeeping."""
from __future__ import annotations

from contextlib import contextmanager
import fcntl
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from tools.discovery import agenda
from tools.replay import author, engine, interactive, prepare, queue
from tools.verify import layers

DEFAULTS = dict(author=engine.DEFAULT, reader=engine.DEFAULT, calls=32, weekly_calls=96,
                weekly_usd=50, free_gb=10, wait_lean=6 * 3600, standing=True)
WEEK = 7 * 24 * 3600
# One main's image with its compressed layers. Docker has reported up to 29 GB for one.
IMAGE_GB = 30
# Below this no step starts. A full disk would break a check and look like a failed proof.
LOW_GB = 4
# Charged for a call whose cost nobody reported, because it was cut off or lost. The dearest reported
# call of the trials cost 1.08.
UNKNOWN_USD = 2
# An ending that says something about the machine or the provider, and nothing about the mathematics.
# One upgrade leaves one stale investigation. Three in a row mean that something here keeps changing.
FAULTS = {"interrupted", "stuck", "stale"}
NAME = re.compile(r"[a-z][a-z0-9-]{0,59}")
AREAS = {
    "Choice": "portfolio choice, utility and performance",
    "Insurance": "insurance premiums, reserves and ruin",
    "Markets": "market microstructure, execution and automated market makers",
    "Models": "pricing models for equities, rates, credit and volatility",
    "Pricing": "the pricing functional, arbitrage, numeraires and hedging",
    "Probability": "the martingale and Brownian tools the finance results rest on",
    "Risk": "risk measures, aggregation and credit risk",
}
REMIT = """Identify a consequential new result about {topic} that would improve this library.
Work in the {area} layer. Find where an assumption has economic bite, a model fails or two existing
pieces can do more together. Prefer a theorem whose proof a financial mathematician would care to read.
Demand an observable consequence that separates it from a tempting weaker version. Decline a
repackaging, a counting exercise or a routine algebraic corollary. Distinguish a new library
contribution from a new discovery for the field.
"""


def settings(home: Path) -> dict:
    if not home.is_absolute() or home.resolve().is_relative_to(author.REPO):
        raise ValueError("Use a private folder outside the checkout")
    given = json.loads((home / "config.json").read_text())
    if unknown := set(given) - set(DEFAULTS) - {"contributor"}:
        raise ValueError("Unknown settings: " + ", ".join(sorted(unknown)))
    cfg = DEFAULTS | given
    if not isinstance(cfg.get("contributor"), str) or not cfg["contributor"].strip():
        raise ValueError("Name the contributor for new files")
    for role in engine.ROLES:
        engine.valid(cfg[role])
    numbers = ("calls", "weekly_calls", "free_gb", "wait_lean")
    if any(type(cfg[k]) is not int or cfg[k] < 0 for k in numbers) or not 13 <= cfg["calls"] <= 32:
        raise ValueError("Use whole numbers, and 13 to 32 calls for one investigation")
    if type(cfg["weekly_usd"]) not in (int, float) or cfg["weekly_usd"] <= 0:
        raise ValueError("Set a weekly spending limit")
    if cfg["wait_lean"] > interactive.MAX_WAIT or type(cfg["standing"]) is not bool:
        raise ValueError("Wait at most 12 hours for Lean, and set standing to true or false")
    return cfg


@contextmanager
def locked(home: Path):
    """One runner at a time. A second one leaves at once."""
    for name in ("inbox", "records", "work", "outbox"):
        (home / name).mkdir(mode=0o700, exist_ok=True)
    with (home / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def records(home: Path) -> dict[str, dict]:
    return {p.stem: json.loads(p.read_text()) for p in sorted((home / "records").glob("*.json"))}


def save(home: Path, name: str, record: dict, **changes) -> None:
    record.update(changes)
    queue.write(home / "records" / f"{name}.json",
                (json.dumps(record, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode())


def loads(path: Path) -> dict:
    """A record, or nothing if it was cut while being written."""
    try:
        data = json.loads(path.read_text())
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def begun(data: dict) -> bool:
    """A provider can refuse a call at the door, or cut it off after it has worked and cost money."""
    return bool(data.get("commands") or data.get("cost_usd"))


def refusals(book: Path) -> list[Path]:
    return [*book.glob("refused-*/refusal.json"), *book.glob("jobs/investigation/refused-*/refusal.json"),
            *book.glob("jobs/investigation/*/refused-*.json")]


def paid(book: Path) -> list[tuple[float, float]]:
    """When each model call of an investigation was made and what it cost, from the evidence itself.
    A lost call, a damaged receipt and a call cut off without a bill count too."""
    job = book / "jobs/investigation"
    receipts = [*book.glob("turn-*/receipt.json"), *job.glob("*/*receipt.json")]
    lost = [p for p in book.glob("turn-*/reservation.json") if not (p.parent / "receipt.json").exists()]
    state = loads(job / "state.json")
    missing = (state.get("calls") or 0) - sum(p.is_relative_to(job) for p in receipts)
    lost += [job / "state.json"] * max(0, missing)
    rows = [(p, loads(p) or {"cost_usd": None}) for p in receipts]
    rows += [(p, {"cost_usd": None}) for p in lost]
    rows += [(p, data) for p in refusals(book) if begun(data := loads(p))]
    # Codex leaves the key out, because it never reports a cost.
    return [(p.stat().st_mtime, UNKNOWN_USD if data.get("cost_usd", 0) is None else data.get("cost_usd", 0))
            for p, data in rows]


def spending(home: Path, now: float) -> dict:
    """Count the calls themselves, so a lost summary cannot hide one."""
    recent = [usd for name in records(home) for when, usd in paid(home / "work" / name) if when >= now - WEEK]
    return dict(calls=len(recent), usd=round(sum(recent), 2))


def obstacle(home: Path, cfg: dict, now: float) -> str | None:
    """Why no new investigation may start now. An open one always continues inside its own limit."""
    if (home / "DRAIN").exists():
        return "asked to finish what is open and start nothing new"
    used, free = spending(home, now), shutil.disk_usage(home).free // 10 ** 9
    if used["calls"] + cfg["calls"] > cfg["weekly_calls"]:
        return f"{used['calls']} of {cfg['weekly_calls']} weekly calls are used"
    if used["usd"] >= cfg["weekly_usd"]:
        return f"${used['usd']} of ${cfg['weekly_usd']} is spent this week"
    if free < cfg["free_gb"]:
        return f"only {free} GB of disk is free, and the limit is {cfg['free_gb']} GB"
    return None


def fault_run(home: Path) -> list[str]:
    """Three machine faults in a row, not yet acknowledged, stop the runner until someone looks."""
    done = sorted(((r["closed"], n, r) for n, r in records(home).items() if r["stage"] == "closed"),
                  key=lambda v: v[:2])[-3:]
    if len(done) == 3 and all(r["outcome"] in FAULTS and not r.get("seen") for _, _, r in done):
        return [n for _, n, _ in done]
    return []


def inquiry(folder: Path) -> str:
    """A fingerprint of a request, to tell a finished one from a new one under the same name."""
    parts = [folder / n for n in ("remit.txt", "source.txt", "exclude.json")]
    return author.sha(b"\0".join(p.read_bytes() if p.is_file() else b"" for p in parts))


def reused(home: Path) -> list[str]:
    """Requests that changed after their name was used. They would otherwise wait for ever unseen."""
    return [n for n, r in records(home).items() if r.get("inquiry") and (home / "inbox" / n / "remit.txt").is_file()
            and r["inquiry"] != inquiry(home / "inbox" / n) and not (home / "inbox" / n / "problem.txt").exists()]


def waiting(home: Path) -> list[Path]:
    """Requests in name order. One that was set aside stays out until its problem.txt is removed."""
    known = set(records(home))
    return [p for p in sorted((home / "inbox").iterdir()) if p.is_dir() and p.name not in known
            and (p / "remit.txt").is_file() and not (p / "problem.txt").exists()]


def request(folder: Path) -> tuple[str, str, list[str]]:
    if not NAME.fullmatch(folder.name) or folder.name == "jobs":
        raise ValueError("Name the folder in lower case, digits and hyphens, starting with a letter")
    topic = (folder / "remit.txt").read_text()
    source, exclude = folder / "source.txt", folder / "exclude.json"
    text = source.read_text() if source.is_file() else ""
    names = json.loads(exclude.read_text()) if exclude.is_file() else []
    if not topic.strip() or (source.is_file() and not 30 <= len(text.strip()) <= 30000):
        raise ValueError("Give a remit, and a source of 30 to 30000 characters if there is one")
    if not isinstance(names, list) or any(not isinstance(n, str) for n in names):
        raise ValueError("exclude.json must be a list of module names")
    return topic, text, names


def next_area(home: Path, base: str, index: Path) -> tuple[str, list[str]] | None:
    """The area rested longest that still has three modules no earlier standing question used."""
    past = records(home).values()
    used = {r["module"] for r in past if r.get("module")}
    options = {o["module"] for o in agenda.inventory(base, index, used)["options"]}
    last = {area: max((r["opened"] for r in past if r.get("area") == area), default=0) for area in AREAS}
    for area in sorted(AREAS, key=lambda a: (last[a], a)):
        inside = {m for m in options if layers.layer(m) == area}
        if len(inside) >= 3:
            return area, sorted((options - inside) | used)
    return None


def fetch() -> str:
    subprocess.run(["git", "fetch", "--quiet", "origin", "main"], cwd=author.REPO, check=True, timeout=300)
    return subprocess.check_output(["git", "rev-parse", "origin/main"], cwd=author.REPO, text=True,
                                   timeout=30).strip()


def has_image(image: str) -> bool:
    """Docker's own answer. A daemon that is down says nothing about the image."""
    done = subprocess.run(["docker", "image", "inspect", image], capture_output=True, text=True, timeout=60)
    if done.returncode and "no such image" not in (done.stderr or "").lower():
        raise RuntimeError(f"Docker does not answer. {(done.stderr or '').strip()[:200]}")
    return done.returncode == 0


def references(home: Path, base: str) -> Path:
    """Remember which images the runner itself pulled. It may delete those later and no others."""
    image = f"ghcr.io/formal-applied-math/mathfinlib-verify:{base}"
    keep, free = settings(home)["free_gb"], shutil.disk_usage(home).free // 10 ** 9
    if free < LOW_GB:
        raise RuntimeError(f"Only {free} GB of disk is free")
    if not has_image(image) and free - IMAGE_GB < keep:
        raise RuntimeError(f"Main's image needs {IMAGE_GB} GB, and {free} GB of disk is free with {keep} GB to "
                           "keep. Remove old images with `docker image rm`")
    ours = home / "images.json"
    pulled = json.loads(ours.read_text()) if ours.exists() else []
    if image not in pulled and not has_image(image):
        queue.write(ours, (json.dumps([*pulled, image], indent=2) + "\n").encode())
    context = prepare.references(home / "work", base)
    if not has_image(image):
        subprocess.run(["docker", "pull", "--quiet", image], check=True, timeout=2 * 3600)
    return context


def consistent(base: str, tracker: Path) -> bool:
    """A base that already fails the blueprint and issues check would fail every submission on it."""
    with tempfile.TemporaryDirectory() as tmp:
        tree = Path(tmp) / "base"
        author.snapshot(base, tree)
        checked = subprocess.run([sys.executable, "-B", "-m", "tools.verify.blueprint_issues", "check",
                                  "--branch", "--issues", tracker], cwd=tree, capture_output=True, timeout=300)
    return checked.returncode == 0


def slim(book: Path) -> None:
    """Drop a closed investigation's copies of the repository. Its base and patches rebuild them.
    A turn that was lost or cut off left no patch, so its folder is the only copy and stays."""
    saved = ("source.patch", "candidate.patch", "proof.lean")
    for path in (*book.glob("jobs/investigation/*/src"), *book.glob("jobs/investigation/*/compiler/original")):
        if (path.is_dir() and not path.is_symlink()
                and (path.name == "original" or any((path.parent / n).is_file() for n in saved))):
            shutil.rmtree(path)


def tidy(home: Path, base: str = "") -> None:
    """Drop sources and images that no open investigation needs. Records and indexes stay. So does what
    belongs to ``base``, the newest main, or a wait of days would download it again at every tick."""
    past = records(home)
    live = [r for r in past.values() if r["stage"] != "closed"]
    needed = {b for r in live for b in (r.get("base"), r.get("head")) if b}
    # A finished proof is checked on the newest main alone, so two images never have to fit.
    images = {r.get("head") or r["base"] for r in live}
    if base and shutil.disk_usage(home).free // 10 ** 9 >= settings(home)["free_gb"]:
        images.add(base)
        if (home / "work" / base / "decl-index.json").is_file():
            needed.add(base)
    for path in (home / "work").iterdir():
        if re.fullmatch(r"[0-9a-f]{40}", path.name) and path.name not in needed:
            (home / "indexes").mkdir(mode=0o700, exist_ok=True)
            if (path / "decl-index.json").is_file():
                (path / "decl-index.json").replace(home / "indexes" / f"{path.name}.json")
            shutil.rmtree(path)
        elif path.name.startswith("tmp") and path.name not in past and path.is_dir():
            shutil.rmtree(path)  # Left by a tick that was cut off. The home lock is ours.
    ours = home / "images.json"
    if ours.exists():
        kept = []
        for image in json.loads(ours.read_text()):
            # Docker refuses to remove an image that a container still uses. Try again next time.
            if image.rsplit(":", 1)[1] in images or (has_image(image) and subprocess.run(
                    ["docker", "image", "rm", image], capture_output=True, timeout=300).returncode):
                kept.append(image)
        queue.write(ours, (json.dumps(kept, indent=2) + "\n").encode())
