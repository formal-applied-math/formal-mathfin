"""The headline results shared by the site and the public application check."""

import tomllib
from pathlib import Path

LANDMARKS = Path("docs/landmarks.toml")
LANDMARK_KEYS = ("decl", "title", "summary", "scope")


def load_landmarks(path: Path = LANDMARKS, *, required: bool = False) -> list[dict]:
    """The curated landmark list; a malformed entry is an error, never a silently dropped card."""
    entries = (tomllib.loads(path.read_text(encoding="utf-8")).get("landmark", [])
               if path.exists() else [])
    if required and not entries:
        raise ValueError(f"{path}: expected at least one headline result")
    seen: set[str] = set()
    for i, e in enumerate(entries):
        where = f"{path} landmark #{i + 1} ({e.get('decl', '?')})"
        for k in LANDMARK_KEYS:
            if not isinstance(e.get(k), str) or not e[k].strip():
                raise ValueError(f"{where}: missing or empty string key `{k}`")
        also = e.get("also", [])
        if not isinstance(also, list) or not all(isinstance(a, str) and a for a in also):
            raise ValueError(f"{where}: `also` must be a list of declaration names")
        if extra := set(e) - set(LANDMARK_KEYS) - {"also"}:
            raise ValueError(f"{where}: unknown keys {sorted(extra)}")
        if e["decl"] in seen:
            raise ValueError(f"{where}: duplicate decl")
        seen.add(e["decl"])
    return entries
