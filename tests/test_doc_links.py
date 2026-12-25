"""A link in a markdown page to a line of a Lean file lands on the declaration it names."""

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"\[`([^`]+)`\]\(([\w./-]+\.lean)#L(\d+)\)")
DECLARES = r"\b(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+(?:\S*\.)?"


def test_line_links_land_on_their_declaration():
    pages = subprocess.run(["git", "ls-files", "*.md"], cwd=ROOT, capture_output=True, text=True,
                           check=True).stdout.split()
    off, seen = [], 0
    for page in pages:
        for name, target, line in LINK.findall((ROOT / page).read_text(encoding="utf-8")):
            seen += 1
            source = (ROOT / page).parent / target
            lines = source.read_text(encoding="utf-8").split("\n") if source.exists() else []
            here = lines[int(line) - 1] if int(line) <= len(lines) else ""
            wanted = re.compile(DECLARES + re.escape(name) + r"(?![\w'])")
            if not wanted.search(here):
                now = [i for i, text in enumerate(lines, 1) if wanted.search(text)]
                off.append(f"{page}: {name} is at {target} line {now or 'nowhere'}, not {line}")
    assert seen, "no line links found; has the link format changed?"
    assert not off, "\n".join(off)
