"""Compare shared records with the base. Also runs in the author's offline workspace."""
from __future__ import annotations

import json
from pathlib import Path
import re

SHARED = {
    "MathFinLib/AxiomAudit.lean": r"^#print axioms (\S+)",
    "MathFinLib/Blueprint.lean": r'^attribute \[blueprint "([^"]+)"',
    "MathFinLib.lean": r"^(?:public )?import (\S+)",
    "MathFinLibTest.lean": r"^(?:public )?import (\S+)",
    "MathFinLibExamples.lean": r"^(?:(?:public )?import|\*) (\S+)",
    "docs/references.bib": r"^@\w+\{([^,\s]+)",
    "docs/coverage.md": r"^(#+ .+)$",
}


def preserved(path: str, before: str, after: str, job: dict) -> bool:
    """A local insertion must leave the other records in the same relative order."""
    if path.startswith("benchmarks/"):
        def records(source):
            data = json.loads(source)
            rows = data["theorems"] if isinstance(data, dict) else data
            return [row for row in rows if row["id"] not in job["entries"]]
        try:
            return records(before) == records(after)
        except (KeyError, TypeError, ValueError):
            return False
    pattern = SHARED[path]
    allowed = {"MathFinLib/Blueprint.lean": job["labels"],
               "MathFinLib/AxiomAudit.lean": job["axioms"]}
    owned = set(allowed.get(path, ()))
    new = iter(re.findall(pattern, after, re.M))
    return all(name in new for name in re.findall(pattern, before, re.M) if name not in owned)


APPLICATIONS = "MathFinLibExamples/Applications/"
HEADINGS = ("Main results", "References", "Tags")


def untitled(path: str, source: str) -> str:
    """A new application follows the module doc standard. No reader is paid to say so."""
    doc = re.search(r"/-!(.*?)-/", source, re.S)
    lost = [s for s in HEADINGS if not doc or not re.search(rf"^## {s}[ \t]*$", doc[1], re.M)]
    if not lost:
        return ""
    return (f"Complete the module docstring of {path}. It has no " + ", no ".join(f"`## {s}`" for s in lost)
            + ". Main results lists each public theorem with what it says, References cites a key that "
              "docs/references.bib already has, and Tags gives search terms with MSC and JEL codes.")


def diagnostics(base: Path, root: Path) -> list[str]:
    """Give early feedback. The verifier repeats the check against Git independently."""
    messages = []
    for path in SHARED:
        previous, current = base / path, root / path
        if not previous.is_file():
            continue
        if (not current.is_file() or not preserved(path, previous.read_text(), current.read_text(),
                                                   {"labels": [], "axioms": []})):
            messages.append(f"Check {path}. Base records are missing or reordered. "
                            f"Restore from {previous} and reapply only the intended edits.")
    for path in sorted((root / APPLICATIONS).glob("*.lean")):
        name = APPLICATIONS + path.name
        if not (base / name).exists() and (message := untitled(name, path.read_text())):
            messages.append(message)
    return messages


if __name__ == "__main__":
    # Delivery invokes the trusted copy from the base archive, with no candidate imports.
    import sys

    errors = diagnostics(Path(sys.argv[1]), Path.cwd())
    for error in errors:
        print(error, file=sys.stderr)
    sys.exit(int(bool(errors)))
