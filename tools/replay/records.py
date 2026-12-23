"""Compare shared records with the base. Also runs in the author's offline workspace."""
from __future__ import annotations

from collections import Counter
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


def visible(pattern: str, text: str, strip=None) -> list[str]:
    """The records a pattern finds outside comments. The list in an umbrella's docstring counts too."""
    code = strip(text, keep_columns=True) if strip else text
    return [m[1] for m in re.finditer(pattern, text, re.M)
            if m[0].startswith("*") or code[m.start(1):m.end(1)] == m[1]]


def preserved(path: str, before: str, after: str, job: dict, strip=None) -> bool:
    """A local insertion must leave the other records in the same relative order. With ``strip`` a
    record of a Lean file that was commented out is gone."""
    if path.startswith("benchmarks/"):
        def records(source):
            data = json.loads(source)
            rows = data["theorems"] if isinstance(data, dict) else data
            # A reworded entry keeps its place, its code and its status.
            return [{k: row.get(k) for k in ("id", "domain", "code")}
                    | {"status": row.get("metadata", {}).get("formalization_status")}
                    if row["id"] in job.get("reworded", ()) else row
                    for row in rows if row["id"] not in job["entries"]]
        try:
            return records(before) == records(after)
        except (KeyError, TypeError, ValueError):
            return False
    pattern = SHARED[path]
    allowed = {"MathFinLib/Blueprint.lean": job["labels"],
               "MathFinLib/AxiomAudit.lean": job["axioms"]}
    owned = set(allowed.get(path, ()))
    strip = strip if path.endswith(".lean") else None
    new = iter(visible(pattern, after, strip))
    return all(name in new for name in visible(pattern, before, strip) if name not in owned)


# Commands that run code while Lean compiles, add an axiom or loosen a check. Mathematics needs none
# of them. This tells the author early and cheaply. The guarantee is Axioms.lean, which reads the
# compiled files: their axioms, and whether importing them would run anything.
COMMANDS = re.compile(r"""(?<![\w.'])(?:
    run_(?:cmd|elab|tac|meta) | by_elab | eval_expr | (?:builtin_)?initialize | macro(?:_rules)? | elab(?:_rules)?
  | syntax | binder_predicate | (?:declare|register)_\w+ | d?simproc(?:_decl)? | unsafe | implemented_by | extern
  | csimp | axiom | include_str | meta )(?![\w'])
  | (?<![\w'])(?: Meta | IO | Lean | Elab | Qq | sorryAx | (?:ofR|r)educe(?:Bool|Nat) | trustCompiler )(?![\w'])
  | \#(?:eval|exit|widget|html|check|synth|reduce|help|find|conv|simp|lint|print(?!\ axioms\b))\b!?
  | \+\s*native\b | (?<![\w'])(?:r\#*|[smf]!)"
  | (?:@|\battribute\s*)\[[^\]]*\b(?:(?:builtin_)?init|tactic|(?:term|command)_elab|\w+_parser|(?:app_)?delab
                                     |app_unexpander|positivity|norm_num)\b""", re.X)
# Text that a comment stripper and Lean could read differently, and so could hide a command from it.
HIDDEN = re.compile(r"""«[^»]*(?:--|/-|-/|")[^»]*»|'\\?"'|/-[-!]?/""")
OPTIONS = re.compile(r"set_option\s+(?!linter\.|maxHeartbeats\b|maxRecDepth\b|synthInstance\.|simprocs\b"
                     r"|autoImplicit\s+false\b)(\S+)")
PIN = re.compile(r"/--\s+info:\s+'(\S+)'\s+(?:depends\s+on\s+axioms:\s+\[([^\]]*)\]|does\s+not\s+depend\s+on\s+any\s+"
                 r"axioms)\s*-/\s*#guard_msgs(?:\s+\(whitespace\s+:=\s+lax\))?\s+in\s+#print\s+axioms\s+(\S+)")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def commands(path: str, before: str, after: str, strip) -> str:
    """What a contribution adds that no contribution may. ``strip`` removes comments, keeping lines."""
    old, code = set(strip(before).splitlines()), strip(after)
    lines, found = code.splitlines(), []
    for m in (*COMMANDS.finditer(code), *OPTIONS.finditer(code)):
        first, last = code.count("\n", 0, m.start()), code.count("\n", 0, m.end())
        if any(line not in old for line in lines[first:last + 1]):
            found.append((first + 1, " ".join(m[0].split())))
    known = {m[0] for m in HIDDEN.finditer(before)}
    found += [(after.count("\n", 0, m.start()) + 1, m[0]) for m in HIDDEN.finditer(after) if m[0] not in known]
    found = [f"line {n}: {text[:80]}" for n, text in sorted(found)]
    if not found:
        return ""
    return (f"Remove these from {path}. A contribution may not run code while it compiles, add an axiom, "
            "change such an option or use a quoted name or an interpolated string. " + "; ".join(found[:8]))


def loosened(before: str, after: str, strip) -> list[str]:
    """Axiom pins that are gone, or that now allow more than the three standard axioms."""
    def sound(text):
        code = strip(text, keep_columns=True)
        return Counter(m[1] for m in PIN.finditer(text) if m[1] == m[3] == code[m.start(3):m.end(3)] and
                       {a.strip() for a in (m[2] or "").split(",") if a.strip()} <= STANDARD)

    def loose(text):
        return Counter(visible(r"^#print axioms (\S+)", text, strip)) - sound(text)

    return sorted((loose(after) - loose(before)) | (sound(before) - sound(after)))


# CLAUDE.md's house-style list, as far as text can show it. Hints for the author, never a refusal.
STYLE = (
    (re.compile(r"\bhave\s+\w+\s*:\s*∀(?:(?!:=|\n\s*\n)[\s\S]){1,600}:=\s*by\s+intros?\b"),
     "bind the variables in the `have` signature, not with `intro`"),
    (re.compile(r"\bhave\s+(\w+)\s*:=(?!\s*by\b)(?:(?!\n\s*(?:have|obtain|rw|simp|exact|refine|·))[\s\S]){1,400}?"
                r"\n\s*simpa\b[^\n]*(?:\n[^\n]*)?\busing\s+\1[ \t]*(?=\n|$)"),
     "fold the `have` into `simpa … using e`"),
    (re.compile(r":=\s*by\s+exact\b"), "write the proof term without `by exact`"),
    (re.compile(r"\bfun\b[^\n↦]*=>"), "write `↦`, not `=>`"),
)


def style(before: str, after: str, strip) -> list[str]:
    """Places in new or edited proofs that a reader would send back for house style."""
    old, code = strip(before), strip(after)
    return [f"line {code.count(chr(10), 0, m.start()) + 1}: {advice}"
            for pattern, advice in STYLE for m in pattern.finditer(code) if m[0] not in old]


LIMBS = ("Models", "Risk", "Choice", "Insurance", "Markets")
IMPORT = re.compile(r"^(?:public )?import (MathFinLib\.\S+)", re.M)


def placement(path: str, before: str, after: str) -> list[str]:
    """What an edited library module leaves for a reader to find: a borrowed lemma, a missing section."""
    parts, advice = path.removesuffix(".lean").split("/"), []
    if parts[0] != "MathFinLib" or len(parts) < 3 or not before:
        return []
    families = {tuple(m.split(".")[1:3]) for m in IMPORT.findall(before)} | {tuple(parts[1:3])}
    borrowed = [m for m in dict.fromkeys(IMPORT.findall(after))
                if parts[1] in LIMBS and m.split(".")[1] == parts[1] and tuple(m.split(".")[1:3]) not in families]
    if borrowed:
        advice.append(f"now imports {', '.join(borrowed)} from other subjects. If what you take from one of them says "
                      "nothing about its subject, move it unchanged to the module that owns the concept, for "
                      "example under MathFinLib/Probability, and import that one in both places")
    doc = re.search(r"/-!(.*?)-/", after, re.S)
    lost = [s for s in ("References", "Tags") if not doc or not re.search(rf"^## {s}[ \t]*$", doc[1], re.M)]
    if lost:
        advice.append("has no " + " and no ".join(f"`## {s}`" for s in lost) + " in its module docstring. You are "
                      "editing it, so complete it with keys that docs/references.bib already has")
    return advice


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
