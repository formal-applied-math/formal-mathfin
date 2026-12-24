"""What the text of a contribution may not do to the library's shared files, and advice on its style.

The verifier applies these rules to the finished change. The agent runs the same file in its workspace beforehand, as
``python3 -I -B TOOLS/records.py``, where it also runs the source checks of the base's own test suite.
"""
from __future__ import annotations

from collections import Counter
import json
import os
from pathlib import Path
import re
import runpy
import sys

# CLAUDE.md, Contributor attribution. The history-based test cannot see a new, uncommitted file.
MAINTAINER = "Raphael Coelho"
FRONTIER = "docs/blueprint_frontier.toml"
# The verifier writes these from the sources, the agent never. Each registry entry carries the corpus counts.
DERIVED = re.compile(r"verification_ledger\.json|MathFinLib/AxiomAuditGen\.lean|docs/blueprint(?:\.md|_nodes\.json)"
                     r"|docs/taxonomy\.toml|(?:Palomar/\w+/)?formalization\.yaml")
# The bibliography is closed. Without a network, an agent can only write a new entry from memory.
SOURCE = re.compile(r"MathFinLib(?:Test|Examples)?(?:/\w+)*\.lean|benchmarks/\w+\.json|README\.md|docs/[\w-]+\.md|"
                    + re.escape(FRONTIER))
LETTERS = ("REPORT.md", "PULL.md")
OWN = {".git", ".lake", *LETTERS, "scratch"}  # in the agent's checkout, not in the change
CACHES = {"__pycache__", ".pytest_cache"}
SHARED = {
    "MathFinLib/AxiomAudit.lean": r"^#print axioms (\S+)",
    "MathFinLib/Blueprint.lean": r'^attribute \[blueprint "([^"]+)"',
    "MathFinLib.lean": r"^(?:public )?import (\S+)",
    "MathFinLibTest.lean": r"^(?:public )?import (\S+)",
    "MathFinLibExamples.lean": r"^(?:(?:public )?import|\*) (\S+)",
    "docs/references.bib": r"^@\w+\{([^,\s]+)",
    "docs/coverage.md": r"^(#+ .+)$",
}


def derived(path: str) -> bool:
    return bool(DERIVED.fullmatch(path))


def foreign(files: list[str]) -> str:
    if not (closed := [p for p in files if derived(p) or not SOURCE.fullmatch(p)]):
        return ""
    return ("No contribution changes these files. Put them back as they are on the base, or delete them if you added "
            "them: " + ", ".join(closed))


def credit(path: str, before: str | None, after: str) -> str:
    """A new file names the maintainer on both header lines. An edited one keeps its lines and may gain that name."""
    def lines(text):
        header = text.partition("-/")[0] if text.lstrip().startswith("/-") else ""
        return re.findall(r"^(?:Copyright \(c\)|Authors?:).*", header, re.M)

    old, new = lines(before or ""), lines(after)
    if before is None:
        sound = (len(new) == 2 and new[1] == "Authors: " + MAINTAINER and re.fullmatch(
            rf"Copyright \(c\) [0-9]{{4}} {re.escape(MAINTAINER)}\. All rights reserved\.", new[0]))
        return "" if sound else (f"Name {MAINTAINER} on both header lines of {path}. Do not copy the credit of a "
                                 "neighbour.")
    if path == "MathFinLib.lean" and not old and not new:
        return ""  # it only imports, and names no author
    if len(old) != 2 or not re.match(r"Authors: *\S", old[1]):
        return f"The credit of {path} is unclear on the base. The maintainer has to settle it first."
    if MAINTAINER not in [name.strip() for name in old[1].removeprefix("Authors:").split(",")]:
        old[1] += ", " + MAINTAINER
    return "" if new == old else f"Keep the copyright line of {path} as it is, with this line below it: {old[1]}"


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
               "MathFinLib/AxiomAudit.lean": job["results"]}
    owned = set(allowed.get(path, ()))
    strip = strip if path.endswith(".lean") else None
    new = iter(visible(pattern, after, strip))
    return all(name in new for name in visible(pattern, before, strip) if name not in owned)


# Commands that run code while Lean compiles, add an axiom or loosen a check. Mathematics needs none
# of them. This reads text, so it is no proof of absence. The axiom audit in the pull request's build
# reads the compiled library, and a person reads the change before it is merged.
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


# CLAUDE.md's house-style list, as far as text can show it. Hints for the agent, never a refusal.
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


def shared(base: Path, root: Path) -> list[str]:
    """Records of the base that the change lost or reordered, and new applications without their sections."""
    messages = []
    for path in SHARED:
        before, after = base / path, root / path
        if before.is_file() and not (after.is_file() and preserved(path, before.read_text(), after.read_text(),
                                                                   {"labels": [], "results": []})):
            messages.append(f"Check {path}. Base records are missing or reordered. Restore from {before} and reapply "
                            "only the intended edits.")
    for path in sorted((root / APPLICATIONS).glob("*.lean")):
        name = APPLICATIONS + path.name
        if not (base / name).exists() and (message := untitled(name, path.read_text())):
            messages.append(message)
    return messages


def changed(base: Path, root: Path) -> list[str]:
    """The files that differ from the base, without the agent's own notes and the generated files."""
    def files(tree):
        found = {}
        for folder, names, plain in os.walk(tree):  # it follows no link
            top = Path(folder) == tree
            names[:] = [n for n in names if n not in CACHES and not (top and n in OWN)]
            found |= {(Path(folder) / n).relative_to(tree).as_posix(): Path(folder) / n for n in plain
                      if not (top and n in OWN)}
        return found

    old, new = files(base), files(root)
    return [p for p in sorted(old.keys() | new.keys()) if not derived(p) and (
        p not in old or p not in new or old[p].read_bytes() != new[p].read_bytes())]


def too_long(before: str, after: str) -> list[int]:
    """New lines on which Lean's linter will warn. The verifier refuses each, and finds them only after a build."""
    if "linter.style.longLine false" in after:
        return []
    old = set(before.splitlines())
    return [n for n, line in enumerate(after.splitlines(), 1) if len(line) > 100 and "http" not in line
            and line not in old]


def files_of(base: Path, root: Path) -> list[str]:
    """What the verifier would say about the files as such: whose they are, who wrote them and how wide they are."""
    paths = changed(base, root)
    messages = [m] if (m := foreign(paths)) else []
    for path in (p for p in paths if p.endswith(".lean") and SOURCE.fullmatch(p) and (root / p).is_file()):
        before, after = (base / path).read_text() if (base / path).is_file() else None, (root / path).read_text()
        if message := credit(path, before, after):
            messages.append(message)
        if wide := too_long(before or "", after):
            messages.append(f"{path} has lines of more than 100 characters: {', '.join(map(str, wide))}")
    return messages


def lean_texts(tree: Path) -> dict[str, str]:
    """Every Lean file and every corpus snippet of a checkout."""
    found = {str(p.relative_to(tree)): p.read_text() for p in tree.glob("MathFin*/**/*.lean")}
    for path in sorted((tree / "benchmarks").glob("*.json")):
        data = json.loads(path.read_text())
        for row in data["theorems"] if isinstance(data, dict) else data:
            found[f"entry {row['id']}"] = row["code"]["lean"]
    return found


DECLARED = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure)\s+([^\s:({\[]+)", re.M)
RECORDED = re.compile(r"MathFinLib/(?:Blueprint|AxiomAudit(?:Gen)?)\.lean")  # they name a result and do not use it


def unused(old: dict[str, str], new: dict[str, str], strip) -> list[str]:
    """New public names that no other line mentions. The verifier asks the compiled library, which takes a build."""
    code = {p: text if text == old.get(p) else strip(text) for p, text in new.items()}
    known = {n for p, text in old.items() if p.startswith("MathFinLib/") for n in DECLARED.findall(text)}
    words = Counter(re.findall(r"[^\W\d][\w'!?]*", "\n".join(t for p, t in code.items() if not RECORDED.fullmatch(p))))
    tagged = code.get("MathFinLib/Blueprint.lean", "")
    return [f"{p}: nothing seems to use {n}. A public declaration without a user is refused. Remove it, use it, or make "
            "it private if its statement has something of the library in it" for p, text in code.items()
            if p.startswith("MathFinLib/") and text != old.get(p) and not RECORDED.fullmatch(p)
            for n in DECLARED.findall(text) if n not in known and words[last := n.rpartition(".")[2]] < 2
            and not re.search(rf"^\s+\S*\b{re.escape(last)}$", tagged, re.M)]


def contents(base: Path, root: Path, strip) -> tuple[list[str], list[str]]:
    """What the added Lean text may not hold, and advice on the rest."""
    old, new = lean_texts(base), lean_texts(root)
    edited = [(name, old.get(name, ""), text) for name, text in new.items() if text != old.get(name)]
    return ([m for name, before, after in edited if (m := commands(name, before, after, strip))],
            unused(old, new, strip) + [f"{name} {m}" for name, before, after in edited
                                       for m in (*placement(name, before, after), *style(before, after, strip))])


TESTS = {"test_ratchet.py": ("test_source_metrics_do_not_rise",),
         "test_values.py": ("test_benchmark_citations_resolve", "test_mathfin_sources_free_of_forbidden_text",
                            "test_module_docstrings_follow_the_doc_standard")}


def tests(base: Path) -> list[str]:
    """The base's own source tests, which read the agent's files in the current folder as data."""
    failed = []
    for filename, names in TESTS.items():
        suite = runpy.run_path(str(base / "tests" / filename))
        for name in names:
            try:
                suite[name]()
            except AssertionError as e:
                failed.append(f"{name} failed\n{str(e)[:2200]}")
    return failed


def outdated(tree: Path) -> int:
    """Entries whose inputs changed, by the base's own ledger code. Reads the agent's files as data."""
    from tools.verify import ledger
    ledger.REPO, ledger.BENCH_DIR, ledger.LEDGER_PATH = tree, tree / "benchmarks", tree / "verification_ledger.json"
    _, stale, missing = ledger.classify(ledger.InputHasher(), ledger.load_ledger())
    return len(stale) + len(missing)


def main() -> int:
    base, root = Path(__file__).resolve().parent / "original", Path.cwd()
    if not sys.flags.isolated or not base.is_dir():
        sys.exit("Run this as `python3 -I -B` in the agent's workspace, so that no file of the change is imported")
    sys.path.insert(0, str(base))
    from tools.verify.mathfinlib_index import strip_comments
    try:
        refused, advice = contents(base, root, strip_comments)
        refused = [*files_of(base, root), *shared(base, root), *tests(base), *refused]
        print(f"{outdated(root)} corpus entries need a new check after this change.")
    except (OSError, ValueError, KeyError) as e:
        sys.exit(f"A file of the change does not load. {type(e).__name__}: {e}")
    print("\n".join(refused))
    if advice:
        print("What a reader would send back. Follow it where it fits.", *advice[:20], sep="\n")
    if refused:
        print("Repair the source or the example. Do not edit tests, allowlists or thresholds.")
    return int(bool(refused))


if __name__ == "__main__":
    sys.exit(main())
