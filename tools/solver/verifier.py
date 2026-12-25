"""What no contribution may do, and what every one must show. Each rule reads files and refuses with a reason.

``gates.py`` runs them around the build. No script of the contribution runs on this machine.
"""
from __future__ import annotations

from collections import Counter
from contextlib import contextmanager
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from tools.verify.decl_diff import diff
from tools.verify.decl_index import DeclIndex
from tools.verify.downstream import PROVENANCE
from tools.verify.library import imports, module_name
from tools.verify.mathfinlib_index import cited_constants, declaration_index, strip_comments
from tools.verify.trunk_reach import Reach
from .records import APPLICATIONS, SHARED, commands, credit, foreign, loosened, preserved, untitled

CLIENTS = {APPLICATIONS: "MathFinLibExamples.lean", "MathFinLibTest/": "MathFinLibTest.lean"}
LEDGERS = ("MathFinLib.Blueprint", "MathFinLib.AxiomAudit")  # modules a result is recorded in, not proved in
PULL = 10**9  # the number of the pull request that does not exist yet


class Rejected(ValueError):
    """The contribution failed a check. The reason and the log go back to the agent."""


def equipped() -> None:
    """Refuse to start under a Python that cannot run the last gate. The agent has no answer to that refusal."""
    if importlib.util.find_spec("pytest") is None:
        raise RuntimeError(f"Verifier unavailable: {sys.executable} has no pytest")


def scope(files: list[str]) -> list[str]:
    """The modules a contribution touches, if every file is one a contribution may change."""
    if message := foreign(files):
        raise Rejected(message)
    if not any(p.startswith(tuple(CLIENTS)) for p in files):
        raise Rejected(f"Missing a public use in {APPLICATIONS}")
    modules = [module_name(Path(p)) for p in files if p.endswith(".lean")]
    if not any(m.startswith("MathFinLib.") and m not in LEDGERS for m in modules):
        raise Rejected("Missing a library theorem")
    return modules


def snippets(text: str) -> dict[str, str]:
    data = json.loads(text)
    return {row["id"]: row["code"]["lean"] for row in (data["theorems"] if isinstance(data, dict) else data)}


def protect(tree: Path, files: list[str], job: dict) -> None:
    """What the text of the change may not do, compared with the base in ``tree``'s history."""
    def base(path):
        done = subprocess.run(["git", "show", f"HEAD:{path}"], cwd=tree, capture_output=True, timeout=30)
        return done.stdout.decode() if done.returncode == 0 else None

    texts = {path: (base(path), (tree / path).read_text()) for path in files}
    if damaged := [p for p, (before, after) in texts.items() if before is not None
                   and (p in SHARED or p.startswith("benchmarks/"))
                   and not preserved(p, before, after, job, strip_comments)]:
        raise Rejected("Records that are not yours are missing, reordered or altered in " + ", ".join(damaged)
                       + ". Restore these files from the base and make only your own edits again.")
    for path, (before, after) in texts.items():
        if path.endswith(".lean"):
            if message := credit(path, before, after):
                raise Rejected(message)
            if before is None and path.startswith(APPLICATIONS) and (message := untitled(path, after)):
                raise Rejected(message)
            if message := commands(path, before or "", after, strip_comments):
                raise Rejected(message)
            if path == "MathFinLib/AxiomAudit.lean" and (names := loosened(before or "", after, strip_comments)):
                raise Rejected("Restore these axiom pins. Each allows the three standard axioms and no other: "
                               + ", ".join(names))
        elif path.startswith("benchmarks/"):
            old = snippets(before) if before is not None else {}
            for entry, text in snippets(after).items():
                if text != old.get(entry) and (
                        message := commands(f"entry {entry}", old.get(entry, ""), text, strip_comments)):
                    raise Rejected(message)


def check_warnings(changes: str, log: str) -> None:
    """Lean's warnings on lines of the contribution. Those of the base are not its fault."""
    path, added = None, {}
    for line in changes.splitlines():
        if line.startswith("+++ b/"):
            path = line[6:]
        elif path and (hunk := re.match(r"@@ -\S+ \+(\d+)(?:,(\d+))? @@", line)):
            start = int(hunk[1])
            added.setdefault(path, []).append(range(start, start + int(hunk[2] or "1")))
    found = [line for line in log.splitlines()
             if (m := re.match(r"(?:/app/|/trial/)?([^:]+\.lean):(\d+):\d+: warning(?:\([^)]*\))?:", line))
             and any(int(m[2]) in block for block in added.get(m[1], ()))]
    if found:
        raise Rejected("Resolve Lean warnings on changed lines:\n" + "\n".join(found[:12]))


def check_use(tree: Path, files: list[str], job: dict, known: set[str]) -> list[set[str]]:
    """What the public clients and the full entries cite. Each side cites a result, or else something new, and then
    ``check_reach`` settles it on the compiled index."""
    cwd = Path.cwd()
    try:  # the textual index reads the current folder, and remembers it
        os.chdir(tree)
        declaration_index.cache_clear()
        index = declaration_index()
    finally:
        declaration_index.cache_clear()
        os.chdir(cwd)
    clients, corpus = set(), set()
    for folder, aggregate in CLIENTS.items():
        listed = imports(strip_comments((tree / aggregate).read_text()))
        for path in (p for p in files if p.startswith(folder)):
            code = strip_comments((tree / path).read_text())
            if module_name(path) in listed and {"MathFinLib"} <= set(imports(code)) <= {"MathFinLib", PROVENANCE}:
                clients |= cited_constants(code, index)
    for path in (tree / "benchmarks").glob("*.json"):
        data = json.loads(path.read_text())
        for entry in data["theorems"] if isinstance(data, dict) else data:
            if entry["id"] in job["entries"] and entry["metadata"]["formalization_status"] == "full":
                corpus |= cited_constants(entry["code"]["lean"], index)
    for side, name in ((clients, "public client that its aggregate module lists"), (corpus, "`full` corpus entry")):
        if not side & set(job["results"]) and side <= known:
            raise Rejected(f"No {name} uses {', '.join(job['results'])}")
    return [clients, corpus]


def check_api(base: Path, candidate: Path, results: set[str], cited: set[str]) -> None:
    """Existing statements stay as they are. A new public declaration needs a user."""
    new = DeclIndex.load(candidate)
    added, removed, renamed, changed = diff(DeclIndex.load(base), new)
    # A private lemma made public is an addition. A public one renamed is a change to its callers.
    added = added + [n for o, n in renamed if o.private]
    moved = {d.name for d in removed if not d.private} | {n.name for _, n in changed if not n.private}
    moved.update(d.name for o, n in renamed if not o.private for d in (o, n))
    if moved - results:
        raise Rejected(f"Changed existing public declarations: {sorted(moved - results)}")
    names = {d.name for d in added if not d.private}
    users = new.used_by
    # A structure's fields come with the structure.
    if idle := sorted(n for n in names - results - cited if n.rpartition(".")[0] not in names
                      and not users.get(n, frozenset()) - {n}):
        raise Rejected(f"Nothing uses these new public declarations: {idle}. Remove them, or use them in the corpus entry or the "
                       "application. A helper of its own file is private, unless it speaks of Mathlib's objects alone")


def check_reach(base: Path, candidate: Path, results: set[str], sides: list[set[str]]) -> None:
    """A use may go through a new declaration, such as a corollary, whose proof uses the result."""
    old, new = DeclIndex.load(base).decls, DeclIndex.load(candidate).decls
    for side, name in zip(sides, ("worked application", "full corpus entry")):
        seen, todo = set(), set(side)
        while todo and not seen & results:
            seen.add(n := todo.pop())
            if n in new and n not in old:
                todo |= set(new[n].uses) - seen
        if not seen & results:
            raise Rejected(f"The {name} does not use {', '.join(sorted(results))}, directly or through a "
                           "new declaration proved from it")


def tags(source: str) -> dict[str, str]:
    """Each blueprint tag with its text."""
    blocks = re.split(r'(?m)^(?=attribute \[blueprint ")', source)[1:]
    return {re.match(r'attribute \[blueprint "([^"]+)"', b)[1]: b for b in blocks}


def check_labels(old: set[str], now: set[str], own: set[str]) -> None:
    """The issue names the new nodes. One more may be there, and ``check_extra`` asks what it is for."""
    if lost := old - now:
        raise Rejected(f"Put these blueprint nodes back: {', '.join(sorted(lost))}")
    if len(more := now - old - own) > 1:
        raise Rejected("Keep at most one of these blueprint tags, which the issue does not name, and only if a node or "
                       f"a corpus entry is off the map without it: {', '.join(sorted(more))}")


def check_nodes(before: list[dict], after: list[dict], job: dict, index: Path) -> None:
    """Hold the exported blueprint to Lean: the nodes name the results, and each new link is a real dependency."""
    old, nodes, decls = {n["label"]: n for n in before}, {n["label"]: n for n in after}, DeclIndex.load(index)
    reach = Reach(decls)
    if wrong := [k for k in job["labels"] if nodes[k]["name"] not in job["results"]]:
        raise Rejected(f"Lean reads another declaration behind these blueprint nodes: {', '.join(wrong)}")
    if unproved := [k for k, n in nodes.items() if not n["leanOk"] and old.get(k, n | dict(leanOk=True))["leanOk"]]:
        raise Rejected(f"These blueprint nodes rest on a `sorry`: {', '.join(unproved)}")
    for label, node in nodes.items():
        kept = old.get(label, {})
        for dep in sorted(set(node["uses"]) - set(kept.get("uses", ()) if kept.get("name") == node["name"] else ())):
            target = nodes.get(dep, {}).get("name")
            if target and target not in decls.decls:
                continue  # Upstream. The index holds only the library, and the exporter read the proof itself.
            if not target or target == node["name"] or target not in reach.closure(node["name"]):
                raise Rejected(f"The blueprint says {label} uses {dep}, but {node['name']} does not depend on {target}. "
                               f"Take {dep} out of the tag's `uses`. Do not add a step to the proof for its sake.")


def check_extra(before: list[dict], after: list[dict], job: dict, index: Path, gate) -> None:
    """A node the issue does not name stays when another node or a corpus entry would be off the map without it."""
    for label in {n["label"] for n in after} - {n["label"] for n in before} - set(job["labels"]):
        if max(map(int, gate("tools.verify.program_tree", index, "--without", label).split())) <= 0:
            raise Rejected(f"Remove the blueprint tag {label}. The issue does not name it, and without it every node and every "
                           "corpus entry is still on the map. Name its result in the text of the issue's own node")


def blocks(raw: str) -> dict[str, tuple[dict, str]]:
    """Each node of an export with its own text."""
    read, gap, found, at = json.JSONDecoder().raw_decode, re.compile(r"[\s,]*"), {}, raw.index("[") + 1
    while raw[at := gap.match(raw, at).end()] != "]":
        node, end = read(raw, at)
        found[node["label"]], at = (node, raw[at:end]), end
    return found


def exported(raw: str, before: str) -> str:
    """Lean's export with the paths of CI's own checkout. An unchanged node keeps its place and its text."""
    raw = re.sub(r'"file":\s*"/app/', '"file":\n  "/home/runner/work/mathfinlib/mathfinlib/', raw)
    old, new = blocks(before), blocks(raw)
    order = [k for k in old if k in new] + [k for k in new if k not in old]
    return "[" + ",\n ".join(old[k][1] if k in old and old[k][0] == new[k][0] else new[k][1] for k in order) + "]\n"


def links(issue: int, job: dict, whole: bool) -> str:
    """The two lines that connect a pull request to its nodes and its issue."""
    return f"Blueprint: {', '.join([*(job['labels'] or job['advances']), *job.get('bridge', ())])}\n\n{'closes' if whole else 'part of'} #{issue}\n"


def problems(report: str) -> set[str]:
    """What ``blueprint_issues check`` holds against a tree. A run without its last line has judged nothing."""
    lines = report.splitlines()
    if not lines or not lines[-1].startswith("blueprint ↔ issues:"):
        raise RuntimeError("Verifier unavailable: the check of the blueprint against the issues did not finish")
    return {x for x in lines[:-1] if not x.startswith("note (")}


COUNTS = r"(records )\d+( results\b.*?Of these, )\d+( are\s+proved\s+in\s+full,\s+)\d+( restate a\s+lemma .*?,\s+and )\d+( are\s)"
REVIEW = "tests/test_values.py::test_values_review_is_current"


def recount(tree: Path) -> None:
    """The README states how many results the corpus holds, and each delivery changes that."""
    status = Counter(row["metadata"]["formalization_status"] for path in (tree / "benchmarks").glob("*.json")
                     for data in [json.loads(path.read_text())]
                     for row in (data["theorems"] if isinstance(data, dict) else data))
    numbers = [status.total(), *(status[k] for k in ("full", "library_wrapper", "reduced_core"))]
    readme = tree / "README.md"
    text, found = re.subn(COUNTS, lambda m: "".join(f"{words}{n}" for words, n in zip(m.groups(), numbers)) + m[5],
                          readme.read_text(), count=1, flags=re.S)
    if not found:
        raise RuntimeError("Verifier unavailable: the README no longer states the counts in the expected sentence")
    readme.write_text(text)


@contextmanager
def noted(found: list[str]):
    """Keep a refusal for later, so that one long build answers every question it can."""
    try:
        yield
    except Rejected as e:
        found.append(str(e))
