"""Check a Prover delivery against its assignment before the PR credential is available.

Re-elaborate the *original* Frontier file against the candidate public API. Compare the two
elaborated propositions, including all implicit hypotheses. The earned blueprint label comes from
a fresh Lean export, never the author's report or hand-edited node JSON. This is a regression
check, not the comparator for a catalogue problem or a review of the definitions' meaning.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile

from . import blueprint_issues as bi, catedra, draft_gates
from .corpus import iter_entries
from .decl_index import DeclIndex
from .trunk_reach import Reach
from .mathfinlib_index import cited_theorems, strip_comments
from .library import imports, module_name


def assignment(item: dict, records: list[dict], issues: list[dict], nodes: dict) -> dict[str, str]:
    """Select exactly the stated frontier obligations of this issue or catalogue record."""
    if item["target"].startswith("#"):
        issue = next(i for i in issues if i["number"] == item["issue"])
        labels = bi.named_nodes(issue.get("body"))
        if any(label not in nodes for label in labels):
            return {}
        required = {label: nodes[label].lean for label in labels if nodes[label].status == "frontier"}
        return required if all(required.values()) else {}
    record = next(r for r in records if r["id"] == item["target"])
    statement = record["formalization"]["lean_statement"]
    if statement["status"] != "stated" or not statement.get("pinned"):
        return {}
    return {statement["blueprint"]: statement["lean"]}


def probe(original: str, expected: str, supplied: str) -> str:
    """Compare expressions after renaming universes. The solution may rename bound variables."""
    for name in (expected, supplied):
        if not all(s.rstrip("'").isidentifier() for s in name.split(".")):
            raise ValueError(f"invalid declaration name {name!r}")
    if "MathFinLib" not in imports(original):
        # A narrow Frontier import must not hide the delivered theorem.
        lines = original.splitlines()
        last = max(i for i, line in enumerate(lines) if imports(line))
        lines.insert(last + 1, "public import MathFinLib" if "module" in lines else "import MathFinLib")
        original = "\n".join(lines)
    return draft_gates.without_auto_implicit(original) + f"""
open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo a) := env.find? `{expected}
    | throwError "missing assigned theorem"
  let some b := env.find? `{supplied}
    | throwError "missing public theorem"
  unless a.levelParams.length == b.levelParams.length &&
      a.type == b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param) do
    throwError "the delivered proposition differs from the assigned statement"
  let axioms ← collectAxioms `{supplied}
  for ax in axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unapproved axiom {{ax}}"
  logInfo "verified assignment {expected} = {supplied}"
"""


def check(original: str, expected: str, supplied: str) -> None:
    text = probe(original, expected, supplied)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "Assignment.lean"
        src.write_text(text)
        r = subprocess.run(["lake", "env", "lean", "-DrelaxedAutoImplicit=false", str(src)],
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    marker = f"verified assignment {expected} = {supplied}"
    if r.returncode or r.stdout.count(marker) != 1:
        raise ValueError(f"unverified assignment {expected}\n{r.stdout[-3000:]}")
    print(marker)


def downstream(paths: list[Path]) -> set[str]:
    """Find direct uses in staged public tests actually imported by the test suite."""
    suite = imports(strip_comments(Path("MathFinLibTest.lean").read_text()))
    uses = set()
    for path in paths:
        code = strip_comments(path.read_text())
        if module_name(path) in suite and imports(code) == ["MathFinLib"]:
            uses.update(cited_theorems(code))
    return uses


def check_edges(before: list[dict], after: list[dict], labels: set[str], index: Path) -> None:
    """A new blueprint dependency must have an actual path in the compiled declarations."""
    old = {n["label"]: n for n in before}
    nodes = {n["label"]: n for n in after}
    declarations = DeclIndex.load(index)
    reach = Reach(declarations)

    def objects(name):
        stmt = declarations.decls.get(name)
        if not stmt or not stmt.type_uses:
            return set()
        return {n for n in stmt.type_uses if (d := declarations.decls.get(n))
                and not d.private and d.kind in {"def", "structure", "inductive"}}

    for label in sorted(labels):
        node, previous = nodes[label], old.get(label, {})
        retained = previous.get("uses", []) if previous.get("name") == node["name"] else []
        for dep in sorted(set(node.get("uses", [])) - set(retained)):
            target = nodes.get(dep, {}).get("name")
            if target and target not in declarations.decls:
                continue  # Upstream. The index holds only the library, and the exporter read the proof itself.
            if not target or target == node["name"] or target not in reach.closure(node["name"]):
                common = sorted(objects(node["name"]) & objects(target))
                hint = ""
                if common:
                    hint = (" Shared objects in both statements: " + ", ".join(common[:5])
                            + ". Consider an existing shared definition as their common parent. "
                            "Flag any additional label that the assignment would require.")
                raise ValueError(f"Unsupported blueprint edge {label} to {dep}. "
                                 f"{node['name']} does not depend on {target}. Remove the "
                                 "unsupported link. Do not introduce a gratuitous proof step." + hint)


def validate(item: dict, current: dict, base: Path, exported: list[dict],
             tests: list[Path]) -> None:
    targets = item.get("obligations")
    if not targets or item["chair"] != "prover":
        raise ValueError("no frozen Lean statement for this proof")
    if any(item[k] != current[k] for k in ("target", "chair", "issue", "obligations")):
        raise ValueError("the assigned target changed during the run")
    frontier = {n.label for n in bi.load_frontier()}
    stated = bi.connector_names()
    consumers = downstream(tests)
    full = set()
    for _, t in iter_entries():
        if t["metadata"]["formalization_status"] == "full":
            full.update(cited_theorems(t["code"]["lean"]))
    for label, expected in targets.items():
        found = catedra.declaration(expected, base / catedra.FRONTIER)
        if not found or expected in stated or label in frontier:
            raise ValueError(f"{label} must move from the original Frontier into the library")
        matches = [n for n in exported if n["label"] == label]
        if (len(matches) != 1 or not matches[0].get("leanOk")
                or not matches[0]["module"].startswith("MathFinLib.")):
            raise ValueError(f"{label} has no unique proved library node in the fresh export")
        supplied = matches[0]["name"]
        if supplied not in full:
            raise ValueError(f"no full corpus proof cites {supplied}")
        if supplied not in consumers:
            raise ValueError(f"no changed umbrella test uses {supplied} in a proof")
        check(found[0].read_text(), expected, supplied)


if __name__ == "__main__":
    work = Path(sys.argv[1])
    paths = subprocess.check_output(["git", "diff", "--cached", "--no-renames", "--name-only",
                                     "--diff-filter=ACMT", "-z", "--", "MathFinLibTest/*.lean"])
    item = json.loads((work / "item.json").read_text())
    nodes = json.loads((work / "export.json").read_text())
    base = work / "chair-base"
    validate(item, json.loads((work / "rechecked.json").read_text()), base, nodes,
             [Path(p) for p in paths.decode().split("\0") if p])
    original = json.loads((base / bi.NODES_JSON).read_text())
    check_edges(original, nodes, {n["label"] for n in nodes}, work / "candidate-index.json")
    existing = {n["label"] for n in original}
    links = set(item["obligations"]) | {n["label"] for n in nodes if n["label"] not in existing}
    (work / "links.md").write_text("Blueprint: " + ", ".join(sorted(links)) + "\n")
