"""Explain which finance statements risk a chain-reach regression on the assigned base."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def callers(reach, rows: dict, affected: list[str], files: list[str]) -> list[str]:
    """Find existing results in scope that state a relationship to a closer concept."""
    shared = {c for n in affected for c in reach.mentioned(rows[n])}
    matches = []
    for name, row in rows.items():
        if row.get("kind") != "theorem" or row.get("private") or name in affected:
            continue
        path = row["module"].replace(".", "/") + ".lean"
        if path not in files:
            continue
        ns = reach.mentioned(row)
        if not shared.intersection(ns):
            continue
        closer = [c for c in set(ns) - shared if reach.dist.get(c, float("inf")) <= 2]
        if closer:
            c = min(closer, key=lambda k: (reach.dist[k], k))
            matches.append((reach.dist[c], f"{name} in {path} also concerns {c}"))
    return [text for _, text in sorted(matches)[:6]]


def report(chain, job: dict, limit: int, old: list[dict], new: list[dict] | None = None) -> str:
    before = chain.compute(old)
    rows = {r["name"]: r for r in old}
    current = round(1000 * (1 - before.share(3)))
    if new is None:
        # A scenario on the operator's public assignment. The actual graph and
        # distances can change when a new proof creates a genuine connection.
        assignments = job.get("cohort", [job])
        additions = {api: before.hops[j["research"]["baseline"]] for j in assignments
                     if j["research"]["baseline"] in before.hops
                     for api in j["api"] if api not in rows}
        if not additions or not before.hops:
            return ""
        size = len(before.hops) + len(additions)
        near = sum(h <= 3 for h in before.hops.values()) + sum(h <= 3 for h in additions.values())
        projected = round(1000 * (1 - near / size))
        if projected <= limit:
            return ""
        lines = [f"Possible chain-reach regression from {current} to {projected} per thousand "
                 f"(limit {limit}) if all {len(additions)} new API names are finance theorems "
                 "at their baselines' distances and existing distances stay fixed. This is a "
                 "scenario. Only the compiled index establishes the actual change."]
        if "cohort" in job:
            return lines[0] + " Check the combined sources before integrating these contributions."
        affected, reach = [job["research"]["baseline"]], before
    else:
        reach = chain.compute(new)
        debt = round(1000 * (1 - reach.share(3)))
        if debt <= limit:
            return ""
        rows = {r["name"]: r for r in new}
        affected = sorted(n for n, h in reach.hops.items() if h > 3 and before.hops.get(n, 0) <= 3)
        lines = [f"Compiled chain-reach debt changed from {current} to {debt} per thousand "
                 f"(limit {limit}). Newly beyond three statement hops: {len(affected)}."]
    for name in affected[:8]:
        concepts = sorted(reach.mentioned(rows[name]))
        detail = ", ".join(f"{c} (distance {reach.dist.get(c, 'unreached')})" for c in concepts)
        lines.append(f"{name} at hop {reach.hops[name]}: {detail or 'no finance concept found'}")
    uses = callers(reach, rows, affected, job["files"])
    if uses:
        lines.append("Possible consumers in the assigned files. Check whether the new argument "
                     "can replace a special calculation with a simpler proof of an existing "
                     "theorem. Keep its statement intact. Reject a gratuitous detour.")
        lines.extend(uses)
    lines.append("Look for a substantive relationship to the market or valuation API the caller "
                 "can actually use. Preserve scope, quantifiers and every required public result. "
                 "Never add unused hypotheses, incidental references, extra declarations or "
                 "visibility changes to influence this count. If the assignment needs a wider "
                 "financial argument, identify it as a blocker.")
    return "\n".join(lines)


def reports(chain, job: dict, limits: dict, old: list[dict], new: list[dict] | None) -> str:
    """Match each method to its own baseline, including during the graph migration."""
    text = "chain_beyond_r3_permille"
    indexed = "chain_beyond_r3_indexed_permille"
    if indexed not in limits:
        return report(chain, job, limits[text], old, new)
    if any(d.get("type_uses") is None for rows in (old, new or []) for d in rows):
        raise ValueError("The pinned graph requires statement references for every declaration")
    compiled = report(chain, job, limits[indexed], old, new)
    legacy = report(chain, job, limits[text], [dict(d, type_uses=None) for d in old],
                    [dict(d, type_uses=None) for d in new] if new is not None else None)
    return "\n".join(k + "\n" + s for k, s in ((indexed, compiled), (text, legacy)) if s)


def blueprint_context(baseline: str, rows: list[dict], nodes: list[dict]) -> str:
    """Show common statement objects without inferring any dependency between theorems."""
    decls = {d["name"]: d for d in rows}
    labels = {n["name"]: n["label"] for n in nodes}
    objects = {name for name in decls.get(baseline, {}).get("type_uses") or ()
               if (d := decls.get(name)) and not d.get("private")
               and d["kind"] in {"def", "structure", "inductive"}}
    matches = []
    for name in objects:
        users = sorted(n for n in labels if n != baseline and
                       name in (decls.get(n, {}).get("type_uses") or ()))
        if name in labels or users:
            tag = labels.get(name, "untagged")
            detail = ". Also in " + ", ".join(users[:2]) if users else ""
            matches.append((name not in labels, len(users), f"{name} ({tag}){detail}"))
    if not matches and baseline not in labels:
        return ""
    lines = []
    if baseline in labels:
        lines.append(f"The baseline {baseline} already has blueprint label {labels[baseline]}. "
                     "Keep its attribution and check its scope after any change.")
    if matches:
        lines.append("Objects in the baseline statement shared with the blueprint")
        lines.extend(line for _, _, line in sorted(matches)[:4])
    return "\n".join([
        *lines,
        "Two theorems can use the same definition without either using the other. "
        "Let Lean infer links. Every tagged MathFinLib definition also needs a curated "
        "axiom guard. Report any missing label outside the assignment.",
    ])


def below(index, *names: str) -> set[str]:
    """Everything in the library that these declarations use, themselves included."""
    seen, todo = set(), list(names)
    while todo:
        if (n := todo.pop()) not in seen and n in index.decls:
            seen.add(n)
            todo.extend(index.decls[n].uses)
    return seen


def proved(base: str) -> list[dict]:
    """The blueprint's proved nodes at a commit. None if that commit keeps no record of them."""
    from . import author
    done = subprocess.run(["git", "show", f"{base}:docs/blueprint_nodes.json"], cwd=author.REPO,
                          capture_output=True, text=True, timeout=30)
    return [n for n in json.loads(done.stdout) if n.get("leanOk", True)] if not done.returncode else []


def ground(index, nodes: list[dict], module: str, statement: str = "") -> dict[str, str]:
    """The landmarks a new result in this module could rest on, by the declaration each one tags."""
    named = {w for word in re.findall(r"[^\W\d][\w.']*", statement) for w in (word, "MathFinLib." + word)}
    starts = [n for n, d in index.decls.items() if d.module == module or n in named]
    near = below(index, *starts)
    return {n["name"]: n["label"] for n in nodes if n["name"] in near}


def stranded(index, nodes: list[dict], found: list[list[str]]) -> str:
    """For each landmark that stands alone, name the proved ones its module already reaches."""
    lines = []
    for label in [label for part in found for label in part][:4]:
        name = next(n["name"] for n in nodes if n["label"] == label)
        near = ground(index, [n for n in nodes if n["label"] != label and n.get("leanOk", True)],
                      index.decls[name].module) if name in index.decls else {}
        lines.append(f"{label} stands alone. No proved landmark is used by {name}, and none uses it. " +
                     ("Its module already reaches " + ", ".join(f"{k} ({v})" for k, v in sorted(near.items())[:8])
                      + ". Look for an argument that really goes through one of them." if near else
                      "Its module reaches no landmark either. A theorem that joins it to one is needed."))
    return "\n".join(lines)


def dropped(places, old, new, nodes: list[dict], codes: dict[str, set[str]]) -> str:
    """Name the entries that left the map, and the node whose old proof used what they cite."""
    before, after = ({p.entry for p in found if p.kind == "off-map"} for found in places)
    left = sorted(after - before)[:8]
    lost = {n["label"]: below(old, n["name"]) - below(new, n["name"])
            for n in nodes if left and n.get("name")}
    lines = []
    for entry in left:
        cited = codes.get(entry, set())
        fed = [f"{label} no longer uses {', '.join(sorted(cited & names))}"
               for label, names in lost.items() if cited & names]
        lines.append(f"{entry}: " + ("; ".join(fed[:3]) or "no node uses what it cites, or the reverse"))
    if not lines:
        return ""
    return "\n".join(["These corpus entries have left the blueprint's map.", *lines,
                      "Keep the old proof of such a node, or let its new proof use the cited result."])


def explain(tree: Path, job: dict, candidate: Path | None = None) -> str:
    """Use the pinned checkout's own graph code, taxonomy and limits."""
    args = [sys.executable, "-B", "-P", str(Path(__file__).resolve()),
            str(Path(job["context"]) / "decl-index.json")]
    if candidate is not None:
        args.append(str(candidate.resolve()))
    return subprocess.check_output(args, input=json.dumps(job), text=True, timeout=60, cwd=tree,
                                   env=dict(os.environ, PYTHONPATH=str(tree.resolve()))).strip()


def forecast(root: Path, job: dict) -> str:
    from . import author
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        tree = Path(tmp) / "base"
        author.snapshot(job["base"], tree)
        return explain(tree, job)


if __name__ == "__main__":
    from tools.verify import chain_reach

    limits = json.loads(Path("ratchet.json").read_text())["baseline"]
    job = json.load(sys.stdin)
    old = chain_reach.load(sys.argv[1])
    new = chain_reach.load(sys.argv[2]) if len(sys.argv) > 2 else None
    print(reports(chain_reach, job, limits, old, new))
    nodes = Path("docs/blueprint_nodes.json")
    if new is not None:
        from tools.verify import program_tree as pt
        first, last = (pt.DeclIndex.load(p) for p in sys.argv[1:3])
        known = json.loads(subprocess.check_output(["git", "show", f"HEAD:{nodes}"], text=True))
        source = pt.declaration_index()
        print(dropped((pt.place_corpus(first, known), pt.place_corpus(last, pt.load_nodes())), first, last,
                      known, {t["id"]: set(pt.cited_constants(t["code"]["lean"], source))
                              for _, t in pt.iter_entries()}))
        print(stranded(last, pt.load_nodes(), pt.islands(pt.load_nodes())))
    if new is None and "research" in job and nodes.is_file():
        print(blueprint_context(job["research"]["baseline"], old, json.loads(nodes.read_text())))
