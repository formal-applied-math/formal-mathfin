"""The research-problem catalogue and the blueprint stay connected.

Every record of ``docs/research-problems/problems.json`` says whether its question can be
stated in Lean against the library (``formalization.lean_statement``). A problem the library
cannot state yet stays in the catalogue: its ``needs`` name the frontier nodes it waits for,
so the catalogue tells the library what to build next. ``check`` holds the links; ``needs``
ranks the missing objects by how many problems each one blocks.

    python3 -m tools.verify.research_problems check
    python3 -m tools.verify.research_problems needs
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path

from . import blueprint_issues as bi

PROBLEMS_JSON = Path("docs/research-problems/problems.json")
STATUSES = frozenset({"stated", "statable", "blocked", "not_a_proposition", "proved"})


def load(path: Path = PROBLEMS_JSON) -> list[dict]:
    return json.loads(path.read_text(encoding="utf-8"))["problems"]


def problems(records: list[dict], nodes: dict[str, bi.Node],
             stated: set[str] | None = None) -> list[str]:
    """What is wrong with the records' ``lean_statement`` fields, as messages."""
    stated = bi.connector_names() if stated is None else stated
    out = []
    for r in records:
        rid = r["id"]
        ls = r.get("formalization", {}).get("lean_statement")
        if ls is None:
            out.append(f"{rid}: no formalization.lean_statement")
            continue
        status, needs, lean, node = ls.get("status"), ls.get("needs", []), ls.get("lean"), \
            ls.get("blueprint")
        if status not in STATUSES:
            out.append(f"{rid}: lean_statement.status `{status}` is not one of {sorted(STATUSES)}")
        if node is not None and node not in nodes:
            out.append(f"{rid}: blueprint `{node}` is not a node")
        for label in needs:
            if label not in nodes:
                out.append(f"{rid}: needs `{label}`, which is not a node")
            elif nodes[label].status != "frontier":
                out.append(f"{rid}: needs `{label}`, which is already proved; "
                           "the problem is statable now")
        if status == "blocked" and not needs:
            out.append(f"{rid}: blocked, but `needs` names nothing")
        if status in ("stated", "statable", "proved") and needs:
            out.append(f"{rid}: {status}, but still lists needs {needs}")
        if status == "stated":
            if lean not in stated:
                out.append(f"{rid}: stated, but `{lean}` is not a theorem of MathFinLibFrontier/")
            elif node is None or nodes.get(node, bi.Node("", "", "")).lean != lean:
                out.append(f"{rid}: `{lean}` must be the `lean` of its blueprint node `{node}`")
        elif lean:
            out.append(f"{rid}: `lean` is set, but the status is {status}")
    return out


def credit_items(record: dict) -> list[tuple[str, dict]]:
    """The credit of a record as labelled ``{by, url}`` pairs: the first public written account, a
    Lean proof made earlier elsewhere (``lean_earlier``) and the Lean proof in this library."""
    c = record.get("credit", {})
    here = "Lean proof in this library" if "lean_earlier" in c else "Lean proof"
    labels = (("written", "First public written account"), ("lean_earlier", "Earlier Lean proof"),
              ("lean", here))
    return [(label, c[key]) for key, label in labels if key in c]


def credit_text(record: dict) -> str:
    """Who solved the problem, in one line."""
    text = "; ".join(f"{label}: {c['by']}" for label, c in credit_items(record))
    return text.replace("First", "first").replace("Earlier", "earlier")


def credit_problems(records: list[dict], root: Path = Path(".")) -> list[str]:
    """What is wrong with the credit of the solved records, as messages. A solved record names the
    author of the Lean proof, who is on the ``Authors:`` line of the module, and the author of the
    first written account when a source outside the repository resolves the problem."""
    out = []
    for r in records:
        if r["mathematical_status"] != "solved":
            continue
        c = r.get("credit", {})
        out += [f"{r['id']}: credit.{k} needs `by` and `url`" for k, v in c.items()
                if not (v.get("by") and v.get("url"))]
        if "lean" not in c:
            out.append(f"{r['id']}: solved, but no credit.lean")
        for s in r["sources"]:
            if s["role"] != "resolution":
                continue
            url = s.get("url") or ""
            if "/blob/main/MathFinLib/" in url:
                head = (root / url.split("/blob/main/")[1]).read_text(encoding="utf-8")[:400]
                if "lean" in c and c["lean"].get("by", "") not in head:
                    out.append(f"{r['id']}: {c['lean'].get('by')} is not an author of {s['id']}")
            elif not s["id"].startswith("repository") and "written" not in c:
                out.append(f"{r['id']}: `{s['id']}` resolves it, but there is no credit.written")
    return out


def needs_ranking(records: list[dict]) -> list[tuple[str, list[str]]]:
    """The missing objects, most-blocking first, with the problems each one holds back."""
    by: dict[str, list[str]] = {}
    for r in records:
        for label in r["formalization"]["lean_statement"].get("needs", []):
            by.setdefault(label, []).append(r["id"])
    count = Counter({k: len(v) for k, v in by.items()})
    return [(k, by[k]) for k, _ in count.most_common()]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="research_problems")
    ap.add_argument("cmd", choices=["check", "needs"])
    args = ap.parse_args(argv)
    records = load()
    if args.cmd == "check":
        errs = problems(records, bi.load_nodes())
        for e in errs:
            print(e)
        print(f"research problems ↔ blueprint: {len(records)} records, {len(errs)} problem(s)")
        return 1 if errs else 0
    for label, ids in needs_ranking(records):
        print(f"{len(ids):3d}  {label}  ({', '.join(ids)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
