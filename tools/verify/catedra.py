"""The cátedra's state in the catalogue: pins, Referee verdicts, the attempt log, and the next chair.

The cátedra (`docs/specs/2026-11-20-catedra-design.md`) is six agent chairs working the
open-problem catalogue, `docs/research-problems/problems.json`, and the library's ready issues
(`docs/specs/2026-12-09-research-program-design.md` §3.3). Two record fields and one log carry its
state:

- `formalization.lean_statement.pinned`: the merge that pinned the Lean statement
  (`commit`, `pr`) and `statement_sha256`, the hash of the declaration's text from `theorem`
  to its `:=`, whitespace collapsed. A statement changes only through a pull request that says
  why, and that pull request updates the hash; `check` fails on any other change.
- `review.referee`: the Referee's verdict on faithfulness (`faithful`,
  `faithful_with_narrowing`, `not_faithful`), its `date` and the `comment` URL.
- the attempt log, `docs/research-problems/attempts.jsonl`: one row per chair run, successes and
  failures alike (`load_attempts`, `attempt_problems`). A record holds no attempt count: it is
  read off the log (`attempt_counts`).

Every stated problem also has a comparator config, `comparator/<id>.json`, which `lake comparator`
reads once a solution module exists (`.github/workflows/comparator.yml`).

`next_chair` is the rule the `/catedra` skill follows for a record, and `issue_chair` the rule for
a ready library issue; `next` lists both. `check` holds the fields and the log to their shapes.

    python3 -m tools.verify.catedra status MF-OP-017
    python3 -m tools.verify.catedra check
    python3 -m tools.verify.catedra hash MF-OP-017
    python3 -m tools.verify.catedra next [--issues FILE]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from collections import Counter
from datetime import date
from pathlib import Path

from . import blueprint_issues as bi
from . import research_problems as rp

CHAIRS = ("scout", "formalizer", "referee", "prover", "disprover", "builder")
VERDICTS = frozenset({"faithful", "faithful_with_narrowing", "not_faithful"})
FRONTIER = Path("MathFinFrontier")
COMPARATOR = Path("comparator")
ATTEMPTS = Path("docs/research-problems/attempts.jsonl")
# statement: a Lean statement drafted; verdict: a Referee judgment; plan: a lemma plan;
# proof: a kernel-checked proof; partial: a conditional theorem or a reduction; numerics: a
# computation; counterexample: a counterexample; gap: a gap found in a claimed proof;
# nothing: a run that produced nothing usable (failures are logged as carefully as successes).
OUTCOMES = ("statement", "verdict", "plan", "proof", "partial", "numerics", "counterexample",
            "gap", "nothing")
ATTEMPT_KEYS = frozenset({"date", "chair", "model", "target", "issue", "outcome", "tokens",
                          "link", "note"})
REFEREE_ROUNDS = 2  # a not-faithful verdict goes back to the Formalizer twice, then to the maintainer


def declaration(name: str, root: Path = FRONTIER) -> tuple[Path, str] | None:
    """The file stating `theorem <name>`, and the declaration's text up to its `:=`."""
    pat = re.compile(rf"^theorem {re.escape(name)}\b(.*?):=", re.S | re.M)
    for p in sorted(root.rglob("*.lean")):
        m = pat.search(p.read_text(encoding="utf-8"))
        if m:
            return p, m.group(0)
    return None


def statement_hash(text: str) -> str:
    return hashlib.sha256(" ".join(text.split()).encode()).hexdigest()


def module_of(path: Path) -> str:
    return ".".join(path.with_suffix("").parts)


def load_attempts(path: Path = ATTEMPTS) -> list[dict]:
    """The attempt log: one row per chair run, in file order."""
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip()]


def attempt_counts(log: list[dict]) -> dict[str, Counter]:
    """Per target (a record id or `#<issue>`), the number of runs of each chair."""
    out: dict[str, Counter] = {}
    for row in log:
        out.setdefault(row["target"], Counter())[row["chair"]] += 1
    return out


def referee_rounds(log: list[dict], rid: str) -> int:
    """How many times the Referee has given a verdict on the record."""
    return sum(row["target"] == rid and row["chair"] == "referee" and row["outcome"] == "verdict"
               for row in log)


def attempt_problems(log: list[dict], records: list[dict]) -> list[str]:
    """What is wrong with the attempt log's rows, as messages."""
    by_id = {r["id"]: r for r in records}
    out = []
    for i, row in enumerate(log, 1):
        at = f"attempts.jsonl:{i}"
        if set(row) != ATTEMPT_KEYS:
            out.append(f"{at}: keys must be exactly {sorted(ATTEMPT_KEYS)}, got {sorted(row)}")
            continue
        try:
            date.fromisoformat(row["date"])
        except (TypeError, ValueError):
            out.append(f"{at}: date `{row['date']}` is not YYYY-MM-DD")
        if row["chair"] not in CHAIRS:
            out.append(f"{at}: chair `{row['chair']}` (chairs are {', '.join(CHAIRS)})")
        if row["outcome"] not in OUTCOMES:
            out.append(f"{at}: outcome `{row['outcome']}` (outcomes are {', '.join(OUTCOMES)})")
        if row["model"] is not None and not (isinstance(row["model"], str) and row["model"]):
            out.append(f"{at}: model is a model id or null")
        tokens = row["tokens"]
        if tokens is not None and not (isinstance(tokens, int) and not isinstance(tokens, bool)
                                       and tokens >= 0):
            out.append(f"{at}: tokens is a count or null")
        if row["link"] is not None and not (isinstance(row["link"], str)
                                            and row["link"].startswith("https://")):
            out.append(f"{at}: link is an https URL or null")
        if not isinstance(row["note"], str) or not row["note"].strip():
            out.append(f"{at}: note is a short factual string")
        target, issue = row["target"], row["issue"]
        if issue is not None and not (isinstance(issue, int) and not isinstance(issue, bool)
                                      and issue > 0):
            out.append(f"{at}: issue is an issue number or null")
        elif target in by_id:
            if issue not in (None, by_id[target].get("issue_number")):
                out.append(f"{at}: issue #{issue} is not the issue of {target}")
        elif re.fullmatch(r"#[1-9][0-9]*", str(target)):
            if issue != int(target[1:]):
                out.append(f"{at}: target {target} needs issue {target[1:]}, got {issue}")
        else:
            out.append(f"{at}: target `{target}` is neither a record id nor `#<issue>`")
    return out


def next_chair(r: dict, log: list[dict] = ()) -> tuple[str | None, str]:
    """The chair that works the record next, and why. `log` is the attempt log, which says
    how many verdicts the Referee has given."""
    ls = r["formalization"]["lean_statement"]
    status, ref = ls["status"], (r.get("review") or {}).get("referee")
    if status == "proved":
        return None, "lean status `proved`: nothing to do"
    if status == "not_a_proposition":
        why = ("the question asks for an answer: work it on paper; once found it becomes a "
               "proposition for the Formalizer")
        if ls.get("needs"):
            why += f"; the Builder builds {', '.join(ls['needs'])} in parallel"
        return "prover", why
    if status == "blocked":
        return "builder", f"blocked on {', '.join(ls['needs'])}"
    if status == "statable":
        return "formalizer", "statable, not yet stated"
    if not ls.get("pinned"):
        return "referee", "stated in an open pull request: review it before the maintainer pins it"
    if ref is None:
        return "referee", "pinned, never refereed"
    if ref["verdict"] == "not_faithful":
        if referee_rounds(log, r["id"]) > REFEREE_ROUNDS:
            return None, "not faithful after two rounds: the maintainer decides"
        return "formalizer", "the Referee found it not faithful"
    return "prover", (f"pinned and refereed ({ref['verdict']}); name the disprover instead "
                      "when the conjectured direction is in doubt")


def issue_chair(issue: dict, nodes: dict[str, bi.Node],
                stated: set[str]) -> tuple[str | None, str]:
    """The chair that works a ready library issue next, and why: a `chair:<name>` label wins;
    else a proof issue is the Formalizer's until a `MathFinFrontier/` statement names its node.
    A research issue needs a label: it may be a paper question (the Prover) or a Lean upgrade (the
    Formalizer or the Prover), and the type does not say which."""
    labels = {x["name"] if isinstance(x, dict) else x for x in issue.get("labels", ())}
    for label in sorted(labels):
        if label.startswith("chair:"):
            name = label.removeprefix("chair:")
            if name in CHAIRS:
                return name, f"labelled `{label}`"
            return None, f"label `{label}` names no chair (chairs are {', '.join(CHAIRS)})"
    if "type:proof" in labels:
        names = bi.named_nodes(issue.get("body"))
        if any(nodes.get(n, bi.Node("", "", "")).lean in stated for n in names):
            return "prover", "a statement in MathFinFrontier/ names its node: prove it"
        return "formalizer", "state it in Lean"
    if "type:research" in labels:
        return None, ("research issue: label it `chair:prover` for a question worked on paper, or "
                      "the chair of its Lean step")
    kinds = sorted(x for x in labels if x.startswith("type:")) or ["no type label"]
    return None, f"{', '.join(kinds)}: not chair work"


def work_items(records: list[dict], issues: list[dict], log: list[dict], nodes: dict[str, bi.Node],
               stated: set[str]) -> list[tuple[str, str, str | None, str]]:
    """Every open record and every ready issue that is no record's own: (id, title, chair, why)."""
    own = {r.get("issue_number") for r in records}
    rows = [(r["id"], r["title"], *next_chair(r, log)) for r in records
            if r["mathematical_status"] not in ("solved", "disproved")]
    rows += [(f"#{i['number']}", i["title"], *issue_chair(i, nodes, stated))
             for i in issues if i["number"] not in own]
    return rows


def ready_issues() -> list[dict]:
    """The open `status:ready` issues, through the `gh` CLI."""
    out = subprocess.run(
        ["gh", "issue", "list", "--repo", bi.REPO, "--state", "open", "--label", "status:ready",
         "--limit", "500", "--json", "number,title,labels,body"],
        check=True, capture_output=True, text=True).stdout
    return json.loads(out)


def problems(records: list[dict], root: Path = FRONTIER,
             comparator: Path = COMPARATOR) -> list[str]:
    """What is wrong with the records' cátedra fields, as messages."""
    out = []
    for r in records:
        rid, ls = r["id"], r["formalization"]["lean_statement"]
        pin, ref = ls.get("pinned"), (r.get("review") or {}).get("referee")
        if "attempts" in r:
            out.append(f"{rid}: `attempts` is derived from the attempt log; drop the field")
        if ref is not None and (ref.get("verdict") not in VERDICTS or not ref.get("comment")
                                or not ref.get("date")):
            out.append(f"{rid}: review.referee needs a verdict in {sorted(VERDICTS)}, "
                       "a date and a comment URL")
        if ls["status"] != "stated":
            if pin:
                out.append(f"{rid}: pinned, but the lean status is {ls['status']}")
            continue
        found = declaration(ls["lean"], root)
        if found is None:
            continue  # research_problems.problems reports a missing statement
        path, text = found
        if pin:
            if not re.fullmatch(r"[0-9a-f]{40}", pin.get("commit", "")) or \
                    not isinstance(pin.get("pr"), int):
                out.append(f"{rid}: pinned needs the full merge `commit` and the `pr` number")
            if pin.get("statement_sha256") != statement_hash(text):
                out.append(f"{rid}: `{ls['lean']}` no longer matches its pinned statement; a "
                           "statement changes only through a pull request that says why and "
                           "updates `statement_sha256`")
        cfg_path = comparator / f"{rid}.json"
        if not cfg_path.exists():
            out.append(f"{rid}: stated, but has no comparator config {cfg_path}")
            continue
        cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
        if cfg.get("challenge_module") != module_of(path) or ls["lean"] not in cfg.get(
                "theorem_names", []):
            out.append(f"{rid}: {cfg_path} must name the challenge {module_of(path)} and the "
                       f"theorem {ls['lean']}")
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="catedra")
    ap.add_argument("cmd", choices=["status", "check", "hash", "next"])
    ap.add_argument("id", nargs="?")
    ap.add_argument("--issues", metavar="FILE",
                    help="`next`: ready issues as `gh issue list --json number,title,labels,body`"
                         " (default: ask GitHub)")
    args = ap.parse_args(argv)
    records, log = rp.load(), load_attempts()
    if args.cmd == "check":
        errs = problems(records) + attempt_problems(log, records)
        for e in errs:
            print(e)
        print(f"cátedra fields: {len(records)} records, {len(log)} attempts, "
              f"{len(errs)} problem(s)")
        return 1 if errs else 0
    if args.cmd == "next":
        issues = (json.loads(Path(args.issues).read_text(encoding="utf-8")) if args.issues
                  else ready_issues())
        rows = work_items(records, issues, log, bi.load_nodes(), bi.connector_names())
        for ident, title, chair, why in rows:
            print(f"{ident:<10} {chair or '-':<11} {title[:60]:<60}  {why}")
        tally = Counter(chair or "none" for _, _, chair, _ in rows)
        print(f"{len(rows)} work items: " + ", ".join(f"{k} {n}" for k, n in sorted(tally.items())))
        return 0
    r = next((x for x in records if x["id"] == args.id), None)
    if r is None:
        ap.error(f"no record {args.id}")
    ls = r["formalization"]["lean_statement"]
    found = ls.get("lean") and declaration(ls["lean"])
    if args.cmd == "hash":
        if not found:
            ap.error(f"{args.id} has no statement in {FRONTIER}/")
        print(statement_hash(found[1]))
        return 0
    chair, why = next_chair(r, log)
    print(json.dumps({"id": r["id"], "title": r["title"],
                      "mathematical_status": r["mathematical_status"],
                      "lean_status": ls["status"], "lean": ls.get("lean"),
                      "file": str(found[0]) if found else None,
                      "blueprint": ls.get("blueprint"), "pinned": ls.get("pinned"),
                      "referee": (r.get("review") or {}).get("referee"),
                      "attempts": dict(attempt_counts(log).get(r["id"], {})),
                      "issue": r.get("issue_url"), "next": chair, "why": why},
                     indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
