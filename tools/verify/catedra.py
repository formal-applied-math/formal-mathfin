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

The scheduled runner (`.github/workflows/catedra.yml`) is four commands: `pick` chooses one work
item for a chair it can run on a GitHub runner (`RUNNER_CHAIRS`), the least-attempted first;
`brief` writes the task the chair is given; `ending` reads how the chair's run ended and refuses
a run that must not be delivered; `log` appends the run's row to the attempt log.

    python3 -m tools.verify.catedra status MF-OP-017
    python3 -m tools.verify.catedra check
    python3 -m tools.verify.catedra hash MF-OP-017
    python3 -m tools.verify.catedra next [--issues FILE]
    python3 -m tools.verify.catedra pick [--chairs prover,formalizer] [--target ID] [--issues FILE]
    python3 -m tools.verify.catedra brief ITEM.json --model M
    python3 -m tools.verify.catedra ending RESULT.json [--report catedra-report.json]
    python3 -m tools.verify.catedra log --chair C --model M --target T --issue N --outcome O \
        --note TEXT [--tokens N] [--link URL]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from datetime import date
from pathlib import Path

from . import blueprint_issues as bi
from . import research_problems as rp

CHAIRS = ("scout", "formalizer", "referee", "prover", "disprover", "builder")
VERDICTS = frozenset({"faithful", "faithful_with_narrowing", "not_faithful"})
FRONTIER = Path("MathFinLibFrontier")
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
# The chairs a GitHub runner can run: Lean work against the library. The Scout reads the private
# corpus and the Disprover's numerics live in the lab, so both run interactively.
RUNNER_CHAIRS = ("prover", "formalizer", "referee", "builder")
REPORT = Path("catedra-report.json")      # what the chair says it produced: outcome and note
COMMENT = Path("catedra-comment.md")      # the chair's comment for the issue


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
    how many verdicts the Referee has given. A parked record has no chair: the maintainer parked
    it, and unparks it when a route appears."""
    if parked := r.get("parked"):
        return None, f"parked {parked['date']}: {parked['reason']}"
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
    else a proof issue is the Formalizer's until a `MathFinLibFrontier/` statement names its node.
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
            return "prover", "a statement in MathFinLibFrontier/ names its node: prove it"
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


def paper_work(records: list[dict], issues: list[dict], nodes: dict[str, bi.Node],
               stated: set[str]) -> set[str]:
    """The work items that are questions worked on paper, which the runner leaves to a session:
    records that ask for an answer, and research issues given to the Prover while no
    `MathFinLibFrontier/` statement names their node (a research issue with its Lean step stated, or
    given to another chair, is Lean work)."""
    def labels(i: dict) -> set[str]:
        return {x["name"] if isinstance(x, dict) else x for x in i.get("labels", ())}
    return ({r["id"] for r in records
             if r["formalization"]["lean_statement"]["status"] == "not_a_proposition"}
            | {f"#{i['number']}" for i in issues
               if {"type:research", "chair:prover"} <= labels(i)
               and not any(nodes.get(n, bi.Node("", "", "")).lean in stated
                           for n in bi.named_nodes(i.get("body")))})


def pick(records: list[dict], rows: list[tuple[str, str, str | None, str]], log: list[dict],
         chairs: tuple[str, ...] = RUNNER_CHAIRS, target: str | None = None,
         skip: frozenset[str] | set[str] = frozenset(),
         claimed: frozenset[str] | set[str] = frozenset()) -> dict | None:
    """One work item for the runner: the row of `target`, or else, among `rows` (`work_items`)
    whose chair is in `chairs` and that are not in `skip` (`paper_work`), the one with the fewest
    logged runs, earlier chairs in `chairs` first."""
    counts = attempt_counts(log)
    issue_of = {r["id"]: r.get("issue_number") for r in records}
    stalled = Counter()
    for row in log:
        key = row["target"], row["chair"]
        if row.get("outcome") in {"partial", "nothing"}:
            stalled[key] += 1
        else:
            stalled[key] = 0
    cands = [(sum(counts.get(ident, Counter()).values()), chairs.index(chair), ident, title, chair,
              why)
             for ident, title, chair, why in rows
             if chair in chairs and ident not in claimed
             and (ident == target if target else ident not in skip and stalled[ident, chair] < 2)]
    if not cands:
        return None
    _, _, ident, title, chair, why = min(cands)
    issue = int(ident[1:]) if ident.startswith("#") else issue_of.get(ident)
    return {"target": ident, "issue": issue, "chair": chair, "title": title, "why": why}


def claimed_targets(records: list[dict], pulls: list[dict]) -> set[str]:
    """Include contributor PRs, unmerged chair branches and their catalogue aliases."""
    targets = set()
    for pr in pulls:
        targets.update(f"#{n}" for n in bi.closing_issues(pr.get("body") or ""))
        targets.update(f"#{i['number']}" for i in pr.get("closingIssuesReferences", [])
                       if (i.get("repository") or {}).get("nameWithOwner", bi.REPO) == bi.REPO)
        m = re.match(r"^(?:formalizer|prover|builder|referee) on (#\d+|MF-OP-\d+):",
                     pr["title"], re.I)
        if m:
            targets.add(m[1].upper())
    for r in records:
        if f"#{r.get('issue_number')}" in targets:
            targets.add(r["id"])
    return targets


def open_pulls() -> list[dict]:
    """Ask GitHub about manually linked issues too, including on older gh clients."""
    query = """query($owner:String!, $name:String!, $endCursor:String) {
      repository(owner:$owner, name:$name) {
        pullRequests(first:50, after:$endCursor, states:OPEN) {
          pageInfo { hasNextPage endCursor }
          nodes { title body headRefName isCrossRepository
            closingIssuesReferences(first:100) {
              pageInfo { hasNextPage }
              nodes { number repository { nameWithOwner } }
            }
          }
        }
      }
    }"""
    owner, name = bi.REPO.split("/")
    out = subprocess.check_output(
        ["gh", "api", "graphql", "--paginate", "-f", f"owner={owner}", "-f", f"name={name}",
         "-f", f"query={query}", "--jq", ".data.repository.pullRequests.nodes[] | @json"],
        text=True)
    pulls = [json.loads(line) for line in out.splitlines() if line.strip()]
    for pr in pulls:
        refs = pr["closingIssuesReferences"]
        if refs["pageInfo"]["hasNextPage"]:
            raise ValueError("too many linked issues on an open pull request")
        pr["closingIssuesReferences"] = refs["nodes"]
    return pulls


def pending_attempts(log: list[dict], pulls: list[dict]) -> list[dict]:
    """The log PR carries rows that have not reached the runner's checkout yet."""
    if not any(pr["headRefName"] == "catedra/log" and not pr["isCrossRepository"]
               for pr in pulls):
        return log
    text = subprocess.check_output(
        ["gh", "api", "-H", "Accept: application/vnd.github.raw+json",
         f"repos/{bi.REPO}/contents/{ATTEMPTS}?ref=catedra/log"], text=True)
    return log + [row for row in map(json.loads, text.splitlines()) if row not in log]


def brief(item: dict, model: str) -> str:
    """The task a headless chair is given. The chair's own rules are its agent file
    (`.claude/agents/<chair>.md`); this adds only what a runner run needs."""
    issue = f"#{item['issue']}" if item.get("issue") else "(no issue)"
    record = (" It is a library issue, not a catalogue record: follow your agent file's section "
              "\"On a library issue\"." if item["target"].startswith("#") else
              f" It is the catalogue record {item['target']}: read it with "
              f"`python3 -m tools.verify.catedra status {item['target']}`.")
    proof = ""
    if item["chair"] == "prover":
        proof = f"""
The original Frontier statements are fixed by the assignment {json.dumps(item.get('obligations', {}))}.
Use the same proposition under a public library name for each target. Before writing a proof,
identify a plausible weaker claim that would fail the financial use. Trace the existing objects
and consumers. Test the public theorem through import MathFinLib with a downstream example in
MathFinLibTest. Use a full corpus entry citing it, and move its original label to the theorem in
MathFinLib/Blueprint.lean. The verifier compares elaborated propositions and checks axioms.
The runner refreshes the generated audit, node export, rendered blueprint, metadata and ledger.
If the assigned theorem is still open, report partial. A helper, reduction or conditional theorem
does not settle a stronger assignment. Disclose any change to the meaning of a definition.
"""
    return f"""Work issue {issue}, "{item['title']}", as the cátedra's {item['chair']}.{record}
Why you: {item['why']}.
{proof}
You run headless on a GitHub runner, alone, with the library built. Read the issue and its
comments (`gh issue view {item['issue']} --comments`) and start from the last attempt. Check Lean
with `scripts/lean-check-shared.sh <file>`. Give it the repository-relative path of a library or
Frontier module to build it for downstream imports. Scratch files are elaborated once. Do not run
`lake build` of the whole library or dispatch workflows. Partial attempts leave a note on the issue
and in the attempt log. Their edits will not become a pull request. Say which claim remains open.

Leave your work in the working tree. Do not commit, push, open a pull request or post a comment:
the workflow does that from what you leave. Before you stop, write two files at the repository
root:
- `{REPORT}`: {{"outcome": one of {", ".join(OUTCOMES)}, "note": one or two factual sentences
  on what this run produced or where it stopped}};
- `{COMMENT}`: your comment for the issue. Its first line is
  "{item['chair'].capitalize()} chair, model: {model}." Then what you did, what is proved and
  what is not, and where the next attempt should start. Plain prose; claim nothing the Lean does
  not prove.
"""


def log_row(chair: str, model: str | None, target: str, issue: int | None, outcome: str,
            note: str, tokens: int | None = None, link: str | None = None,
            when: date | None = None) -> dict:
    """One attempt-log row, dated today unless `when` is given."""
    return {"date": (when or date.today()).isoformat(), "chair": chair, "model": model,
            "target": target, "issue": issue, "outcome": outcome, "tokens": tokens,
            "link": link, "note": note}


def ending(result: dict | None, report: dict | None) -> dict:
    """How a chair's run ended, from `claude -p`'s JSON result and the chair's report: the
    `outcome` and `note` to log, the `tokens` it used, and `keep`, whether its work and comment
    are delivered.

    Only a successful run may report. Partial edits stay out of the library. A timeout is a
    real attempt: it is logged as `nothing`, and its unreported edits and comment are dropped.
    Anything else (no result, a crash, a malformed report, a run that ended without reporting)
    raises `ValueError`, and the runner delivers nothing and fails: a run the machinery broke is
    not a result (the foundry logged fourteen crashes as `max_rounds`, 2026-09-27)."""
    result = result if isinstance(result, dict) else {}
    usage = result.get("usage") or {}
    tokens = sum(usage.get(k) or 0 for k in ("input_tokens", "output_tokens",
                                             "cache_creation_input_tokens",
                                             "cache_read_input_tokens")) or None
    if result.get("subtype") == "error_max_turns":
        return {"outcome": "nothing", "tokens": tokens, "keep": False,
                "note": f"The chair used its turn budget ({result.get('num_turns')} turns). "
                        "Its edits were not kept."}
    if not result:
        raise ValueError("the chair left no result: `claude -p` did not run or did not finish")
    if result.get("subtype") != "success" or result.get("is_error") is not False:
        raise ValueError(f"unsuccessful chair run ({result.get('subtype')})")
    if report is not None:
        if not (isinstance(report, dict) and report.get("outcome") in OUTCOMES
                and isinstance(report.get("note"), str) and report["note"].strip()):
            raise ValueError(f"the chair's report is malformed: {json.dumps(report)[:300]}")
        return {"outcome": report["outcome"], "note": report["note"].strip(), "tokens": tokens,
                "keep": report["outcome"] not in {"partial", "nothing", "plan", "gap", "numerics"}}
    raise ValueError(f"the chair ended without a report (subtype {result.get('subtype')}, "
                     f"error {result.get('is_error')}): "
                     f"{str(result.get('result') or '')[:300]}")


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
        if (parked := r.get("parked")) is not None and (
                not isinstance(parked, dict) or set(parked) != {"date", "reason", "comment"}
                or not all(parked.values())):
            out.append(f"{rid}: `parked` needs exactly a date, a reason and the comment URL "
                       "that parks it")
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
    ap.add_argument("cmd", choices=["status", "check", "hash", "next", "pick", "brief", "ending",
                                    "log"])
    ap.add_argument("id", nargs="?", help="a record id; for `brief`, the item file `pick` wrote")
    ap.add_argument("--issues", metavar="FILE",
                    help="`next`, `pick`: ready issues as `gh issue list --json "
                         "number,title,labels,body` (default: ask GitHub)")
    ap.add_argument("--pulls", metavar="FILE", help="open PRs for a local pick with --issues")
    ap.add_argument("--chairs", default=",".join(RUNNER_CHAIRS),
                    help="`pick`: the chairs to pick for, in order of preference")
    ap.add_argument("--target", help="`pick`: this record id or `#<issue>` only; "
                                     "`log`: the run's target")
    for flag in ("chair", "model", "outcome", "note", "link"):
        ap.add_argument(f"--{flag}")
    ap.add_argument("--issue", type=int)
    ap.add_argument("--report", help="`ending`: the chair's report file, if it wrote one")
    ap.add_argument("--tokens", type=int)
    args = ap.parse_args(argv)
    if args.cmd == "ending":
        def read(path: str | None) -> dict | None:
            p = Path(path) if path else None
            if not (p and p.is_file() and p.stat().st_size):
                return None
            try:
                return json.loads(p.read_text(encoding="utf-8"))
            except json.JSONDecodeError as e:
                return {"unparsable": f"{p}: {e}"}
        if not args.id:
            ap.error("ending needs the result file")
        try:
            print(json.dumps(ending(read(args.id), read(args.report)), ensure_ascii=False))
        except ValueError as e:
            print(f"not delivered: {e}", file=sys.stderr)
            return 1
        return 0
    records, log = rp.load(), load_attempts()
    if args.cmd == "brief":
        if not args.id or not args.model:
            ap.error("brief needs the item file and --model")
        print(brief(json.loads(Path(args.id).read_text(encoding="utf-8")), args.model), end="")
        return 0
    if args.cmd == "log":
        row = log_row(args.chair, args.model, args.target, args.issue, args.outcome, args.note,
                      args.tokens, args.link)
        errs = attempt_problems([row], records)
        if errs:
            ap.error("; ".join(e.split(": ", 1)[1] for e in errs))
        with ATTEMPTS.open("a", encoding="utf-8") as f:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
        return 0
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
    if args.cmd == "pick":
        chairs = tuple(args.chairs.split(","))
        if not set(chairs) <= set(CHAIRS):
            ap.error(f"--chairs: chairs are {', '.join(CHAIRS)}")
        issues = (json.loads(Path(args.issues).read_text(encoding="utf-8")) if args.issues
                  else ready_issues())
        if args.issues:
            pulls = json.loads(Path(args.pulls).read_text()) if args.pulls else []
        else:
            pulls = open_pulls()
            log = pending_attempts(log, pulls)
        nodes, stated = bi.load_nodes(), bi.connector_names()
        rows = work_items(records, issues, log, nodes, stated)
        from .proof_obligation import assignment
        skip = paper_work(records, issues, nodes, stated)
        unavailable = claimed_targets(records, pulls)
        while item := pick(records, rows, log, chairs, args.target, skip, unavailable):
            if item["chair"] != "prover":
                break
            obligations = assignment(item, records, issues, nodes)
            if obligations and set(obligations.values()) <= stated:
                item["obligations"] = obligations
                break
            print(f"{item['target']} has no complete Frontier assignment for the runner",
                  file=sys.stderr)
            unavailable.add(item["target"])
        if item is None:
            print(f"nothing for {', '.join(chairs)}"
                  + (f" at {args.target}" if args.target else ""), file=sys.stderr)
            return 3
        print(json.dumps(item, ensure_ascii=False))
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
