"""The blueprint and the issue tracker stay connected, in both directions.

The blueprint is the map of the whole program (docs/specs/2026-11-05-library-practices-design.md
§7). Its nodes come from two places: the ``@[blueprint]`` tags in ``MathFinLib/Blueprint.lean``
(exported to ``docs/blueprint_nodes.json`` — results with a Lean proof) and
``docs/blueprint_frontier.toml`` (frontier results: stated, not yet formalized). The link
between a node and its issues is stored once, in the issue: a body line

    Blueprint: thm:dalang-morton-willinger, thm:continuous-ftap

names the node(s) the issue (or pull request) advances; words around the labels are explanation.
Every other view — the node's issue list in ``docs/blueprint.md``, the bot comment — is derived
from that line, so there is no second copy to drift.

The invariants, checked by ``check``:

1. every open issue labelled ``type:proof``, ``type:research``, ``open-problem`` or
   ``frontier`` names at least one node (``tracking`` umbrellas are exempt);
2. every name in a ``Blueprint:`` line is a node. An open pull request may name a node it
   adds: that node exists only on its branch, so the pull request's own build checks the name
   (``--pr``). An open issue may name a node that the frontier of an open pull request plans: the
   node arrives when that pull request merges;
3. every frontier node is named by at least one open issue — a frontier result nobody is
   working towards is not on the program, and one whose issues all closed has either been
   delivered (tag it in ``MathFinLib/Blueprint.lean`` and delete the frontier entry) or dropped;
4. every proved MathFinLib node is named by at least one issue or pull request, open or closed:
   its delivery record;
5. a retired label (``docs/blueprint_retired.toml``: a waypoint folded into a landmark) is named
   by no open issue or pull request, only by closed ones as history; it is never also a
   live node, and what it folded into is one;
6. every open issue naming nodes carries exactly the taxonomy labels its nodes derive: an
   ``area:<cell>`` label for each node's cell and a ``family:<family>`` label for each node's
   model family (``docs/taxonomy.toml``; a Lean node's cell and family are its module's, a
   frontier node's are its ``area`` and ``family``). Nobody sets them by hand: ``labels
   --apply`` (blueprint-sync, on every issue event) writes them. An issue an open pull request
   closes is skipped: delivering a frontier node can move its cell, and main relabels the issue
   from the merged tree.

    python3 -m tools.verify.blueprint_issues check            # all issues, via `gh api`
    python3 -m tools.verify.blueprint_issues check --issues issues.json
    python3 -m tools.verify.blueprint_issues comment 412      # bot comment on one issue
    python3 -m tools.verify.blueprint_issues labels --apply   # derive area:/family: labels
    python3 -m tools.verify.blueprint_issues labels 412 --apply

Host-side; reads GitHub through the ``gh`` CLI (``GH_TOKEN`` in CI).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tomllib
from dataclasses import dataclass, field
from functools import cache
from pathlib import Path

from . import taxonomy

REPO = "formal-applied-math/mathfinlib"
NODES_JSON = Path("docs/blueprint_nodes.json")
FRONTIER_TOML = Path("docs/blueprint_frontier.toml")
RETIRED_TOML = Path("docs/blueprint_retired.toml")

MATH_LABELS = frozenset({"type:proof", "type:research", "open-problem", "frontier"})
EXEMPT_LABELS = frozenset({"tracking"})

# `Blueprint: a, b` at the start of a line; tolerate markdown bold and list bullets.
_CLOSES = re.compile(r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s+#(\d+)", re.I)
_LINE = re.compile(r"^[\s>*-]*\**blueprint\**\s*:\**\s*(.+?)\s*$", re.I | re.M)
_NODE_LABEL = re.compile(r"^(?:thm|def|lem|cor|prop):[a-z0-9][a-z0-9-]*$")
# what a line names: any `kind:name`, well-formed or not, so that a misspelt label is reported
_NAMED = re.compile(r"(?<![\w:])(?:thm|def|lem|cor|prop):[^\s,;`*()\[\]]+")

MARKER = "<!-- blueprint-sync -->"


@dataclass(frozen=True)
class Node:
    label: str
    title: str
    status: str  # proved | upstream | partial | frontier
    uses: tuple[str, ...] = ()
    statement: str = ""
    area: str = ""  # a cell key of docs/taxonomy.toml
    family: str = ""  # a family key of the same file, or ""
    ground: str = ""  # frontier only: the upstream material a Mathlib-only result builds on
    core: tuple[str, ...] = ()  # frontier only: corpus entries already proving part of it
    lean: str = ""  # frontier only: the connector's statement in MathFinLibFrontier/, if stated


@dataclass(frozen=True)
class Retired:
    label: str
    folded_into: str  # the surviving node (a live node or a frontier label)
    reason: str = ""


@dataclass
class Issue:
    number: int
    title: str
    state: str  # open | closed
    labels: frozenset[str]
    body: str
    is_pr: bool = False
    nodes: list[str] = field(default_factory=list)
    author: str = ""
    assigned: bool = False

    def __post_init__(self) -> None:
        self.nodes = named_nodes(self.body)

    @property
    def must_name_node(self) -> bool:
        return (not self.is_pr and self.state == "open" and bool(self.labels & MATH_LABELS)
                and not self.labels & EXEMPT_LABELS)


def named_nodes(body: str | None) -> list[str]:
    out: list[str] = []
    for m in _LINE.finditer(body or ""):
        for name in _NAMED.findall(m.group(1)):
            name = name.rstrip(".:")
            # the templates' unfilled placeholder (`thm:<node-label>`) names nothing
            if "<" not in name and name not in out:
                out.append(name)
    return out


# ------------------------------------------------------------------ nodes

def _lean_status(n: dict) -> str:
    # same classes as tools/blueprint_render.py
    if not n.get("leanOk", True):
        return "partial"
    if not n.get("module", "").startswith("MathFinLib"):
        return "upstream"
    return "proved"


def load_frontier(path: Path = FRONTIER_TOML) -> list[Node]:
    data = tomllib.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
    return [Node(label=r["label"], title=r["title"], status="frontier",
                 uses=tuple(r.get("uses", ())), statement=r.get("statement", ""),
                 area=r.get("area", ""), family=r.get("family", ""), ground=r.get("ground", ""),
                 core=tuple(r.get("core", ())), lean=r.get("lean", ""))
            for r in data.get("node", [])]


def load_retired(path: Path = RETIRED_TOML) -> dict[str, Retired]:
    data = tomllib.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
    return {r["label"]: Retired(r["label"], r["folded_into"], r.get("reason", ""))
            for r in data.get("retired", [])}


def load_nodes(nodes_json: Path = NODES_JSON, frontier: Path = FRONTIER_TOML,
               retired: Path = RETIRED_TOML) -> dict[str, Node]:
    """The live nodes: the exported Lean tags (a retired label is never one, even in an export
    older than its retirement) and the frontier."""
    gone = load_retired(retired)
    nodes: dict[str, Node] = {}
    for n in json.loads(nodes_json.read_text(encoding="utf-8")):
        if n["label"] in gone:
            continue
        module = n.get("module", "")
        nodes[n["label"]] = Node(label=n["label"], title=n.get("title") or n["label"],
                                 status=_lean_status(n), uses=tuple(n.get("uses", ())),
                                 area=taxonomy.cell_of(module) or "",
                                 family=taxonomy.family_of(module) or "")
    for n in load_frontier(frontier):
        if n.label in nodes:
            raise ValueError(f"frontier node {n.label} is also a Lean-tagged node")
        if n.label in gone:
            raise ValueError(f"frontier node {n.label} is also a retired label")
        nodes[n.label] = n
    return nodes


def grows_from_wood(label: str, nodes: dict[str, Node]) -> bool:
    """Whether following `uses` from a node reaches a Lean-backed node, or a frontier node that
    declares its upstream `ground`. Frontier-only chains count when they end in the wood."""
    seen: set[str] = set()
    stack = [label]
    while stack:
        n = nodes.get(stack.pop())
        if n is None or n.label in seen:
            continue
        seen.add(n.label)
        if n.status != "frontier" or n.ground:
            return True
        stack.extend(n.uses)
    return False


CONNECTORS_DIR = Path("MathFinLibFrontier")
_CONNECTOR = re.compile(r"^theorem\s+([^\s:({\[]+)", re.M)


def connector_names(root: Path = CONNECTORS_DIR) -> set[str]:
    """The theorems stated in the connector library, by full name (each file's `namespace`
    lines are not used: connectors are written with their full name, `MathFinLibFrontier.x`)."""
    return {m.group(1) for p in sorted(root.rglob("*.lean"))
            for m in _CONNECTOR.finditer(p.read_text(encoding="utf-8"))}


def connector_problems(nodes: dict[str, Node], stated: set[str] | None = None) -> list[str]:
    """Every connector theorem is named by exactly one frontier node's `lean`, and every `lean`
    names a connector theorem."""
    stated = connector_names() if stated is None else stated
    out = []
    named: dict[str, list[str]] = {}
    for n in nodes.values():
        if n.lean:
            named.setdefault(n.lean, []).append(n.label)
            if n.lean not in stated:
                out.append(f"frontier node `{n.label}`: `lean` names `{n.lean}`, which is not a "
                           "theorem of MathFinLibFrontier/")
    for name in sorted(stated):
        labels = named.get(name, [])
        if len(labels) != 1:
            out.append(f"connector `{name}` is named by {len(labels)} frontier nodes "
                       f"({', '.join(labels) or 'none'}); it needs exactly one")
    return out


def frontier_problems(nodes: dict[str, Node],
                      corpus_status: dict[str, str] | None = None) -> list[str]:
    """Static checks of the frontier file (no network): label shape, `uses` resolve, every node
    grows from the proved blueprint, and `core` names corpus entries that prove something."""
    if corpus_status is None and any(n.core for n in nodes.values()):
        from .corpus import iter_entries
        corpus_status = {t["id"]: t.get("metadata", {}).get("formalization_status", "")
                         for _, t in iter_entries()}
    out = []
    for n in nodes.values():
        if n.status != "frontier":
            continue
        if not _NODE_LABEL.match(n.label):
            out.append(f"frontier node `{n.label}`: label must look like `thm:kebab-case`")
        if not n.statement.strip():
            out.append(f"frontier node `{n.label}`: missing `statement`")
        for u in n.uses:
            if u not in nodes:
                out.append(f"frontier node `{n.label}`: uses unknown node `{u}`")
        if not any(grows_from_wood(u, nodes) for u in n.uses) and not n.ground:
            out.append(f"frontier node `{n.label}`: its `uses` reach no proved node; name the "
                       "proved result it builds on, or say in `ground` what Mathlib material it "
                       "draws on")
        for c in n.core:
            status = (corpus_status or {}).get(c)
            if status is None:
                out.append(f"frontier node `{n.label}`: `core` names unknown corpus entry `{c}`")
            elif status not in ("full", "reduced_core"):
                out.append(f"frontier node `{n.label}`: `core` entry `{c}` is {status}, "
                           "not a proof")
    return out


def retired_problems(retired: dict[str, Retired], nodes: dict[str, Node]) -> list[str]:
    """Static checks of the retired file (no network): a retired label is not a live node, and it
    folded into one."""
    out = []
    for r in retired.values():
        if r.label in nodes:
            out.append(f"retired label `{r.label}` is also a live node")
        if r.folded_into not in nodes:
            out.append(f"retired label `{r.label}` folded into `{r.folded_into}`, "
                       "which is not a node")
    return out


# ------------------------------------------------------------------ issues

def fetch_issues(repo: str = REPO) -> list[Issue]:
    """Every issue and pull request, open and closed (the REST issues endpoint lists both)."""
    return _fetch("--paginate", f"repos/{repo}/issues?state=all&per_page=100",
                  "--jq", f".[] | {_FIELDS}")


def fetch_issue(repo: str, number: int) -> list[Issue]:
    """One issue, by one request: what is wrong with an issue is read off that issue alone."""
    return _fetch(f"repos/{repo}/issues/{number}", "--jq", _FIELDS)


_FIELDS = ("{number, title, state, body, labels: [.labels[].name], "
           "is_pr: (.pull_request != null), author: .user.login, assigned: (.assignees | length > 0)}")


def _fetch(*args: str) -> list[Issue]:
    got = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if got.returncode:  # GitHub's reason (often its hourly request limit), not a bare traceback
        raise SystemExit(f"gh api failed: {got.stderr.strip()}")
    return [_issue(json.loads(line)) for line in got.stdout.splitlines() if line.strip()]


def _issue(r: dict) -> Issue:
    return Issue(number=r["number"], title=r["title"], state=r["state"],
                 labels=frozenset(r.get("labels", ())), body=r.get("body") or "",
                 is_pr=r.get("is_pr", False), author=r.get("author") or "", assigned=r.get("assigned", False))


def load_issues(path: str | Path) -> list[Issue]:
    return [_issue(r) for r in json.loads(Path(path).read_text(encoding="utf-8"))]


# ------------------------------------------------------------------ taxonomy labels

AREA, FAMILY = "area:", "family:"


def taxonomy_labels() -> dict[str, tuple[str, str]]:
    """Every label the taxonomy defines: name -> (color, description). One ``area:`` label
    per cell, coloured by its part (roots, the trunk, each limb); one ``family:`` label per
    model family."""
    part_color = {"probability": "c5def5", "statistics": "c5def5", "market": "d4c5f9",
                  "valuation": "1d76db", "choice": "0e8a16", "risk": "b60205"}
    out = {f"{AREA}{k}": (part_color.get(taxonomy.part_of(k), "ededed"),
                          _short(f"{taxonomy.label(k)}: {c['blurb']}"))
           for k, c in taxonomy.cells().items()}
    out |= {f"{FAMILY}{k}": ("fbca04", _short(f"{f['title']}: {f.get('blurb', '')}"))
            for k, f in taxonomy.families().items()}
    return out


def _short(text: str, limit: int = 100) -> str:  # GitHub caps a label description at 100
    text = " ".join(text.split()).rstrip(": ")
    return text if len(text) <= limit else text[:limit - 1].rstrip() + "…"


def is_taxonomy_label(name: str) -> bool:
    return (name.startswith(AREA) and name[len(AREA):] in taxonomy.cells()) or (
        name.startswith(FAMILY) and name[len(FAMILY):] in taxonomy.families())


def derived_labels(issue: Issue, nodes: dict[str, Node]) -> frozenset[str]:
    """The area:/family: labels an issue's nodes give it."""
    out: set[str] = set()
    for label in issue.nodes:
        n = nodes.get(label)
        if n is None:
            continue
        if n.area:
            out.add(AREA + n.area)
        if n.family:
            out.add(FAMILY + n.family)
    return frozenset(out)


def label_drift(issue: Issue, nodes: dict[str, Node]) -> tuple[set[str], set[str]]:
    """(labels to add, labels to remove) to bring an issue's taxonomy labels in line. Closed
    issues get them too, so a cell's history is one filter; only open ones are checked."""
    if issue.is_pr or not issue.nodes:
        return set(), set()
    if any(label not in nodes for label in issue.nodes):
        # it names a node this tree does not have yet (an open pull request adds it): the
        # labels are that branch's to derive, so they are neither added nor removed here
        return set(), set()
    want = derived_labels(issue, nodes)
    have = {name for name in issue.labels if is_taxonomy_label(name)}
    return set(want - have), have - want


# ------------------------------------------------------------------ the check

@dataclass(frozen=True)
class Problem:
    message: str
    issue: int | None = None  # the issue to comment on, when one is at fault
    drift: bool = False  # label drift: blueprint-sync on main repairs it from main's tree


def check(issues: list[Issue], nodes: dict[str, Node],
          corpus_status: dict[str, str] | None = None,
          retired: dict[str, Retired] | None = None,
          connectors: set[str] | None = None, own_pr: int | None = None,
          planned: set[str] = frozenset()) -> list[Problem]:
    """``connectors``: the theorems of the connector library (``connector_names()``); none when
    omitted, like ``retired``, so a fixture is not read against the repository's files.
    ``own_pr``: the open pull request whose tree this is, so the names it uses are checked here.
    ``planned``: the frontier labels of the open pull requests (``planned_in_open_prs``)."""
    retired = retired or {}
    problems = [Problem(m) for m in frontier_problems(nodes, corpus_status)]
    problems += [Problem(m) for m in connector_problems(nodes, connectors or set())]
    problems += [Problem(m) for m in retired_problems(retired, nodes)]
    open_named: dict[str, list[int]] = {}
    any_named: dict[str, list[int]] = {}
    # an issue an open pull request closes takes its labels from that branch's tree once it
    # merges (blueprint-sync relabels it from main), so its drift here is the branch's, not a fault
    closing = {int(k) for i in issues if i.is_pr and i.state == "open"
               for k in _CLOSES.findall(i.body)}
    for i in issues:
        for label in i.nodes:
            if label in retired and label not in nodes:
                # a closed issue or pull request naming a folded label is history
                if i.state == "open":
                    problems.append(Problem(
                        f"#{i.number} names `{label}`, which was folded into "
                        f"`{retired[label].folded_into}`: name that node instead", i.number))
                continue
            if label not in nodes:
                if i.is_pr and i.state == "open" and i.number != own_pr:
                    continue  # a node the PR itself adds: its own build checks it on its branch
                if not i.is_pr and i.state == "open" and waits_for_pr(i, nodes, planned):
                    continue  # the node reaches this tree when that pull request merges
                problems.append(Problem(
                    f"#{i.number} names `{label}`, which is not a blueprint node", i.number))
                continue
            any_named.setdefault(label, []).append(i.number)
            if i.state == "open" and not i.is_pr:
                open_named.setdefault(label, []).append(i.number)
        if i.must_name_node and not i.nodes:
            problems.append(Problem(
                f"#{i.number} ({i.title}) is open math work but names no blueprint node",
                i.number))
        live = i.state == "open" and i.number not in closing
        add, drop = label_drift(i, nodes) if live else ((), ())
        if add or drop:
            problems.append(Problem(
                f"#{i.number}: its nodes give it the labels "
                f"{', '.join(sorted(derived_labels(i, nodes))) or '(none)'}; "
                f"add {', '.join(sorted(add)) or 'nothing'}, remove "
                f"{', '.join(sorted(drop)) or 'nothing'} (`blueprint_issues labels --apply`)",
                drift=True))
    for n in nodes.values():
        if n.status in ("frontier", "partial") and n.label not in open_named:
            closed = any_named.get(n.label, [])
            why = (f"its issues ({', '.join(f'#{k}' for k in closed)}) are all closed: tag the "
                   "delivered declaration in MathFinLib/Blueprint.lean and remove the frontier "
                   "entry, or reopen") if closed else "no open issue names it"
            problems.append(Problem(f"{n.status} node `{n.label}`: {why}"))
        if n.status == "proved" and n.label not in any_named:
            problems.append(Problem(
                f"proved node `{n.label}` is named by no issue or pull request "
                "(add `Blueprint: {0}` to the issue that delivered it)".format(n.label)))
    return problems


def issues_url(label: str, repo: str = REPO) -> str:
    """The live list of issues and pull requests naming a node (GitHub search, no snapshot)."""
    from urllib.parse import quote

    return f"https://github.com/{repo}/issues?q=" + quote(f'"{label}" in:body')


def comment_body(issue: Issue, problems: list[Problem]) -> str:
    mine = [p.message for p in problems if p.issue == issue.number]
    if not mine:
        return (f"{MARKER}\nthanks — this issue is connected to the blueprint "
                f"({', '.join(f'`{n}`' for n in issue.nodes)}).")
    lines = [MARKER,
             "this issue needs a link to the blueprint, the program's map "
             "([docs/blueprint.md](https://github.com/formal-applied-math/mathfinlib/blob/main/docs/blueprint.md)).", ""]
    lines += [f"- {m}" for m in mine]
    lines += ["", "add a line to the issue body naming the node(s) it advances, e.g.",
              "", "```", "Blueprint: thm:continuous-ftap", "```", "",
              "if the result is not on the blueprint yet, add a frontier node to "
              "`docs/blueprint_frontier.toml` in the PR that starts the work."]
    return "\n".join(lines)


def planned_in_open_prs(repo: str) -> set[str]:
    """New frontier and proved labels in open PRs against main, relative to each merge base."""
    def api(*args: str) -> str:
        return subprocess.run(["gh", "api", *args], check=True, capture_output=True, text=True).stdout

    @cache
    def labels_at(revision: str) -> set[str]:
        def raw(path: Path) -> str:
            return api("-H", "Accept: application/vnd.github.raw+json",
                       f"repos/{repo}/contents/{path}?ref={revision}")
        compiled = json.loads(raw(NODES_JSON))
        return {n["label"] for n in compiled} | frontier_labels(raw(FRONTIER_TOML))

    refs = api("--paginate", f"repos/{repo}/pulls?state=open&base=main&per_page=100",
               "--jq", ".[] | [.base.sha, .head.sha] | @tsv")
    added: set[str] = set()
    for row in refs.splitlines():
        base, head = row.split("\t")
        try:
            common = api(f"repos/{repo}/compare/{base}...{head}?per_page=1",
                         "--jq", ".merge_base_commit.sha").strip()
            added.update(labels_at(head) - labels_at(common))
        except (ValueError, KeyError, TypeError):
            print(f"Ignoring incomplete blueprint data on the PR at {head}.", file=sys.stderr)
        except subprocess.CalledProcessError as exc:
            if "HTTP 404" not in (exc.stderr or ""):
                raise
            print(f"No comparable blueprint files on the PR at {head}.", file=sys.stderr)
    return added


def frontier_labels(text: str) -> set[str]:
    """The node labels in a comparable frontier snapshot."""
    return {n["label"] for n in tomllib.loads(text).get("node", [])}


def waits_for_pr(issue: Issue, nodes: dict[str, Node], planned: set[str]) -> bool:
    """Every node the issue names is on this tree or planned by an open pull request, and at least
    one is only planned there."""
    missing = [label for label in issue.nodes if label not in nodes]
    return bool(missing) and all(label in planned for label in missing)


def _upsert_comment(repo: str, number: int, body: str, resolved: bool) -> None:
    raw = subprocess.run(
        ["gh", "api", "--paginate", f"repos/{repo}/issues/{number}/comments",
         "--jq", f'.[] | select(.body | startswith("{MARKER}")) | .id'],
        check=True, capture_output=True, text=True).stdout.split()
    if raw:
        subprocess.run(["gh", "api", "-X", "PATCH",
                        f"repos/{repo}/issues/comments/{raw[0]}", "-f", f"body={body}"],
                       check=True, capture_output=True)
    elif not resolved:  # never post a comment only to say all is well
        subprocess.run(["gh", "api", "-X", "POST", f"repos/{repo}/issues/{number}/comments",
                        "-f", f"body={body}"], check=True, capture_output=True)


def _gh(*args: str) -> None:
    subprocess.run(["gh", "api", *args], check=True, capture_output=True)


def _drop_label(repo: str, number: int, name: str) -> None:
    """Remove a label from an issue. A merge that closes an issue starts two syncs, one for the push
    and one for the issue, so the label may be gone already; that is no failure."""
    from urllib.parse import quote

    cmd = ["gh", "api", "-X", "DELETE",
           f"repos/{repo}/issues/{number}/labels/{quote(name, safe='')}"]
    done = subprocess.run(cmd, capture_output=True, text=True)
    if done.returncode and "HTTP 404" not in done.stderr:
        raise subprocess.CalledProcessError(done.returncode, cmd, done.stdout, done.stderr)


def apply_labels(repo: str, issues: list[Issue], nodes: dict[str, Node], *,
                 dry_run: bool) -> int:
    """Create the taxonomy's labels that GitHub lacks, then set each open issue's area:/family:
    labels to the ones its nodes derive. Returns the number of issues changed."""
    if not dry_run:
        existing = set(subprocess.run(
            ["gh", "api", "--paginate", f"repos/{repo}/labels?per_page=100", "--jq",
             ".[].name"], check=True, capture_output=True, text=True).stdout.split("\n"))
        for name, (color, desc) in taxonomy_labels().items():
            if name not in existing:
                _gh("-X", "POST", f"repos/{repo}/labels", "-f", f"name={name}",
                    "-f", f"color={color}", "-f", f"description={desc}")
    changed = 0
    for i in issues:
        add, drop = label_drift(i, nodes)
        if not (add or drop):
            continue
        changed += 1
        print(f"#{i.number}: +{sorted(add)} -{sorted(drop)}")
        if dry_run:
            continue
        if add:
            _gh("-X", "POST", f"repos/{repo}/issues/{i.number}/labels",
                *[a for name in sorted(add) for a in ("-f", f"labels[]={name}")])
        for name in sorted(drop):
            _drop_label(repo, i.number, name)
    return changed


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.blueprint_issues")
    ap.add_argument("cmd", choices=["check", "comment", "labels"])
    ap.add_argument("number", nargs="?", type=int, help="issue number (comment; labels)")
    ap.add_argument("--issues", help="issues JSON instead of fetching with gh")
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", REPO))
    ap.add_argument("--apply", action="store_true", help="labels: write them (else dry run)")
    ap.add_argument("--branch", action="store_true",
                    help="check: a branch's tree, so label drift is reported, not a failure "
                         "(labels follow main's tree; blueprint-sync relabels at merge)")
    ap.add_argument("--pr", type=int,
                    help="check: the open pull request this tree belongs to; its names must be nodes")
    args = ap.parse_args(argv)

    nodes = load_nodes()
    if args.issues:
        issues = load_issues(args.issues)
    elif args.number is not None:
        issues = fetch_issue(args.repo, args.number)
    else:
        issues = fetch_issues(args.repo)

    if args.cmd == "labels":
        if args.number is not None:
            issues = [i for i in issues if i.number == args.number]
        apply_labels(args.repo, issues, nodes, dry_run=not args.apply)
        return 0

    retired = load_retired()
    unknown = any(label not in nodes and label not in retired
                  for i in issues if i.state == "open" and not i.is_pr for label in i.nodes)
    planned = planned_in_open_prs(args.repo) if unknown and not args.issues else set()
    problems = check(issues, nodes, retired=retired, connectors=connector_names(),
                     own_pr=args.pr, planned=planned)

    if args.cmd == "comment":
        if args.number is None:
            ap.error("comment needs an issue number")
        issue = next((i for i in issues if i.number == args.number), None)
        if issue is None or issue.is_pr:
            return 0
        mine = [p for p in problems if p.issue == issue.number]
        if waits_for_pr(issue, nodes, planned):
            print(f"#{issue.number} names a node that an open pull request adds")
            return 0
        if issue.must_name_node or issue.nodes or mine:
            _upsert_comment(args.repo, issue.number, comment_body(issue, problems),
                            resolved=not mine)
        for p in mine:
            print(p.message)
        return 1 if mine else 0

    if args.branch:
        for p in (p for p in problems if p.drift):
            print(f"note (relabelled from main at merge): {p.message}")
        problems = [p for p in problems if not p.drift]
    for p in problems:
        print(p.message)
    n_frontier = sum(n.status == "frontier" for n in nodes.values())
    print(f"blueprint ↔ issues: {len(nodes)} nodes ({n_frontier} frontier), "
          f"{sum(bool(i.nodes) for i in issues)} issues/PRs naming nodes, "
          f"{len(problems)} problem(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
