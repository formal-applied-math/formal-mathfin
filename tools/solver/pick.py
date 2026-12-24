"""List the issues an agent can take now, best first. Run with a private folder of earlier work to skip those."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

from tools.verify import blueprint_issues as bi

TAKEN = {"status:in-progress", "tracking", "open-problem"}
MAINTAINER = "raphaelrrcoelho"
SIZE = {"difficulty:good-first": 0, "difficulty:small": 0, "difficulty:medium": 1}


def closes(body: str) -> set[int]:
    """The issues that merging a pull request with this text closes."""
    return {int(n) for n in bi._CLOSES.findall(body)}


def ready(issues: list[bi.Issue], nodes: dict[str, bi.Node], claimed: set[int]) -> list[tuple[bi.Issue, int]]:
    """An open issue whose nodes are unproved, stand on proved ones and belong to nobody yet."""
    working = {label for i in issues if i.is_pr and i.state == "open" for label in i.nodes}
    closing = {n for i in issues if i.is_pr and i.state == "open" for n in closes(i.body)}
    rows = []
    for i in issues:
        mine = [nodes.get(label) for label in i.nodes]
        if (i.is_pr or i.state != "open" or not mine or i.number in claimed | closing or i.labels & TAKEN
                or any(x.startswith("status:blocked") for x in i.labels) or working & set(i.nodes)
                or any(n is None or n.status != "frontier" for n in mine)
                or any(nodes[u].status == "frontier" for n in mine for u in n.uses if u in nodes and u not in i.nodes)):
            continue
        rows.append((i, sum(bool(set(n.uses) & set(i.nodes)) for n in nodes.values() if n.status == "frontier")))
    size = lambda i: min((SIZE[x] for x in i.labels if x in SIZE), default=2)  # noqa: E731
    return sorted(rows, key=lambda r: (size(r[0]), -r[1], r[0].number))


def free(home: Path | None = None) -> list[tuple[bi.Issue, int]]:
    """Only the maintainer's own issues. Anybody can open one, and its text goes to an agent."""
    raw = json.loads(subprocess.check_output(["gh", "issue", "list", "--repo", bi.REPO, "--limit", "500", "--json",
                                              "number,assignees,author"], timeout=300))
    away = {r["number"] for r in raw if r["assignees"] or r["author"]["login"] != MAINTAINER}
    if home:
        away |= {int(p.name) for p in home.iterdir() if p.name.isdigit()}
    return ready(bi.fetch_issues(), bi.load_nodes(), away)


def main() -> int:
    for issue, unlocks in free(Path(sys.argv[1]) if len(sys.argv) > 1 else None):
        size = next((x.partition(":")[2] for x in issue.labels if x.startswith("difficulty:")), "-")
        print(f"#{issue.number:<5}{size:<8}unlocks {unlocks}  {issue.title}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
