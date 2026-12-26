"""The blueprint and the issue tracker stay connected.

The network half (every open math issue names a node; every frontier node has an open
issue; every proved node has a delivery record) runs against GitHub in ``build.yml`` and
``blueprint-sync.yml`` (``python3 -m tools.verify.blueprint_issues check``). These tests
pin the checker's logic on fixtures, and check the parts that need no network: the
frontier file is well formed, the exported nodes match the Lean tags, and the generated
block of ``docs/blueprint.md`` is current.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

import pytest

from tools.verify import blueprint_issues as bi

REPO = Path(__file__).resolve().parent.parent


def _issue(number, body="", state="open", labels=("type:proof",), is_pr=False):
    return bi.Issue(number=number, title=f"issue {number}", state=state,
                    labels=frozenset(labels), body=body, is_pr=is_pr)


NODES = {
    "thm:a": bi.Node("thm:a", "A", "proved"),
    "thm:f": bi.Node("thm:f", "F", "frontier", uses=("thm:a",), statement="F holds."),
}


def test_named_nodes_parses_the_line() -> None:
    body = "Some text\n**Blueprint:** `thm:a`, thm:f\nmore"
    assert bi.named_nodes(body) == ["thm:a", "thm:f"]
    assert bi.named_nodes("- Blueprint: thm:a") == ["thm:a"]
    assert bi.named_nodes("no line here") == []
    assert bi.named_nodes("Blueprint: thm:<node-label>") == []  # template placeholder
    # words around the labels explain them (#858); a misspelt label is still a name to report
    assert bi.named_nodes("Blueprint: `thm:a` (now on `MathFinLib.x`, the form) and `thm:f`. "
                          "No new tag: it is placed by its proof.") == ["thm:a", "thm:f"]
    assert bi.named_nodes("Blueprint: thm:a, thm:Not_A_Label.") == ["thm:a", "thm:Not_A_Label"]


def test_an_issue_may_wait_for_the_pull_request_that_adds_its_node() -> None:
    planned = bi.frontier_labels('[[node]]\nlabel = "thm:new"\ntitle = "New"\n')
    assert planned == {"thm:new"}
    with pytest.raises(ValueError):
        bi.frontier_labels("not a frontier file")
    assert bi.waits_for_pr(_issue(1, "Blueprint: thm:f, thm:new"), NODES, planned)
    assert not bi.waits_for_pr(_issue(2, "Blueprint: thm:f"), NODES, planned)  # nothing missing
    assert not bi.waits_for_pr(_issue(3, "Blueprint: thm:new, thm:nope"), NODES, planned)
    # the whole-program check waits as well: the pull request brings the node when it merges
    issues = [_issue(1, "Blueprint: thm:f, thm:new"), _issue(2, "Blueprint: thm:a", state="closed")]
    assert bi.check(issues, NODES, planned=planned) == []
    assert ["`thm:new`" in p.message for p in bi.check(issues, NODES)] == [True]


def test_planned_labels_include_new_proofs_and_exclude_old_branch_content(monkeypatch):
    raw = {"base": {"compiled": ["thm:old"], "frontier": ["thm:promoted"]},
           "head": {"compiled": ["thm:old", "thm:promoted", "thm:new-proof"],
                    "frontier": ["def:new"]}}

    def gh(cmd, **kwargs):
        endpoint = next(a for a in cmd if a.startswith("repos/"))
        if "/pulls?" in endpoint:
            value = "main\tunfinished\nmain\thead\n"
        elif "/compare/" in endpoint:
            value = "base\n"
        elif endpoint.endswith("?ref=unfinished"):
            value = "unfinished edit"
        else:
            path, revision = endpoint.split("?ref=")
            content = raw[revision]
            if path.endswith(str(bi.NODES_JSON)):
                value = json.dumps([{"label": n} for n in content["compiled"]])
            else:
                value = "".join(f'[[node]]\nlabel = "{n}"\n' for n in content["frontier"])
        return subprocess.CompletedProcess(cmd, 0, value, "")

    monkeypatch.setattr(bi.subprocess, "run", gh)
    assert bi.planned_in_open_prs("o/r") == {"thm:new-proof", "def:new"}


def test_a_pr_cannot_claim_a_node_another_branch_plans() -> None:
    issue = _issue(1, "Blueprint: thm:new")
    own = _issue(3, "Blueprint: thm:new", is_pr=True)
    problems = bi.check([issue, own], {}, own_pr=3, planned={"thm:new"})
    assert [p.issue for p in problems] == [3]


def test_connected_program_has_no_problems() -> None:
    issues = [_issue(1, "Blueprint: thm:f"), _issue(2, "Blueprint: thm:a", state="closed")]
    assert bi.check(issues, NODES) == []


def test_each_invariant_fires() -> None:
    msgs = [p.message for p in bi.check([
        _issue(3, "nothing"),                              # open math issue, no node
        _issue(4, "Blueprint: thm:nope"),                  # unknown node
        _issue(5, "Blueprint: thm:f", state="closed"),     # frontier node, only closed issues
        _issue(6, "", labels=("type:proof", "tracking")),  # tracking: exempt
        _issue(7, "", labels=("type:refactor",)),          # not math work: exempt
    ], NODES)]
    assert any(m.startswith("#3 ") for m in msgs)
    assert any("#4 names `thm:nope`" in m for m in msgs)
    assert any("frontier node `thm:f`" in m and "#5" in m for m in msgs)
    assert any("proved node `thm:a`" in m for m in msgs)
    assert not any(m.startswith(("#6 ", "#7 ")) for m in msgs)


def test_a_pull_request_is_a_delivery_record() -> None:
    issues = [_issue(8, "Blueprint: thm:f"), _issue(9, "Blueprint: thm:a", is_pr=True,
                                                    state="closed")]
    assert bi.check(issues, NODES) == []


def test_taxonomy_labels_are_derived_from_the_nodes() -> None:
    nodes = {
        "thm:a": bi.Node("thm:a", "A", "proved", area="valuation/term", family="term"),
        "thm:f": bi.Node("thm:f", "F", "frontier", uses=("thm:a",), statement="F holds.",
                         area="risk/measures"),
    }
    right = _issue(1, "Blueprint: thm:a, thm:f", labels=(
        "type:proof", "area:valuation/term", "family:term", "area:risk/measures", "area:ci"))
    assert bi.check([right], nodes) == []
    wrong = _issue(2, "Blueprint: thm:a, thm:f", labels=("type:proof", "area:risk"))
    assert bi.label_drift(wrong, nodes) == (
        {"area:valuation/term", "family:term", "area:risk/measures"}, {"area:risk"})
    assert [p.drift for p in bi.check([wrong], nodes) if p.message.startswith("#2: ")] == [True]
    # a pull request's build reports drift without failing (`check --branch`); main's sync fixes it
    assert all(p.drift for p in bi.check([wrong], nodes))
    # closed issues are relabelled by `labels --apply` but never fail the check
    closed = _issue(3, "Blueprint: thm:a, thm:f", state="closed")
    assert bi.label_drift(closed, nodes)[0] and bi.check([right, closed], nodes) == []
    # an issue naming a node only an open pull request adds keeps the labels that branch gave it
    pending = _issue(4, "Blueprint: thm:a, thm:new", labels=("type:proof", "area:choice/trading"))
    assert bi.label_drift(pending, nodes) == (set(), set())
    # an issue an open pull request closes is relabelled from the merged tree, not checked here
    delivering = _issue(5, "Blueprint: thm:a\n\ncloses #2", is_pr=True)
    assert bi.check([wrong, delivering], nodes) == []


def test_every_taxonomy_label_fits_github() -> None:
    labels = bi.taxonomy_labels()
    assert all(len(name) <= 50 and len(desc) <= 100 for name, (_, desc) in labels.items())
    assert all(bi.is_taxonomy_label(name) for name in labels)
    assert not bi.is_taxonomy_label("area:ci") and not bi.is_taxonomy_label("area:foundations")


def test_lean_nodes_take_their_module_cell() -> None:
    nodes = bi.load_nodes(REPO / "docs/blueprint_nodes.json", REPO / "docs/blueprint_frontier.toml")
    unplaced = [n.label for n in nodes.values() if n.status != "upstream" and not n.area]
    assert unplaced == []


def test_an_open_pull_request_may_name_the_node_it_adds() -> None:
    """A node an open PR adds exists only on its branch: that PR's own build checks the name, and
    other branches do not fail on it. A merged PR's names must be nodes."""
    base = [_issue(8, "Blueprint: thm:f"), _issue(9, "Blueprint: thm:a", is_pr=True,
                                                  state="closed")]
    assert bi.check(base + [_issue(10, "Blueprint: thm:new", is_pr=True)], NODES) == []
    msgs = [p.message for p in bi.check(
        base + [_issue(11, "Blueprint: thm:new", is_pr=True, state="closed")], NODES)]
    assert any("#11 names `thm:new`" in m for m in msgs)
    # the pull request's own build (`check --branch --pr 10`) does check them, before the merge
    own = bi.check(base + [_issue(10, "Blueprint: thm:new", is_pr=True)], NODES, own_pr=10)
    assert any("#10 names `thm:new`" in p.message for p in own)


def test_every_frontier_node_grows_from_the_wood() -> None:
    nodes = dict(NODES)
    nodes["thm:g"] = bi.Node("thm:g", "G", "frontier", uses=("thm:f",), statement="G.")
    nodes["thm:h"] = bi.Node("thm:h", "H", "frontier", statement="H.",
                             ground="Mathlib: conditional expectation")
    assert bi.frontier_problems(nodes, {}) == []  # a frontier chain into the wood; a ground
    nodes["thm:x"] = bi.Node("thm:x", "X", "frontier", statement="X.")
    nodes["thm:y"] = bi.Node("thm:y", "Y", "frontier", uses=("thm:x",), statement="Y.")
    msgs = bi.frontier_problems(nodes, {})
    assert {m.split("`")[1] for m in msgs} == {"thm:x", "thm:y"}
    assert all("reach no proved node" in m for m in msgs)


def test_core_names_corpus_proofs() -> None:
    nodes = dict(NODES)
    nodes["thm:c"] = bi.Node("thm:c", "C", "frontier", uses=("thm:a",), statement="C.",
                             core=("e-full", "e-placeholder", "e-missing"))
    msgs = bi.frontier_problems(nodes, {"e-full": "full", "e-placeholder": "placeholder"})
    assert len(msgs) == 2
    assert any("`e-placeholder` is placeholder" in m for m in msgs)
    assert any("unknown corpus entry `e-missing`" in m for m in msgs)


def test_frontier_file_is_well_formed() -> None:
    nodes = bi.load_nodes(REPO / bi.NODES_JSON, REPO / bi.FRONTIER_TOML, REPO / bi.RETIRED_TOML)
    assert bi.frontier_problems(nodes) == []
    assert bi.retired_problems(bi.load_retired(REPO / bi.RETIRED_TOML), nodes) == []
    assert bi.connector_problems(nodes, bi.connector_names(REPO / bi.CONNECTORS_DIR)) == []


def test_connectors_and_their_nodes_are_one_to_one() -> None:
    nodes = {"thm:k": bi.Node("thm:k", "K", "frontier", lean="MathFinLibFrontier.k"),
             "thm:j": bi.Node("thm:j", "J", "frontier", lean="MathFinLibFrontier.gone")}
    msgs = bi.connector_problems(nodes, {"MathFinLibFrontier.k", "MathFinLibFrontier.orphan"})
    assert any("`MathFinLibFrontier.gone`" in m for m in msgs)
    assert any("`MathFinLibFrontier.orphan` is named by 0" in m for m in msgs)
    assert not any("`MathFinLibFrontier.k`" in m for m in msgs)


RETIRED = {"thm:old": bi.Retired("thm:old", "thm:a", "a waypoint")}


def test_a_retired_label_is_history_when_closed_and_a_problem_when_open() -> None:
    closed = [_issue(1, "Blueprint: thm:old", state="closed"),
              _issue(2, "Blueprint: thm:old", state="closed", is_pr=True),
              _issue(3, "Blueprint: thm:f"), _issue(4, "Blueprint: thm:a", state="closed")]
    assert bi.check(closed, NODES, retired=RETIRED) == []
    problems = bi.check([_issue(5, "Blueprint: thm:old, thm:f"),
                         _issue(6, "Blueprint: thm:old", is_pr=True),
                         _issue(7, "Blueprint: thm:a", state="closed")], NODES, retired=RETIRED)
    msgs = [p.message for p in problems if p.issue is not None]
    assert len(msgs) == 2
    assert all("folded into `thm:a`" in m for m in msgs)
    assert {p.issue for p in problems if p.issue is not None} == {5, 6}
    # without the retired file the same name is just an unknown node
    assert any("not a blueprint node" in p.message
               for p in bi.check([_issue(8, "Blueprint: thm:old")], NODES))


def test_a_retired_label_is_never_a_node_and_folds_into_one() -> None:
    live = dict(NODES, **{"thm:old": bi.Node("thm:old", "Old", "proved")})
    msgs = [p.message for p in bi.check([_issue(1, "Blueprint: thm:f")], live, retired=RETIRED)]
    assert any("retired label `thm:old` is also a live node" in m for m in msgs)
    lost = {"thm:old": bi.Retired("thm:old", "thm:gone")}
    msgs = [p.message for p in bi.check([_issue(1, "Blueprint: thm:f")], NODES, retired=lost)]
    assert any("folded into `thm:gone`, which is not a node" in m for m in msgs)


def test_load_nodes_drops_a_retired_label_from_an_older_export(tmp_path) -> None:
    nodes_json = tmp_path / "nodes.json"
    nodes_json.write_text(json.dumps([{"label": "thm:a", "title": "A", "module": "MathFinLib.X"},
                                      {"label": "thm:old", "title": "O", "module": "MathFinLib.X"}]))
    retired = tmp_path / "retired.toml"
    retired.write_text('[[retired]]\nlabel = "thm:old"\nfolded_into = "thm:a"\nreason = "x"\n')
    frontier = tmp_path / "frontier.toml"
    frontier.write_text("")
    assert set(bi.load_nodes(nodes_json, frontier, retired)) == {"thm:a"}
    frontier.write_text('[[node]]\nlabel = "thm:old"\ntitle = "O"\nstatement = "s"\narea = "x"\n')
    try:
        bi.load_nodes(nodes_json, frontier, retired)
    except ValueError as e:
        assert "retired" in str(e)
    else:
        raise AssertionError("a frontier node may not reuse a retired label")


def _lean_tag_labels() -> set[str]:
    text = (REPO / "MathFinLib/Blueprint.lean").read_text(encoding="utf-8")
    return set(re.findall(r'^attribute \[blueprint "([^"]+)"', text, re.M))


def test_retired_file_is_consistent_with_the_tags_and_the_frontier() -> None:
    """Read from the Lean source, so it holds before docs/blueprint_nodes.json is re-exported."""
    retired = bi.load_retired(REPO / bi.RETIRED_TOML)
    assert retired, "docs/blueprint_retired.toml is empty or unreadable"
    tags = _lean_tag_labels()
    frontier = {n.label for n in bi.load_frontier(REPO / bi.FRONTIER_TOML)}
    assert not set(retired) & tags, f"retired labels still tagged: {sorted(set(retired) & tags)}"
    assert not set(retired) & frontier, "retired labels on the frontier"
    lost = [r.label for r in retired.values() if r.folded_into not in tags | frontier]
    assert not lost, f"retired labels folded into a label that is no node: {lost}"
    assert all(r.reason.strip() for r in retired.values()), "a retired label states no reason"


def test_frontier_uses_name_live_nodes() -> None:
    tags = _lean_tag_labels()
    frontier = bi.load_frontier(REPO / bi.FRONTIER_TOML)
    live = tags | {n.label for n in frontier}
    bad = [(n.label, u) for n in frontier for u in n.uses if u not in live]
    assert not bad, f"frontier `uses` naming no live node: {bad}"


def test_exported_nodes_match_the_lean_tags() -> None:
    lean = set(re.findall(r'attribute \[blueprint "([^"]+)"',
                          (REPO / "MathFinLib/Blueprint.lean").read_text(encoding="utf-8")))
    exported = {n["label"] for n in json.loads((REPO / bi.NODES_JSON).read_text())}
    assert lean == exported, (
        f"docs/blueprint_nodes.json is stale (Lean only: {sorted(lean - exported)}, "
        f"JSON only: {sorted(exported - lean)}); re-run blueprint_export")


def test_rendered_blueprint_is_current() -> None:
    sys.path.insert(0, str(REPO / "tools"))
    import blueprint_render as br

    md = br.BLUEPRINT_MD.read_text(encoding="utf-8")
    raw = json.loads(br.NODES_JSON.read_text(encoding="utf-8"))
    for n in raw:
        n.setdefault("title", None)
    block = f"{br.BEGIN}\n{br.render(raw, bi.load_frontier(REPO / bi.FRONTIER_TOML))}\n{br.END}"
    assert block in md, "docs/blueprint.md is stale: run `python3 tools/blueprint_render.py`"


def test_islands_are_components_apart_from_brownian_motion() -> None:
    from tools.verify.program_tree import islands

    nodes = [
        {"label": "def:brownian-motion", "uses": []},
        {"label": "thm:a", "uses": ["def:brownian-motion"]},
        {"label": "def:b", "uses": []},
        {"label": "thm:c", "uses": ["def:b"]},
        {"label": "thm:d", "uses": [], "leanOk": False},
        {"label": "thm:e", "uses": ["def:b", "thm:a"]},
        {"label": "def:f", "uses": []},
    ]
    assert islands(nodes) == [["def:f"]]
    assert islands(nodes[:4]) == [["def:b", "thm:c"]]


def test_a_label_that_is_already_gone_is_no_failure(monkeypatch) -> None:
    def answer(stderr):
        return lambda cmd, **_: subprocess.CompletedProcess(cmd, 1, "", stderr)

    monkeypatch.setattr(bi.subprocess, "run", answer("gh: Label does not exist (HTTP 404)"))
    bi._drop_label("o/r", 604, "area:probability/brownian")
    monkeypatch.setattr(bi.subprocess, "run", answer("gh: Forbidden (HTTP 403)"))
    with pytest.raises(subprocess.CalledProcessError):
        bi._drop_label("o/r", 604, "area:probability/brownian")


def test_one_issue_is_read_by_one_request(monkeypatch) -> None:
    """An issue event asks about one issue; downloading them all for each event of a batch of new
    issues used up GitHub's hourly request limit (2026-12-25)."""
    calls = []

    def run(cmd, **_):
        calls.append(cmd)
        row = {"number": 7, "title": "t", "state": "open", "body": "Blueprint: thm:x",
               "labels": [], "is_pr": False}
        return subprocess.CompletedProcess(cmd, 0, json.dumps(row), "")

    monkeypatch.setattr(bi.subprocess, "run", run)
    assert bi.main(["labels", "7", "--repo", "o/r"]) == 0
    assert [c[2] for c in calls] == ["repos/o/r/issues/7"]


def test_a_refused_request_says_why(monkeypatch) -> None:
    monkeypatch.setattr(bi.subprocess, "run", lambda cmd, **_: subprocess.CompletedProcess(
        cmd, 1, "", "gh: API rate limit exceeded (HTTP 403)"))
    with pytest.raises(SystemExit, match="rate limit"):
        bi.fetch_issues("o/r")
