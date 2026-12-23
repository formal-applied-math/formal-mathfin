"""The research-problem catalogue names real blueprint nodes and real Lean statements.

A problem the library cannot state yet is kept, with the frontier nodes it needs; a problem
stated in Lean names its theorem in ``MathFinLibFrontier/`` through its blueprint node.
"""

from __future__ import annotations

from tools.verify import blueprint_issues as bi
from tools.verify import research_problems as rp


def test_catalogue_is_connected_to_the_blueprint():
    assert rp.problems(rp.load(), bi.load_nodes()) == []


def _node(label, status="frontier", lean=""):
    return bi.Node(label=label, title=label, status=status, lean=lean)


def _record(**ls):
    return {"id": "MF-OP-999", "formalization": {"lean_statement": ls}}


def test_checker_flags_broken_links():
    nodes = {"def:a": _node("def:a"), "def:done": _node("def:done", status="proved"),
             "thm:q": _node("thm:q", lean="MathFinLibFrontier.q")}
    stated = {"MathFinLibFrontier.q"}
    ok = [_record(status="blocked", blueprint="thm:q", needs=["def:a"], lean=None),
          _record(status="stated", blueprint="thm:q", needs=[], lean="MathFinLibFrontier.q")]
    assert rp.problems(ok, nodes, stated) == []
    bad = {
        "not a node": _record(status="blocked", needs=["def:missing"]),
        "already proved": _record(status="blocked", needs=["def:done"]),
        "names nothing": _record(status="blocked", needs=[]),
        "not a theorem": _record(status="stated", blueprint="thm:q", lean="MathFinLibFrontier.r"),
        "is not one of": _record(status="open"),
    }
    for fragment, rec in bad.items():
        errs = rp.problems([rec], nodes, stated)
        assert any(fragment in e for e in errs), (fragment, errs)


def test_solved_records_credit_their_authors():
    assert rp.credit_problems(rp.load()) == []


def test_credit_checker_flags_a_missing_author():
    paper = {"id": "paper", "role": "resolution", "url": "https://example.org/p"}
    rec = {"id": "MF-OP-999", "mathematical_status": "solved", "sources": [paper], "credit": {}}
    errs = rp.credit_problems([rec])
    assert any("no credit.lean" in e for e in errs) and any("no credit.written" in e for e in errs)
    rec["credit"] = {"written": {"by": "A", "url": "u"}, "lean": {"by": "B", "url": "v"}}
    assert rp.credit_problems([rec]) == []
    assert rp.credit_text(rec) == "first public written account: A; Lean proof: B"
    rec["credit"]["lean_earlier"] = {"by": "C", "url": "w"}
    assert rp.credit_text(rec) == ("first public written account: A; earlier Lean proof: C; "
                                   "Lean proof in this library: B")


def test_a_new_solution_was_searched_for_on_github():
    """A record solved since 2026-12-23 lists a GitHub search for earlier proofs: MF-OP-015 was
    merged as solved while an earlier written proof was on GitHub."""
    missing = [r["id"] for r in rp.load() if r["mathematical_status"] == "solved"
               and next(h["date"] for h in r["history"] if h["status"] == "solved") >= "2026-12-23"
               and not any("GitHub" in q for q in r["review"]["resolution_searches"])]
    assert missing == []


def test_needs_ranking_counts_blocked_problems():
    recs = [{"id": i, "formalization": {"lean_statement": {"needs": n}}}
            for i, n in [("A", ["def:x", "def:y"]), ("B", ["def:x"]), ("C", [])]]
    assert rp.needs_ranking(recs) == [("def:x", ["A", "B"]), ("def:y", ["A"])]
