"""The measured tree's data (tools/verify/program_tree.py): heights, islands, phantoms."""

from __future__ import annotations

from tools.verify import chain_reach as cr
from tools.verify import program_tree as pt

INF = float("inf")


def _n(label, s="proved", d=None, m=None, u=(), p="valuation", b="trees", **kw):
    return dict(l=label, t=label, s=s, d=d, m=m, u=list(u), p=p, b=b, e=kw.pop("e", 0), i=[], **kw)


def test_heights_follow_hops_and_frontier_inherits() -> None:
    nodes = [_n("a", d="A"), _n("b", d="B"), _n("f", s="frontier", u=["a"]),
             _n("g", s="frontier", u=["b"])]
    pt.assign_hops(nodes, {"A": 2, "B": INF})
    by = {n["l"]: n["hp"] for n in nodes}
    assert by == {"a": 2, "b": None, "f": 3, "g": None}


def test_islands_ring_unless_reached_or_declared() -> None:
    nodes = [_n("a", d="A", m="MathFinLib.M.A", b="diffusions"), _n("b", d="B", m="MathFinLib.M.B", b="model-free"),
             _n("c", d="C", m="MathFinLib.M.C", b="term"), _n("ok", d="O", m="MathFinLib.M.O")]
    pt.assign_hops(nodes, {"A": INF, "B": INF, "C": INF, "O": 2})
    st = [dict(modules=["MathFinLib.M.C"], reason="a law", socket="x", title="Laws")]
    kinds = {"valuation": "limb"}
    isl = pt.float_islands(nodes, kinds, reached={"a"}, standalone=st)
    ring = {c["title"]: c["ring"] for c in isl}
    assert len(isl) == 3 and "ok" not in sum((c["nodes"] for c in isl), [])
    assert ring["Laws"] is False                      # declared
    assert sum(ring.values()) == 1                    # b: reached a, declared c, only b rings
    assert next(n for n in nodes if n["l"] == "ok").get("isl") is None



def test_only_a_limb_frontier_node_joins_an_island() -> None:
    """A frontier node in the roots that builds on an island stays in the roots: the island's
    ring bounds its members, and a member drawn in the soil would stretch it down the tree."""
    nodes = [_n("a", d="A", m="MathFinLib.M.A", b="diffusions"),
             _n("f", s="frontier", u=["a"], b="diffusions"),
             _n("r", s="frontier", u=["a"], p="probability", b="brownian")]
    pt.assign_hops(nodes, {"A": INF})
    isl = pt.float_islands(nodes, {"valuation": "limb", "probability": "root"}, reached=set(),
                           standalone=[])
    assert isl[0]["nodes"] == ["a", "f"]
    assert next(n for n in nodes if n["l"] == "r").get("isl") is None


SPINE, BS = "MathFinLib.Pricing.Market", "MathFinLib.Models.BlackScholes.Call"


def _d(name, module, kind="theorem", type_="", uses=()):
    return dict(name=name, module=module, kind=kind, type=type_, uses=list(uses), private=False)


def test_phantom_sits_between_its_ends_at_its_hop_with_its_gain() -> None:
    lib = [_d("MathFinLib.Market", SPINE, "structure", "Type"),
           _d("MathFinLib.bsCall", BS, "def", "ℝ → ℝ"),
           _d("MathFinLib.bsDelta", BS, "def", "ℝ → ℝ"),
           _d("MathFinLib.bsDelta_eq", BS, type_="MathFinLib.bsDelta 0 = MathFinLib.bsCall 0",
              uses=("MathFinLib.bsDelta", "MathFinLib.bsCall", "MathFinLib.a", "MathFinLib.b"))]
    conn = _d("MathFinLibFrontier.bs_market", "MathFinLibFrontier.X",
              type_="∀ (M : MathFinLib.Market), MathFinLib.bsCall 0 = 0 ∧ MathFinLib.bsDelta 0 = 0")
    reach = cr.compute(lib)
    nodes = [_n("m", d="MathFinLib.Market", m=SPINE), _n("c", d="MathFinLib.bsCall", m=BS)]
    gains = cr.connector_gains(lib, [conn])
    ph = pt.phantoms(nodes, [("conn", conn)], reach, {d["name"]: d["module"] for d in lib},
                     gains)["conn"]
    assert set(ph["ends"]) == {"m", "c"} and ph["hp"] == 1 and ph["gain"] == gains[conn["name"]]
    assert ph["gain"] >= 1


def test_every_record_hangs_on_a_node_of_the_tree() -> None:
    from tools.verify import blueprint_issues as bi
    from tools.verify import catedra, research_problems

    records = research_problems.load()
    problems = pt.problem_data(records, catedra.load_attempts())
    assert [p["id"] for p in problems] == [r["id"] for r in records]
    labels = set(bi.load_nodes())
    pt.hang_problems(problems, [dict(l=label) for label in labels])
    for p in problems:
        assert p["blueprint"] and p["node"] == p["blueprint"] in labels, p["id"]


def test_a_record_off_the_tree_hangs_nowhere() -> None:
    problems = [dict(blueprint=b) for b in ("f", "gone", None)]
    pt.hang_problems(problems, [dict(l="f")])
    assert [p["node"] for p in problems] == ["f", None, None]


def test_open_problem_nodes_come_from_unsolved_records() -> None:
    problems = [dict(blueprint="x", mathematical_status="open"),
                dict(blueprint="y", mathematical_status="resolution_reported"),
                dict(blueprint="z", mathematical_status="solved"),
                dict(blueprint=None, mathematical_status="open")]
    assert pt.open_problem_nodes(problems) == {"x", "y"}


def test_an_entry_about_an_upstream_object_rests_on_its_node(monkeypatch) -> None:
    """Mathlib's Brownian motion is a node without a record in the index: a lemma about it is on
    the map through `upstream_uses`, also when the entry cites another lemma that uses it."""
    from tools.verify.decl_index import DeclIndex, IndexedDecl

    def rec(name, uses=(), upstream=()):
        return IndexedDecl(name=name, kind="theorem", module="MathFinLib.M", line=1, private=False,
                           doc=None, type="", type_hash=name, type_uses_mathfin=False,
                           uses=tuple(uses), attrs=(), upstream_uses=tuple(upstream))

    decls = [rec("MathFinLib.a", upstream=["P.IsBM"]), rec("MathFinLib.b", uses=["MathFinLib.a"]),
             rec("MathFinLib.c")]
    entries = [("f", dict(id=n, code=dict(lean=n))) for n in "abc"]
    monkeypatch.setattr(pt, "iter_entries", lambda: entries)
    monkeypatch.setattr(pt, "declaration_index", dict)
    monkeypatch.setattr(pt, "cited_constants", lambda code, source: {f"MathFinLib.{code}"})
    monkeypatch.setattr(pt, "cell_of_module", lambda m: "x")
    monkeypatch.setattr(pt.taxonomy, "family_of", lambda m: None)
    placed = pt.place_corpus(DeclIndex("", {d.name: d for d in decls}),
                             [dict(label="def:bm", name="P.IsBM", uses=[])])
    assert {p.entry: p.kind for p in placed} == {
        "a": "rests-on-node", "b": "rests-on-node", "c": "off-map"}
