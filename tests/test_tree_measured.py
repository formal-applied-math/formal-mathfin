"""The measured tree's data (tools/verify/program_tree.py): heights, islands, towers, phantoms."""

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


def test_towers_collapse_to_one_node() -> None:
    nodes = [_n("x", d="X", m="MathFin.T.A.One", e=2, u=["root"]),
             _n("y", d="Y", m="MathFin.T.A.Two", e=3, u=["x"]),
             _n("z", d="Z", m="MathFin.Other", u=["y", "x"])]
    pt.assign_hops(nodes, {"X": 4, "Y": 2, "Z": 3})
    tw = [dict(key="t", title="T", modules=["MathFin.T.A"])]
    mods = ["MathFin.T.A.One", "MathFin.T.A.Two", "MathFin.T.A.Two.Deep", "MathFin.Other"]
    out = pt.collapse_towers(nodes, mods, tw)
    tower = next(n for n in out if n["l"] == "tower:t")
    assert len(out) == 2 and tower["tw"] == 3 and tower["hp"] == 2 and tower["e"] == 5
    assert tower["d"] == "Y" and tower["u"] == ["root"]
    assert next(n for n in out if n["l"] == "z")["u"] == ["tower:t"]


def test_tower_shows_its_named_summit() -> None:
    nodes = [_n("x", d="X", m="MathFin.T.A.One"), _n("y", d="Y", m="MathFin.T.A.Two")]
    pt.assign_hops(nodes, {"X": 4, "Y": 2})
    tw = [dict(key="t", title="T", modules=["MathFin.T.A"], summit="x")]
    tower = pt.collapse_towers(nodes, ["MathFin.T.A.One", "MathFin.T.A.Two"], tw)[0]
    assert tower["d"] == "X" and tower["hp"] == 2


def test_islands_ring_unless_reached_or_declared() -> None:
    nodes = [_n("a", d="A", m="MathFin.M.A", b="diffusions"), _n("b", d="B", m="MathFin.M.B", b="model-free"),
             _n("c", d="C", m="MathFin.M.C", b="term"), _n("ok", d="O", m="MathFin.M.O")]
    pt.assign_hops(nodes, {"A": INF, "B": INF, "C": INF, "O": 2})
    st = [dict(modules=["MathFin.M.C"], reason="a law", socket="x", title="Laws")]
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
    nodes = [_n("a", d="A", m="MathFin.M.A", b="diffusions"),
             _n("f", s="frontier", u=["a"], b="diffusions"),
             _n("r", s="frontier", u=["a"], p="probability", b="brownian")]
    pt.assign_hops(nodes, {"A": INF})
    isl = pt.float_islands(nodes, {"valuation": "limb", "probability": "root"}, reached=set(),
                           standalone=[])
    assert isl[0]["nodes"] == ["a", "f"]
    assert next(n for n in nodes if n["l"] == "r").get("isl") is None


SPINE, BS = "MathFin.Pricing.Market", "MathFin.Models.BlackScholes.Call"


def _d(name, module, kind="theorem", type_="", uses=()):
    return dict(name=name, module=module, kind=kind, type=type_, uses=list(uses), private=False)


def test_phantom_sits_between_its_ends_at_its_hop_with_its_gain() -> None:
    lib = [_d("MathFin.Market", SPINE, "structure", "Type"),
           _d("MathFin.bsCall", BS, "def", "ℝ → ℝ"),
           _d("MathFin.bsDelta", BS, "def", "ℝ → ℝ"),
           _d("MathFin.bsDelta_eq", BS, type_="MathFin.bsDelta 0 = MathFin.bsCall 0",
              uses=("MathFin.bsDelta", "MathFin.bsCall", "MathFin.a", "MathFin.b"))]
    conn = _d("MathFinFrontier.bs_market", "MathFinFrontier.X",
              type_="∀ (M : MathFin.Market), MathFin.bsCall 0 = 0 ∧ MathFin.bsDelta 0 = 0")
    reach = cr.compute(lib)
    nodes = [_n("m", d="MathFin.Market", m=SPINE), _n("c", d="MathFin.bsCall", m=BS)]
    gains = cr.connector_gains(lib, [conn])
    ph = pt.phantoms(nodes, [("conn", conn)], reach, {d["name"]: d["module"] for d in lib},
                     gains)["conn"]
    assert set(ph["ends"]) == {"m", "c"} and ph["hp"] == 1 and ph["gain"] == gains[conn["name"]]
    assert ph["gain"] >= 1


def test_tower_carries_its_stages_in_folder_order(monkeypatch) -> None:
    root = "MathFin.T.A"
    monkeypatch.setattr(pt.layers, "FOLDER_ORDERS",
                        {root: (("Base", "Top"), "base feeds top"), "MathFin.Else": (("X",), "r")})
    nodes = [_n("x", d="X", m=root + ".Base.One"), _n("y", d="Y", m=root + ".Top.Two.Deep"),
             _n("z", d="Z", m=root + ".Loose")]
    pt.assign_hops(nodes, {"X": 1, "Y": 2, "Z": 3})
    mods = [root + s for s in (".Base.One", ".Base.Two", ".Top.Two.Deep", ".Loose", ".Top.Two")]
    tower = pt.collapse_towers(nodes, mods, [dict(key="t", title="T", modules=[root])])[0]
    (chain,) = tower["sg"]
    assert chain["n"] == "T" and [g[0] for g in chain["s"]] == ["Base", "Top"] and chain["r"] == "base feeds top"
    assert [g[1] for g in chain["s"]] == [2, 2]
    assert sum(g[1] for g in chain["s"]) + tower["lo"][0] == tower["tw"] == 5
    members = [m[0] for g in chain["s"] for m in g[2]] + [m[0] for m in tower["lo"][1]]
    assert sorted(members) == ["x", "y", "z"]


def test_stage_carries_its_file_chain(monkeypatch) -> None:
    root = "MathFin.T.A"
    monkeypatch.setattr(pt.layers, "FOLDER_ORDERS", {root: (("Base", "Top"), "base feeds top")})
    monkeypatch.setattr(pt.layers, "FILE_ORDERS",
                        {root + ".Base": (("One", "Two"), "one feeds two")})
    nodes = [_n("x", d="X", m=root + ".Base.Two"), _n("y", d="Y", m=root + ".Top.Three")]
    pt.assign_hops(nodes, {"X": 1, "Y": 2})
    mods = [root + s for s in (".Base.One", ".Base.Two", ".Top.Three")]
    tower = pt.collapse_towers(nodes, mods, [dict(key="t", title="T", modules=[root])])[0]
    base, top = tower["sg"][0]["s"]
    assert base[3] == dict(r="one feeds two", f=[["One", []], ["Two", ["x"]]]) and len(top) == 3


def test_every_tower_has_a_folder_order() -> None:
    from tools.verify import layers, taxonomy
    for t in taxonomy.towers():
        roots = [r for r in layers.FOLDER_ORDERS if taxonomy.in_prefixes(r, t["modules"])]
        assert roots, t["key"]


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


def test_a_record_on_a_folded_node_hangs_on_its_tower() -> None:
    tower = dict(l="tower:t", tw=2, sg=[dict(s=[["stage", 1, [["a", "A", "proved"]]]])],
                 lo=[0, [["b", "B", "proved"]]])
    problems = [dict(blueprint=b) for b in ("a", "b", "f", "gone")]
    pt.hang_problems(problems, [tower, dict(l="f")])
    assert [p["node"] for p in problems] == ["tower:t", "tower:t", "f", None]


def test_open_problem_nodes_come_from_unsolved_records() -> None:
    problems = [dict(blueprint="x", mathematical_status="open"),
                dict(blueprint="y", mathematical_status="resolution_reported"),
                dict(blueprint="z", mathematical_status="solved"),
                dict(blueprint=None, mathematical_status="open")]
    assert pt.open_problem_nodes(problems) == {"x", "y"}
