"""Chain reach (tools/verify/chain_reach.py) on a small fixture: statements make edges, nothing
else does, and a definitional restatement is not a bridge."""

from __future__ import annotations

from tools.verify import chain_reach as cr


def _d(name, module, kind="theorem", type_="", uses=(), private=False):
    return {"name": name, "module": module, "kind": kind, "type": type_, "uses": list(uses),
            "private": private}


SPINE = "MathFinLib.Pricing.Market"
BS = "MathFinLib.Models.BlackScholes.Call"
CHOICE = "MathFinLib.Choice.Utility.VonNeumannMorgenstern"


def _lib(bridge_uses=("MathFinLib.a", "MathFinLib.b")):
    return [
        _d("MathFinLib.Market", SPINE, "structure", "Type"),
        _d("MathFinLib.Market.IsPricingMeasure", SPINE, "def", "MathFinLib.Market → Prop"),
        _d("MathFinLib.bsCall", BS, "def", "ℝ → ℝ"),
        _d("MathFinLib.bsDelta", BS, "def", "ℝ → ℝ"),
        _d("MathFinLib.expectedUtility", CHOICE, "def", "ℝ → ℝ"),
        # a bridge: the market's price is the formula (its proof uses two other lemmas)
        _d("MathFinLib.price_eq_bsCall", BS,
           type_="∀ (M : MathFinLib.Market), M.IsPricingMeasure → MathFinLib.bsCall 0 = 0",
           uses=("MathFinLib.Market", "MathFinLib.bsCall", *bridge_uses)),
        _d("MathFinLib.bsDelta_eq", BS, type_="MathFinLib.bsDelta 0 = MathFinLib.bsCall 0",
           uses=("MathFinLib.bsDelta", "MathFinLib.bsCall", "MathFinLib.a", "MathFinLib.b")),
        _d("MathFinLib.eu_pos", CHOICE, type_="0 ≤ MathFinLib.expectedUtility 0",
           uses=("MathFinLib.expectedUtility", "MathFinLib.a", "MathFinLib.b")),
    ]


def test_hops_follow_statements() -> None:
    r = cr.compute(_lib())
    assert r.hops["MathFinLib.price_eq_bsCall"] == 1          # mentions the spine itself
    assert r.hops["MathFinLib.bsDelta_eq"] == 2               # through the formula it is about
    assert r.hops["MathFinLib.eu_pos"] == float("inf")        # choice: nothing joins it
    assert r.sockets == {"diffusions"}                      # dot notation resolves


def test_a_definitional_restatement_is_not_a_bridge() -> None:
    r = cr.compute(_lib(bridge_uses=()))
    assert r.hops["MathFinLib.bsDelta_eq"] == float("inf")
    assert cr.compute(_lib(bridge_uses=()), guard=False).hops["MathFinLib.bsDelta_eq"] == 2


def test_a_connector_would_join_and_says_how_much() -> None:
    k = _d("MathFinLibFrontier.utility_state_price", "MathFinLibFrontier.Choice",
           type_="∀ (M : MathFinLib.Market), M.IsPricingMeasure → MathFinLib.expectedUtility 0 = 0")
    assert cr.compute(_lib(), connectors=[k]).hops["MathFinLib.eu_pos"] == 2
    assert cr.connector_gains(_lib(), [k]) == {"MathFinLibFrontier.utility_state_price": 1, "*": 1}


def test_the_ratchet_reads_reach_as_debt(tmp_path) -> None:
    """R3 enters the ratchet as the per-mille beyond three hops, sockets as families without
    one: both rise when the library comes apart, so neither may."""
    import json

    from tools.verify import ratchet, taxonomy

    p = tmp_path / "decl-index.json"
    p.write_text(json.dumps({"decls": _lib()}), encoding="utf-8")
    m = ratchet.reach_metrics(p)
    assert m["chain_beyond_r3_permille"] == 333               # eu_pos of three theorems
    assert m["families_without_socket"] == len(taxonomy.families()) - 1


def test_compiled_references_distinguish_variances_and_recover_notation(tmp_path) -> None:
    """The CLI and the website must read the same statement, including an empty one."""
    import json

    from tools.verify.decl_index import DeclIndex

    svi = "MathFinLib.SVI.variance"
    lib = _lib() + [
        _d(svi, BS, "def", "ℝ → ℝ"),
        _d("MathFinLib.portfolioVariance", CHOICE,
           type_="ProbabilityTheory.variance X μ = 0", uses=(svi,)),
        _d("MathFinLib.option", BS, type_="⟪x, w⟫ = 0", uses=("MathFinLib.bsCall",)),
    ]
    for d in lib:
        d.update(type_hash="1", type_uses=[])
    lib[-1]["type_uses"] = ["MathFinLib.bsCall"]
    p = tmp_path / "decl-index.json"
    p.write_text(json.dumps({"decls": lib}), encoding="utf-8")

    for decls in [cr.load(p), cr.records(DeclIndex.load(p))]:
        r = cr.compute(decls)
        assert r.mentioned(decls[-2]) == set()
        assert r.mentioned(decls[-1]) == {"MathFinLib.bsCall"}


def test_ratchet_guards_both_graphs_without_rebaselining_the_old_one(tmp_path) -> None:
    import json

    import pytest

    from tools.verify import ratchet

    lib = _lib()
    for d in lib:
        d["type_uses"] = []
    p = tmp_path / "decl-index.json"
    p.write_text(json.dumps({"decls": lib}), encoding="utf-8")
    m = ratchet.reach_metrics(p)
    assert m["chain_beyond_r3_indexed_permille"] == 1000
    assert m["chain_beyond_r3_permille"] == 333

    del lib[-1]["type_uses"]
    p.write_text(json.dumps({"decls": lib}), encoding="utf-8")
    with pytest.raises(ValueError, match="incomplete statement dependencies"):
        ratchet.reach_metrics(p)


def test_missing_compiled_graph_cannot_skip_the_ratchet(monkeypatch) -> None:
    import pytest
    from tools.verify import ratchet

    monkeypatch.setattr(ratchet, "source_metrics", lambda: {})
    monkeypatch.setattr(ratchet, "index_metrics", lambda _: {"chain_beyond_r3_permille": 250})
    with pytest.raises(ValueError, match="type_uses"):
        ratchet.current("legacy.json")
