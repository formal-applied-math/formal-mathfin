"""The pricing inventory fails closed on new names and broken bridges."""
from dataclasses import replace

from tools.verify.decl_index import DeclIndex, IndexedDecl
from tools.verify.trunk_reach import Reach, device_roots, load_table, unclassified, unlinked_encodings


def definition(name, *uses):
    return IndexedDecl(name=name, kind="def", module="MathFinLib.Fixture", line=1, private=False,
                       doc=None, type="", type_hash="", type_uses_mathfin=True,
                       uses=uses, attrs=(), type_uses=())


def test_discover_public_price_names_and_reject_stale_roles():
    names = ["MathFinLib." + name for name in
             ("newPrice", "Credit.quote", "newPremium", "priceAtExpiry", "newPriceAtExpiry", "new_value", "valueₗ")]
    idx = DeclIndex("test", {n: definition(n) for n in names})
    idx.decls["hidden"] = replace(definition("MathFinLib.hiddenPrice"), private=True)
    idx.decls["other"] = definition("Other.newPrice")
    idx.decls["law"] = replace(definition("MathFinLib.fairPrice"), kind="theorem")
    table = dict(anchors=[], prices=names[:1], devices=[], duplicates=[],
                 roles={"quotes": [names[1], "MathFinLib.staleQuote"]})
    assert unclassified(idx, table) == sorted(names[2:] + ["MathFinLib.staleQuote"])


def test_bridge_requires_both_endpoints_in_statement_and_an_independent_root():
    idx = DeclIndex("test", {n: definition(n) for n in ("price", "bond", "conditional")})
    idx.decls["bond_eq"] = replace(definition("bond_eq", "bond", "conditional"), kind="theorem",
                                   type_uses=("bond", "conditional"))
    idx.decls["conditional_eq"] = replace(definition("conditional_eq", "conditional", "price"),
                                          kind="theorem", type_uses=("conditional", "price"))
    table = dict(anchors=["price", "conditional"], prices=[], devices=[
        dict(name="bond", instance="bond_eq", target="conditional"),
        dict(name="conditional", instance="conditional_eq", target="price")])
    assert device_roots(Reach(idx), table) == ({"price", "conditional", "bond"}, [])
    valid = idx.decls["conditional_eq"]
    for broken in (replace(valid, kind="def"), replace(valid, type_uses=("price",)),
                   replace(valid, type_uses=("conditional",)), replace(valid, type_uses=None)):
        idx.decls["conditional_eq"] = broken
        assert device_roots(Reach(idx), table) == ({"price"}, ["bond", "conditional"])
    idx.decls["conditional_eq"] = replace(valid, type_uses=("bond", "conditional"))
    table["devices"][1]["target"] = "bond"
    assert device_roots(Reach(idx), table) == ({"price"}, ["bond", "conditional"])


def test_inventory_has_no_duplicate_devices_or_ambiguous_roles():
    table = load_table()
    devices = [d["name"] for d in table["devices"]]
    roles = [name for group in table["roles"].values() for name in group]
    assert len(devices) == len(set(devices))
    assert len(roles) == len(set(roles))
    assert not set(roles).intersection(devices + table["prices"])

def test_duplicate_link_needs_statement_and_an_actual_specialization():
    idx = DeclIndex("test", {n: definition(n) for n in ("survival", "intensity")})
    idx.decls["mortality"] = definition("mortality", "intensity")
    idx.decls["link"] = replace(definition("link", "survival", "mortality", "intensity"),
                                kind="theorem", type_uses=("survival", "mortality"))
    group = dict(concept="lifetime", canonical="survival", members=["mortality", "intensity"])
    table = dict(duplicates=[group])
    assert unlinked_encodings(idx, table) == ["lifetime: intensity"]
    group["via"] = {"intensity": "mortality"}
    assert unlinked_encodings(idx, table) == []
    idx.decls["mortality"] = definition("mortality")
    assert unlinked_encodings(idx, table) == ["lifetime: intensity"]
