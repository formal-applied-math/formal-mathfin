"""docs/contracts.toml, the contract atlas (docs/specs/2026-12-04-contract-atlas-design.md), is
held to the sources: every contract the library writes sits in a row, every name a row cites
exists, and the matrix reads pricing theorems off the declaration index."""

import json

from tools.verify import contract_atlas as ca
from tools.verify.decl_index import DeclIndex


def test_the_atlas_holds_against_the_library():
    problems = ca.check()
    assert not problems, "\n".join(problems)


def test_the_atlas_has_a_hundred_rows_in_its_classes():
    atlas = ca.load()
    assert len(atlas["contracts"]) == 100
    keys = [c["key"] for c in atlas["classes"]]
    assert [r["class"] for r in atlas["contracts"]] == sorted(
        (r["class"] for r in atlas["contracts"]), key=keys.index), "rows run class by class"


def _defs(tmp_path, src: str) -> dict[str, str]:
    p = tmp_path / "M.lean"
    p.write_text(src, encoding="utf-8")
    return ca._file_contract_defs(p)


def test_the_scanner_reads_codomains_not_mentions(tmp_path):
    src = """namespace MathFin.Contracts
noncomputable def europeanCall (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (.obs () T) (.const K)) (.const 0))
def Payoff.obsMax {ι : Type*} (i : ι) (t : ℝ≥0) : List ℝ≥0 → Payoff ι
  | [] => .obs i t
  | s :: l => .max (.obs i s) (Payoff.obsMax i t l)
noncomputable def price (c : Contract Unit) : ℝ := 0
private noncomputable def hidden : Contract Unit := .zero
noncomputable def legs (n : ℕ)
    (t : ℕ → ℝ≥0) : Contract Unit := .zero
end MathFin.Contracts
"""
    assert set(_defs(tmp_path, src)) == {"MathFin.Contracts.europeanCall",
                                         "MathFin.Contracts.Payoff.obsMax",
                                         "MathFin.Contracts.legs"}


def test_check_reports_an_unlisted_contract_and_a_stale_name():
    atlas = dict(classes=[{"key": "linear"}], helpers=[], contracts=[
        dict(n=1, id="zcb", name="Zero-coupon bond", **{"class": "linear"}, pays="1 at T",
             status=["W"], lean=["MathFin.Contracts.gone"], targets="—",
             library=["MathFin.nothing"], nodes=["thm:x", "frontier:thm:y", "new:thm:z"])])
    defs = {"MathFin.Contracts.forward": "MathFin/Contracts/Instruments/Options.lean"}
    problems = ca.check(atlas, defs, decls={}, labels=({"thm:x"}, {"thm:y"}))
    text = "\n".join(problems)
    assert "MathFin.Contracts.gone, which is not" in text
    assert "MathFin.nothing, which MathFin/ does not declare" in text
    assert "MathFin.Contracts.forward" in text and "no row" in text
    assert "thm:x" not in text and "thm:y" not in text and "thm:z" not in text


def test_the_matrix_places_a_price_by_the_family_of_its_module(tmp_path):
    def rec(name, module, typ, uses):
        return {"name": name, "kind": "theorem", "module": module, "line": 1, "type": typ,
                "type_hash": name, "uses": uses}
    decls = [
        rec("MathFin.Contracts.BlackScholes.price_call", "MathFin.Models.BlackScholes.Market",
            "∀ M Q, M.price Q (MathFin.Contracts.europeanCall K T) = 0",
            ["MathFin.Market.price", "MathFin.Contracts.europeanCall"]),
        rec("MathFin.value_call_of_martingale", "MathFin.Pricing.Parity",
            "MathFin.Contracts.Contract.value Q D X (MathFin.Contracts.europeanCall K T) = 0",
            ["MathFin.Contracts.Contract.value", "MathFin.Contracts.europeanCall"]),
        rec("MathFin.tenor", "MathFin.Models.Rates.Tenor",
            "g.price (MathFin.Contracts.europeanCall K T) = 0",
            ["MathFin.TenorGrid.price", "MathFin.Contracts.europeanCall"]),
    ]
    path = tmp_path / "idx.json"
    path.write_text(json.dumps({"toolchain": "t", "decls": decls}), encoding="utf-8")
    atlas = dict(classes=[], helpers=[], contracts=[
        dict(n=12, name="European call", lean=["MathFin.Contracts.europeanCall"])])
    cells = ca.matrix(DeclIndex.load(path), atlas)[12]
    assert cells == {"diffusions": ["MathFin.Contracts.BlackScholes.price_call"],
                     ca.GENERAL: ["MathFin.value_call_of_martingale"]}
