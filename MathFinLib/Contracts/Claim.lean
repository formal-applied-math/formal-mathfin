/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue, axknxla
-/
module

public import MathFinLib.Contracts.Core
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Cashflow semantics and measurable terminal claims

`HasCashflows` gives a claim its finite list of dated payments along a scenario. The existing
`Contract` syntax is its default instance. `TerminalClaim` supplies the other instance: an
arbitrary measurable function of the assets at one fixed date, with no boundedness assumption.
Both are interpreted by the same present-value and pricing functional.

This extends what can be priced without changing the finite `Payoff` expression language or its
bounded-model theorems. Measurability alone does not imply integrability. Pricing theorems must
still assume or derive integrability of the discounted claim under the pricing measure.

## Main definitions

* `HasCashflows`: finite dated cashflows as the semantics of a claim.
* `HasCashflows.pathPV`: the sum of its discounted cashflows along a scenario.
* `TerminalClaim`: a date and a measurable function of the terminal asset vector.
* `TerminalClaim.onAsset`: a measurable payoff of one asset at a fixed date.
* `TerminalClaim.basketCall`: the call on a weighted sum of the assets.

## Main results

* `HasCashflows.pathPV_contract`: the existing contract's present value is preserved.
* `TerminalClaim.pathPV_eq`: a terminal claim has one discounted payment.
* `TerminalClaim.measurable_payoff`: the realized payoff is measurable in a measurable model.

## Source

The separation of contract semantics from a stochastic model follows Paul Bilokon's
*The Contract Is Not the Model*, with code at
<https://github.com/thalesians/lean_contracts> (Apache-2.0).
No code is copied; the measurable terminal-claim extension is developed here.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §1.1

## Tags

claim, cashflow, terminal payoff, contract semantics, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts

/-- The finite dated cashflows of a claim along a scenario. This supplies semantics, not
measurability, integrability, or a pricing measure. -/
class HasCashflows (ι C : Type*) where
  /-- The dated payments of the claim on a scenario. -/
  cashflows : C → Scenario ι → List (ℝ≥0 × ℝ)

/-- Existing contracts retain their cashflow semantics; unannotated contract constructors
continue to elaborate in the polymorphic pricing functional. -/
@[default_instance]
noncomputable instance {ι : Type*} : HasCashflows ι (Contract ι) := ⟨fun c s ↦ c.cashflows s⟩

/-- The sum of discounted payments of a claim along a scenario. -/
noncomputable def HasCashflows.pathPV {ι C : Type*} [HasCashflows ι C]
    (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) : ℝ :=
  ((HasCashflows.cashflows c s).map fun p ↦ D p.1 * p.2).sum

/-- The common cashflow interpreter preserves the existing contract present value. -/
@[simp] theorem HasCashflows.pathPV_contract {ι : Type*} (D : ℝ≥0 → ℝ) (s : Scenario ι)
    (c : Contract ι) : HasCashflows.pathPV D s c = c.pathPV D s := rfl

/-- A fixed payment date and an arbitrary measurable real payoff of the terminal asset vector.
The payoff need not be bounded or integrable. -/
structure TerminalClaim (ι : Type*) where
  /-- The deterministic date of the single payment. -/
  maturity : ℝ≥0
  /-- The payment as a function of the asset vector at maturity. -/
  payoff : (ι → ℝ) → ℝ
  /-- The terminal-vector payoff is measurable for the product sigma-algebra. -/
  measurable : Measurable payoff

instance {ι : Type*} : HasCashflows ι (TerminalClaim ι) :=
  ⟨fun c s ↦ [(c.maturity, c.payoff fun i ↦ s i c.maturity)]⟩

/-- A measurable European payoff of a single asset. -/
def TerminalClaim.onAsset {ι : Type*} (i : ι) (T : ℝ≥0) (g : ℝ → ℝ)
    (hg : Measurable g) : TerminalClaim ι :=
  ⟨T, fun x ↦ g (x i), hg.comp (measurable_pi_apply i)⟩

/-- The call with strike `K` and maturity `T` on `w i` units of each asset `i`. The weights may have
either sign: `w = (1, -1)` is a spread option. -/
def TerminalClaim.basketCall {ι : Type*} [Fintype ι] (w : ι → ℝ) (K : ℝ) (T : ℝ≥0) :
    TerminalClaim ι :=
  ⟨T, fun x ↦ max (∑ i, w i * x i - K) 0, by fun_prop⟩

/-- A terminal claim pays its payoff once, at its maturity. -/
@[simp] theorem TerminalClaim.pathPV_eq {ι : Type*} (c : TerminalClaim ι)
    (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    HasCashflows.pathPV D s c = D c.maturity * c.payoff (fun i ↦ s i c.maturity) := by
  simp [HasCashflows.pathPV, HasCashflows.cashflows]

/-- The realized payoff of a terminal claim is measurable in every measurable model. -/
theorem TerminalClaim.measurable_payoff {ι Ω : Type*} [MeasurableSpace Ω]
    (c : TerminalClaim ι) {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i t, Measurable (X i t)) :
    Measurable fun ω ↦ c.payoff (fun i ↦ X i c.maturity ω) :=
  c.measurable.comp (measurable_pi_iff.2 fun i ↦ hX i c.maturity)

end MathFinLib.Contracts
