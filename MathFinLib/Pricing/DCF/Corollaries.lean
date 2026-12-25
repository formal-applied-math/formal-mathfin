/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.MarketValue

/-!
# Date-zero DCF valuation

Specializations to trivial initial information and constant costs of capital.

## Main definitions

* None.

## Main results

* `valuation_under_subjective_measure_zero`,
  `valuation_under_subjective_measure_zero_constRate`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §§1.4.2–1.4.3

## Tags

discounted cash flow, firm valuation, cost of capital, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {k : ℕ → ℝ} {T : ℕ}

/-- With trivial initial information the value equals a deterministic sum of
discounted unconditional expectations, almost surely. -/
theorem valuation_under_subjective_measure_zero (h : ValuationInputs P F CF V k T)
    (hterminal : V T =ᵐ[P] 0) (hinitial : F 0 = ⊥) :
    V 0 =ᵐ[P] fun _ => ∑ s ∈ Finset.Ioc 0 T, (∫ ω, CF s ω ∂P) / discountDenom k 0 s := by
  simpa only [hinitial, condExp_bot] using
    valuation_under_subjective_measure h hterminal (Nat.zero_le T)

/-- If the deterministic rate also has a common value over the pricing periods,
the date-zero denominator for a payment at date `s` is the usual `s`th power. -/
theorem valuation_under_subjective_measure_zero_constRate (h : ValuationInputs P F CF V k T)
    (hterminal : V T =ᵐ[P] 0) (hinitial : F 0 = ⊥) {r : ℝ}
    (hconst : ∀ i < T, k i = r) :
    V 0 =ᵐ[P] fun _ => ∑ s ∈ Finset.Ioc 0 T, (∫ ω, CF s ω ∂P) / (1 + r) ^ s := by
  filter_upwards [valuation_under_subjective_measure_zero h hterminal hinitial] with ω hω
  rw [hω]
  apply Finset.sum_congr rfl
  intro s hs
  have hsT : s ≤ T := (Finset.mem_Ioc.mp hs).2
  rw [discountDenom_zero_eq_pow (fun i hi => hconst i (hi.trans_le hsT))]

end MathFinLib.DCF
