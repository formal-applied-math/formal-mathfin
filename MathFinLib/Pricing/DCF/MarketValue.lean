/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.ContinuationValue

/-!
# Classical DCF valuation under the subjective probability measure

The already determined ex-payment firm value is represented under the subjective
measure by discounting conditional expected cash flows at deterministic costs of capital.

## Main definitions

* None.

## Main results

* `valuation_under_subjective_measure`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorem 1.1, p. 35

## Tags

discounted cash flow, firm valuation, cost of capital, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {k : ℕ → ℝ} {T t u : ℕ}

/-- Theorem 1.1 (market value of the firm). With deterministic conditional expected
returns and zero value after the final payment, value is the discounted sum of
conditional expected cash flows. -/
theorem valuation_under_subjective_measure (h : ValuationInputs P F CF V k T)
    (hterminal : V T =ᵐ[P] 0) (ht : t ≤ T) :
    V t =ᵐ[P] fun ω => ∑ s ∈ Finset.Ioc t T, (P[CF s | F t]) ω / discountDenom k t s := by
  have hval := valuationWithContinuation h.cash_integrable h.value_integrable
    (h.value_measurable t ht) h.gross_ne_zero (fun _ hi => onePeriodGrossValue h hi) ht le_rfl
  have hzero : P[V T | F t] =ᵐ[P] 0 := by simpa using condExp_congr_ae (m := F t) hterminal
  filter_upwards [hval, hzero] with ω hv hz
  simpa [hz] using hv

end MathFinLib.DCF
