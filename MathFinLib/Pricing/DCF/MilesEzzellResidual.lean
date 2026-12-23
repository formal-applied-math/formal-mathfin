/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.AdjustmentFormulas

/-!
# Miles–Ezzell with a one-period residual

At the next date, write firm value as a deterministic multiple of cash flow
plus an integrable remainder `H`. This decomposition is an input to the local
identity `costOfCapital_residual_adjustment`; `AdjustedContinuation` identifies `H`
with the limit of a discounted continuation under further hypotheses. The identity
allows nonzero adjusted continuation.

## Main results

* `milesEzzell_residual_identity`: its firm-income-tax specialization.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorems 2.3 and 2.13.

## Tags

discounted cash flow, price-dividend ratio, transversality, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω}
  {F : Filtration ℕ m} {W : ℕ → Ω → ℝ} {H : Ω → ℝ}
  {t : ℕ} {k B : ℝ}

/-- Firm-income-tax specialization. The adjusted pricing recursion is the
one derived by `marketValueFinancing_pricingStep`; no adjusted transversality
is assumed. The residual correction need not vanish. -/
theorem milesEzzell_residual_identity
    {τ : ℝ → ℝ} {Bu Xu : ℕ → Ω → ℝ} {r τ₀ l : ℝ}
    (hequiv : IsEquivProbMeasure P Q)
    (hk : 1 + k ≠ 0) (hr : 1 + r ≠ 0)
    (hWne : ∀ᵐ ω ∂P, W t ω ≠ 0)
    (hCP : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1)) P)
    (hCQ : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1)) Q)
    (hHP : Integrable H P) (hHQ : Integrable H Q)
    (hdec : W (t + 1) =ᵐ[Q] B • firmCashFlowAfterTax τ Bu Xu (t + 1) + H)
    (hc : Q[firmCashFlowAfterTax τ Bu Xu (t + 1) | F t] =ᵐ[Q]
      ((1 + r) / (1 + k)) • P[firmCashFlowAfterTax τ Bu Xu (t + 1) | F t])
    (hw : (1 + (r - τ₀ * r * l)) • W t =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bu Xu (t + 1) + W (t + 1) | F t]) :
    waccCostOfCapital P F τ Bu Xu W t =ᵐ[P] fun ω =>
      (1+k)*(1+(r-τ₀*r*l))/(1+r)-1 +
        ((P[H | F t]) ω - ((1 + k) / (1 + r)) * (Q[H | F t]) ω) / W t ω :=
  costOfCapital_residual_adjustment hequiv hk hr hWne hCP hCQ hHP hHQ hdec hc hw

end MathFinLib.DCF
