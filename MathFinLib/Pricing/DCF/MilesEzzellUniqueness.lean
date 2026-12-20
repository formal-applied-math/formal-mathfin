/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.DCFValueUniqueness
public import MathFinLib.Pricing.DCF.TaxShield

/-!
# Uniqueness of levered firm values under market-value financing

For risk-neutral pricing take M = Q. The unlevered after-tax payments
are fixed. The debt ratio enters the gross factors, so the general
uniqueness theorem applies to these payments and factors.

## Main results

* `milesEzzell_values_eq_iff_adjusted_transversality`: characterization
  relative to given levered prices satisfying the financing-specific limit.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Problems 1.8 and 1.10 and Theorem 2.13 (background for the infinite-life extension).

## Tags

discounted cash flow, Miles–Ezzell, market-value financing, transversality, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Filtration ℕ m} {V W : ℕ → Ω → ℝ}

/-- The pricing equations with the interest tax saving moved to the left
are hypotheses here. Given reference prices W satisfying transversality
under market-value financing, prices V agree with W exactly when they
satisfy the same limit. This result does not assume WACC-transversality
under P or construct W. -/
theorem milesEzzell_values_eq_iff_adjusted_transversality
    {τ : ℝ → ℝ} {τ₀ : ℝ} {Bu Xu : ℕ → Ω → ℝ} {r l : ℕ → ℝ}
    (hCF : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu (i + 1)) M)
    (hV : ∀ i, Integrable (V i) M) (hW : ∀ i, Integrable (W i) M)
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hknownW : ∀ i, Measurable[F i] (W i))
    (hgross : ∀ i, 1 + (r i - τ₀ * r i * l i) ≠ 0)
    (hstepV : ∀ i, (1 + (r i - τ₀ * r i * l i)) • V i =ᵐ[M]
      M[firmCashFlowAfterTax τ Bu Xu (i + 1) + V (i + 1) | F i])
    (hstepW : ∀ i, (1 + (r i - τ₀ * r i * l i)) • W i =ᵐ[M]
      M[firmCashFlowAfterTax τ Bu Xu (i + 1) + W (i + 1) | F i])
    (htvW : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[W (t + n) | F t]) ω /
        discountDenom (fun j => r j - τ₀ * r j * l j) t (t + n)) atTop (𝓝 0)) :
    (∀ t, V t =ᵐ[M] W t) ↔
      (∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
        (M[V (t + n) | F t]) ω /
          discountDenom (fun j => r j - τ₀ * r j * l j) t (t + n)) atTop (𝓝 0)) :=
  valuation_eq_iff_conditional_transversality
    hCF hV hW hknownV hknownW hgross hstepV hstepW htvW

end MathFinLib.DCF
