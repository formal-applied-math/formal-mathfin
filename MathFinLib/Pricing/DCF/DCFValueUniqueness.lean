/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Transversality

/-!
# Uniqueness of DCF prices for fixed payments and discount rates

Use M = Q with risk-free rates for market pricing, or M = P with fixed
deterministic costs of capital for subjective valuation. Both price processes
must use the same measure, cash flows and rates. Neither martingale-like
growth nor a sign restriction on payments is needed.

## Main results

* `valuation_eq_iff_conditional_transversality`: characterization relative
  to a transversal reference value.
* `valuation_unique_of_conditional_transversality`: uniqueness of prices
  satisfying the corresponding transversality condition.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Problems 1.8 and 1.10 (zero cash flows and nonuniqueness without transversality).
  The result here compares two solutions for the same signed cash flows.

## Tags

discounted cash flow, transversality, uniqueness, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Filtration ℕ m} {CF V W : ℕ → Ω → ℝ} {k : ℕ → ℝ}

/-- Fix the cash-flow process, probability measure and deterministic discount
rates. Suppose W satisfies the one-period pricing equation and transversality.
Prices V satisfying the same equation agree with W almost surely at every
date if and only if V satisfies transversality. Existence of W is assumed. -/
theorem valuation_eq_iff_conditional_transversality
    (hCF : ∀ i, Integrable (CF (i + 1)) M)
    (hV : ∀ i, Integrable (V i) M) (hW : ∀ i, Integrable (W i) M)
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hknownW : ∀ i, Measurable[F i] (W i))
    (hgross : ∀ i, 1 + k i ≠ 0)
    (hstepV : ∀ i, (1 + k i) • V i =ᵐ[M] M[CF (i + 1) + V (i + 1) | F i])
    (hstepW : ∀ i, (1 + k i) • W i =ᵐ[M] M[CF (i + 1) + W (i + 1) | F i])
    (htvW : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[W (t + n) | F t]) ω / discountDenom k t (t + n)) atTop (𝓝 0)) :
    (∀ t, V t =ᵐ[M] W t) ↔
      (∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
        (M[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) := by
  constructor
  · intro heq t
    have hw := (infinite_valuation_iff_conditional_transversality
      hCF hW (hknownW t) hgross hstepW).mpr (htvW t)
    apply (infinite_valuation_iff_conditional_transversality
      hCF hV (hknownV t) hgross hstepV).mp
    filter_upwards [hw, heq t] with ω hwω heqω
    rw [heqω]
    exact hwω
  · intro htvV t
    have hv := (infinite_valuation_iff_conditional_transversality
      hCF hV (hknownV t) hgross hstepV).mpr (htvV t)
    have hw := (infinite_valuation_iff_conditional_transversality
      hCF hW (hknownW t) hgross hstepW).mpr (htvW t)
    filter_upwards [hv, hw] with ω hvω hwω
    exact tendsto_nhds_unique hvω hwω

/-- Two transversal price processes for the same cash flows and pricing recursion
agree almost surely at every date. No sign restriction is required. -/
theorem valuation_unique_of_conditional_transversality
    (hCF : ∀ i, Integrable (CF (i + 1)) M)
    (hV : ∀ i, Integrable (V i) M) (hW : ∀ i, Integrable (W i) M)
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hknownW : ∀ i, Measurable[F i] (W i))
    (hgross : ∀ i, 1 + k i ≠ 0)
    (hstepV : ∀ i, (1 + k i) • V i =ᵐ[M] M[CF (i + 1) + V (i + 1) | F i])
    (hstepW : ∀ i, (1 + k i) • W i =ᵐ[M] M[CF (i + 1) + W (i + 1) | F i])
    (htvV : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t + n) | F t]) ω / discountDenom k t (t + n)) atTop (𝓝 0))
    (htvW : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[W (t + n) | F t]) ω / discountDenom k t (t + n)) atTop (𝓝 0)) :
    ∀ t, V t =ᵐ[M] W t :=
  (valuation_eq_iff_conditional_transversality hCF hV hW hknownV hknownW
    hgross hstepV hstepW htvW).mpr htvV

end MathFinLib.DCF
