/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.ContinuationValue
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Infinite-horizon pricing with transversality

For a fixed pricing measure, the conditional expected deflated continuation tends
to zero. This selects at most one adapted integrable price for given dividends.
This is a fixed-measure uniqueness result, not uniqueness of the pricing measure.
## Main definitions

* `RiskNeutralTransversality` requires almost sure decay of conditional
  expectations of deflated future values at each fixed date.

## Main results

* `deflated_price_finite` iterates the deflated pricing recursion.
* `riskNeutral_infinite_valuation` gives convergence of chronological sums.
* `riskNeutral_value_unique` proves fixed-measure uniqueness with a nonzero deflator.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFin

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- The transversality condition at every fixed valuation date: the risk-neutral
conditional expectation of the future firm value deflated by the money-market account
converges almost surely to zero. No pathwise or L¹ convergence is assumed. The
definition itself imposes neither positivity of `B` nor integrability; a financial
account interpretation requires these conditions separately. -/
def RiskNeutralTransversality (Q : Measure Ω) (F : Filtration ℕ m)
    (B V : (ℕ → Ω → ℝ)) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂Q, Tendsto (fun n =>
    (Q[(fun x => V (t + n) x / B (t + n) x) | F t]) ω) atTop (𝓝 0)

/-- Iteration of the deflated one-period pricing equation. -/
theorem deflated_price_finite
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {C X : ℕ → Ω → ℝ} {t u : ℕ}
    (hC : ∀ i, Integrable (C (i + 1)) Q)
    (hX : ∀ i, Integrable (X i) Q)
    (hknown : Measurable[F t] (X t))
    (hstep : ∀ i, X i =ᵐ[Q] Q[C (i + 1) + X (i + 1) | F i])
    (htu : t ≤ u) :
    X t =ᵐ[Q] fun ω =>
      (∑ s ∈ Finset.Ioc t u, (Q[C s | F t]) ω) + (Q[X u | F t]) ω := by
  simpa [DCF.discountDenom] using DCF.valuationWithContinuation (P := Q)
    (CF := C) (V := X) (k := fun _ ↦ 0) (T := u)
    (fun i _ ↦ hC i) (fun i _ ↦ hX i) hknown (by simp)
    (fun i _ ↦ by simpa using hstep i) htu le_rfl

/-- Transversality implies convergence of chronological sums of deflated dividends.
This identity does not assume positivity of `B`; interpreting it as a money-market
account requires that additional condition. -/
theorem riskNeutral_infinite_valuation
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {B C V : (ℕ → Ω → ℝ)} (t : ℕ)
    (hC : ∀ i, Integrable (fun ω => C (i + 1) ω / B (i + 1) ω) Q)
    (hV : ∀ i, Integrable (fun ω => V i ω / B i ω) Q)
    (hknown : Measurable[F t] (fun ω => V t ω / B t ω))
    (hstep : ∀ i, (fun ω => V i ω / B i ω) =ᵐ[Q]
      Q[(fun ω => C (i + 1) ω / B (i + 1) ω) +
        (fun ω => V (i + 1) ω / B (i + 1) ω) | F i])
    (htv : RiskNeutralTransversality Q F B V) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      (Q[(fun x => C s x / B s x) | F t]) ω) atTop (𝓝 (V t ω / B t ω)) := by
  have hf : ∀ᵐ ω ∂Q, ∀ n : ℕ, V t ω / B t ω =
      (∑ s ∈ Finset.Ioc t (t + n), (Q[(fun x => C s x / B s x) | F t]) ω) +
      (Q[(fun x => V (t + n) x / B (t + n) x) | F t]) ω := by
    rw [ae_all_iff]
    intro n
    exact deflated_price_finite hC hV hknown hstep (Nat.le_add_right t n)
  filter_upwards [hf, htv t] with ω hf ht
  have heq : (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      (Q[(fun x => C s x / B s x) | F t]) ω) =
      fun n => V t ω / B t ω - (Q[(fun x => V (t + n) x / B (t + n) x) | F t]) ω := by
    funext n
    linarith [hf n]
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub ht

/-- For a fixed pricing measure and cash-flow process, two transversal firm values
 satisfying the deflated one-period pricing identity coincide at every date. -/
theorem riskNeutral_value_unique
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {CF V B W : (ℕ → Ω → ℝ)}
    (hB : ∀ i, ∀ᵐ ω ∂Q, B i ω ≠ 0)
    (hCF : ∀ i, Integrable (fun ω => CF (i + 1) ω / B (i + 1) ω) Q)
    (hV : ∀ i, Integrable (fun ω => V i ω / B i ω) Q)
    (hW : ∀ i, Integrable (fun ω => W i ω / B i ω) Q)
    (hknownV : ∀ i, Measurable[F i] (fun ω => V i ω / B i ω))
    (hknownW : ∀ i, Measurable[F i] (fun ω => W i ω / B i ω))
    (hstepV : ∀ i, (fun ω => V i ω / B i ω) =ᵐ[Q]
      Q[(fun ω => CF (i + 1) ω / B (i + 1) ω) +
        (fun ω => V (i + 1) ω / B (i + 1) ω) | F i])
    (hstepW : ∀ i, (fun ω => W i ω / B i ω) =ᵐ[Q]
      Q[(fun ω => CF (i + 1) ω / B (i + 1) ω) +
        (fun ω => W (i + 1) ω / B (i + 1) ω) | F i])
    (htransV : RiskNeutralTransversality Q F B V)
    (htransW : RiskNeutralTransversality Q F B W) :
    ∀ i, V i =ᵐ[Q] W i := by
  intro i
  have hv := riskNeutral_infinite_valuation i hCF hV (hknownV i) hstepV htransV
  have hw := riskNeutral_infinite_valuation i hCF hW (hknownW i) hstepW htransW
  filter_upwards [hv, hw, hB i] with ω hvl hwl hb
  have heq := tendsto_nhds_unique hvl hwl
  exact (mul_right_cancel₀ hb) ((div_eq_div_iff hb hb).mp heq)

end MathFin
