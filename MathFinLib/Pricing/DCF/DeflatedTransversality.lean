/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.ContinuationValue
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

* `riskNeutral_infinite_valuation` gives convergence of chronological sums.
* `riskNeutral_value_unique` proves fixed-measure uniqueness with a nonzero deflator.
* `DCF.conditional_transversality_iff_deflated_deterministic` relates deflation to date zero and
  discounting from the valuation date, for deterministic rates.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib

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
    have hcut := DCF.valuationWithContinuation (P := Q)
      (CF := fun i ω ↦ C i ω / B i ω) (V := fun i ω ↦ V i ω / B i ω)
      (k := fun _ ↦ 0) (T := t + n) (fun i _ ↦ hC i) (fun i _ ↦ hV i) hknown
      (by simp) (fun i _ ↦ by simpa using hstep i) (Nat.le_add_right t n) le_rfl
    filter_upwards [hcut] with ω hω
    simpa [DCF.discountDenom] using hω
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

namespace DCF

/-- With deterministic nonzero gross factors, discounting the expected continuation from the
valuation date `t` and deflating it to date zero give the same vanishing limit. Positivity and
integrability are not used. Quantified over `t`, the right side is
`RiskNeutralTransversality M F (fun i _ ↦ discountDenom k 0 i) V`. -/
theorem conditional_transversality_iff_deflated_deterministic
    {M : Measure Ω} {F : Filtration ℕ m} {V : ℕ → Ω → ℝ} {k : ℕ → ℝ}
    (h : ∀ i, 1 + k i ≠ 0) (t : ℕ) :
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t + n) | F t]) ω / discountDenom k t (t + n)) atTop (𝓝 0)) ↔
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[(fun x => V (t + n) x / discountDenom k 0 (t + n)) | F t]) ω)
        atTop (𝓝 0)) := by
  have hd : discountDenom k 0 t ≠ 0 :=
    discountDenom_ne_zero (T := t) (fun i _ => h i) le_rfl
  have he : ∀ᵐ ω ∂M, ∀ n : ℕ,
      (M[(fun x => V (t + n) x / discountDenom k 0 (t + n)) | F t]) ω =
        (discountDenom k 0 t)⁻¹ * ((M[V (t + n) | F t]) ω / discountDenom k t (t + n)) := by
    rw [ae_all_iff]
    intro n
    have hc : (fun x => V (t + n) x / discountDenom k 0 (t + n)) =
        (discountDenom k 0 (t + n))⁻¹ • V (t + n) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [hc]
    filter_upwards [condExp_smul (μ := M) (discountDenom k 0 (t + n))⁻¹ (V (t + n)) (F t)]
      with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul,
      ← discountDenom_mul_consecutive k (Nat.zero_le t) (Nat.le_add_right t n), mul_inv]
    ring
  refine eventually_congr (he.mono fun ω hω => ?_)
  rw [funext hω]
  simpa using (tendsto_const_smul_iff₀ (inv_ne_zero hd) (a := (0 : ℝ))).symm

end DCF
end MathFinLib
