/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler, Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.CashFlowChangeOfMeasure
public import MathFinLib.Pricing.DCF.GordonGrowth

/-!
# Equivalence of valuation concepts

Finite-horizon and perpetual versions of the termwise conclusion of
Theorem 2.3 of Kruschwitz and Löffler, *Stochastic Discounted Cash Flow*.
The equality concerns each discounted conditional cash-flow expectation, not
just the sum of all payments. The rates of growth, cost of capital and risk-free
interest can vary deterministically with time.

The finite-horizon version derives proportionality from the existing DCF theorem.
The perpetual version explicitly assumes subjective conditional transversality,
as required by the existing Gordon-Shapiro theorem. No transfer of transversality
from Q to P is inferred merely from equivalence of measures.
## Main results

* `valuation_equivalence_of_proportional_value` equates individual discounted
  conditional expectations under the two pricing recursions.
* `valuation_equivalence_finite` derives proportionality from finite-horizon DCF.
* `valuation_equivalence_perpetual_of_transversality` allows time-varying growth and costs.
* `valuation_equivalence_perpetual` covers constant growth and cost of capital.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorem 2.3, p. 60

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {g k r A : ℕ → ℝ} {T t s : ℕ}

/-- The cumulative risk-neutral growth divided by the risk-free denominator
equals cumulative subjective growth divided by the cost-of-capital denominator. -/
theorem discountDenom_growth_ratio
    (hk : ∀ i < T, 1+k i ≠ 0) (hr : ∀ i < T, 1+r i ≠ 0)
    (hts : t ≤ s) (hs : s ≤ T) :
    discountDenom (fun i => (1+r i)*(1+g i)/(1+k i)-1) t s /
      discountDenom r t s = discountDenom g t s / discountDenom k t s := by
  induction s, hts using Nat.le_induction with
  | base => simp
  | succ s hts ih =>
    have hst : s < T := hs
    have hrD := discountDenom_ne_zero (t := t) (s := s) hr hst.le
    have hkD := discountDenom_ne_zero (t := t) (s := s) hk hst.le
    rw [discountDenom_succ _ hts, discountDenom_succ r hts,
      discountDenom_succ g hts, discountDenom_succ k hts]
    have hstep : 1+((1+r s)*(1+g s)/(1+k s)-1) =
        (1+r s)*(1+g s)/(1+k s) := by ring
    rw [hstep]
    calc
      _ = (discountDenom (fun i => (1+r i)*(1+g i)/(1+k i)-1) t s /
          discountDenom r t s) * ((1+g s)/(1+k s)) := by
        field_simp [hrD, hr s hst, hk s hst]
      _ = _ := by
        rw [ih hst.le]
        field_simp [hkD, hk s hst]

/-- Termwise equivalence given proportional next-date value and both pricing
recursions. No assumption on the lifetime of the firm is needed. -/
theorem valuation_equivalence_of_proportional_value
    (hequiv : IsEquivProbMeasure P Q)
    (hP : ∀ i ≤ T, Integrable (CF i) P)
    (hQ : ∀ i ≤ T, Integrable (CF i) Q)
    (hknown : Measurable[F t] (CF t))
    (hg : DeterministicCashFlowGrowth P F CF g T)
    (hV : ∀ i < T, V (i+1) =ᵐ[P] A (i+1) • CF (i+1))
    (hA : ∀ i < T, 1+A (i+1) ≠ 0)
    (hk : ∀ i < T, 1+k i ≠ 0) (hr : ∀ i < T, 1+r i ≠ 0)
    (hp : ∀ i < T, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hq : ∀ i < T, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i])
    (hts : t ≤ s) (hs : s ≤ T) :
    (fun ω => (P[CF s | F t]) ω / discountDenom k t s) =ᵐ[Q]
      fun ω => (Q[CF s | F t]) ω / discountDenom r t s := by
  have hgQ := riskNeutral_deterministicCashFlowGrowth hequiv hg hV hA hk hp hq
  have hp' := condExp_cashFlow_of_growth hP hknown hg hts hs
  have hq' := condExp_cashFlow_of_growth hQ hknown hgQ hts hs
  have hd := discountDenom_growth_ratio (g := g) hk hr hts hs
  filter_upwards [hequiv.ac.ae_le hp', hq'] with ω hp' hq'
  change (P[CF s | F t]) ω = discountDenom g t s * CF t ω at hp'
  change (Q[CF s | F t]) ω =
    discountDenom (fun i => (1+r i)*(1+g i)/(1+k i)-1) t s * CF t ω at hq'
  rw [hp', hq']
  calc
    _ = (discountDenom g t s / discountDenom k t s) * CF t ω := by ring
    _ = _ := by rw [← hd]; ring

/-- With nonnegative gross growth and nonnegative gross costs, the finite
cash-flow value multiplier is nonnegative. -/
theorem cashFlowValueMultiplier_nonneg
    (hg : ∀ i < T, 0 ≤ 1+g i) (hk : ∀ i < T, 0 ≤ 1+k i) :
    0 ≤ cashFlowValueMultiplier g k t T := by
  unfold cashFlowValueMultiplier
  apply Finset.sum_nonneg
  intro s hs
  apply div_nonneg
  · unfold discountDenom
    exact Finset.prod_nonneg fun i hi =>
      hg i ((Finset.mem_Ico.mp hi).2.trans_le (Finset.mem_Ioc.mp hs).2)
  · unfold discountDenom
    exact Finset.prod_nonneg fun i hi =>
      hk i ((Finset.mem_Ico.mp hi).2.trans_le (Finset.mem_Ioc.mp hs).2)

/-- Finite-horizon equivalence of valuation concepts, deriving proportionality
from zero terminal value and deterministic subjective growth. -/
theorem valuation_equivalence_finite
    (hequiv : IsEquivProbMeasure P Q)
    (h : ValuationInputs P F CF V k T)
    (hP : ∀ i ≤ T, Integrable (CF i) P)
    (hQ : ∀ i ≤ T, Integrable (CF i) Q)
    (hknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hg : DeterministicCashFlowGrowth P F CF g T)
    (hg0 : ∀ i < T, 0 ≤ 1+g i)
    (hk : ∀ i < T, 0 < 1+k i) (hr : ∀ i < T, 1+r i ≠ 0)
    (hq : ∀ i < T, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i])
    (hterminal : V T =ᵐ[P] 0) (hts : t ≤ s) (hs : s ≤ T) :
    (fun ω => (P[CF s | F t]) ω / discountDenom k t s) =ᵐ[Q]
      fun ω => (Q[CF s | F t]) ω / discountDenom r t s := by
  apply valuation_equivalence_of_proportional_value
    (A := fun i => cashFlowValueMultiplier g k i T) hequiv hP hQ
    (hknown t (hts.trans hs)) hg _ _ h.gross_ne_zero hr
    (fun i hi => onePeriodGrossValue h hi) hq hts hs
  · intro i hi
    exact valuation_proportional_to_cashFlow h hP (hknown _ (Nat.succ_le_of_lt hi))
      hg hterminal (Nat.succ_le_of_lt hi)
  · intro i _
    have hn := cashFlowValueMultiplier_nonneg (t := i+1) hg0 (fun j hj => (hk j hj).le)
    linarith

/-- Transversality yields a deterministic, nonnegative multiplier even if the
current cash flow can vanish. A single nonzero realization determines the limit.
If all the cash flows at this date vanish almost surely, the value does too. -/
theorem exists_proportional_value_of_transversality
    (hP : ∀ i, Integrable (CF i) P) (hV : ∀ i, Integrable (V i) P)
    (hknown : Measurable[F t] (CF t)) (hknownV : Measurable[F t] (V t))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i)
    (hg0 : ∀ i, 0 ≤ 1+g i) (hk : ∀ i, 0 < 1+k i)
    (hp : ∀ i, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (htv : ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ V t =ᵐ[P] L • CF t := by
  have hlim := (infinite_valuation_iff_conditional_transversality
    (fun i ↦ hP (i+1)) hV hknownV (fun i ↦ (hk i).ne') hp).mpr htv
  have h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ cashFlowValueMultiplier g k t (t+n) * CF t ω)
      atTop (𝓝 (V t ω)) := by
    filter_upwards [hlim, cashFlow_partialSums_eq_multiplier hP hknown hg k] with ω hl he
    rwa [← he]
  by_cases hz : ∀ᵐ ω ∂P, CF t ω = 0
  · refine ⟨0, le_rfl, ?_⟩
    filter_upwards [h, hz] with ω hl hzero
    simp only [hzero, mul_zero] at hl
    exact (tendsto_nhds_unique hl tendsto_const_nhds).trans (zero_mul _).symm
  obtain ⟨ω, hl, hne⟩ : ∃ ω, Tendsto
      (fun n ↦ cashFlowValueMultiplier g k t (t+n) * CF t ω) atTop (𝓝 (V t ω)) ∧ CF t ω ≠ 0 := by
    by_contra! hno
    exact hz (h.mono fun w hw ↦ hno w hw)
  have hA : Tendsto (fun n ↦ cashFlowValueMultiplier g k t (t+n)) atTop (𝓝 (V t ω / CF t ω)) := by
    simpa only [mul_div_cancel_right₀ _ hne] using hl.div_const (CF t ω)
  refine ⟨_, ge_of_tendsto' hA fun n ↦ cashFlowValueMultiplier_nonneg
    (fun i _ ↦ hg0 i) (fun i _ ↦ (hk i).le), ?_⟩
  filter_upwards [h] with w hw
  exact tendsto_nhds_unique hw (hA.mul tendsto_const_nhds)

/-- Termwise perpetual valuation with time-varying deterministic costs and
nonnegative gross growth. Only subjective transversality is used. -/
theorem valuation_equivalence_perpetual_of_transversality
    (hequiv : IsEquivProbMeasure P Q)
    (hP : ∀ i, Integrable (CF i) P) (hQ : ∀ i, Integrable (CF i) Q)
    (hV : ∀ i, Integrable (V i) P)
    (hknown : ∀ i, Measurable[F i] (CF i)) (hknownV : ∀ i, Measurable[F i] (V i))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i)
    (hg0 : ∀ i, 0 ≤ 1+g i) (hk : ∀ i, 0 < 1+k i) (hr : ∀ i, 1+r i ≠ 0)
    (hp : ∀ i, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hq : ∀ i, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i])
    (htv : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[V (i+n) | F i]) ω / discountDenom k i (i+n)) atTop (𝓝 0))
    (hts : t ≤ s) :
    (fun ω => (P[CF s | F t]) ω / discountDenom k t s) =ᵐ[Q]
      fun ω => (Q[CF s | F t]) ω / discountDenom r t s := by
  choose A hA he using fun i ↦ exists_proportional_value_of_transversality hP hV
    (hknown i) (hknownV i) hg hg0 hk hp (htv i)
  exact valuation_equivalence_of_proportional_value (T := s) (A := A)
    hequiv (fun i _ ↦ hP i) (fun i _ ↦ hQ i) (hknown t) (fun i _ ↦ hg i)
    (fun i _ ↦ he (i+1)) (fun i _ ↦ by linarith [hA (i+1)])
    (fun i _ ↦ (hk i).ne') (fun i _ ↦ hr i)
    (fun i _ ↦ hp i) (fun i _ ↦ hq i) hts le_rfl

/-- Perpetual Gordon-Shapiro case. Subjective conditional transversality at
every date supplies the proportionality; there is no assumption of a finite
terminal payment. The conclusion holds for any two finite dates. -/
theorem valuation_equivalence_perpetual {a b : ℝ}
    (hequiv : IsEquivProbMeasure P Q)
    (hP : ∀ i, Integrable (CF i) P) (hQ : ∀ i, Integrable (CF i) Q)
    (hV : ∀ i, Integrable (V i) P)
    (hknown : ∀ i, Measurable[F i] (CF i))
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+a) • CF i)
    (ha : 0 ≤ 1+a) (hb : 0 < 1+b) (hab : a < b)
    (hr : ∀ i, 1+r i ≠ 0)
    (hp : ∀ i, (1+b) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hq : ∀ i, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i])
    (htv : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[V (i+n) | F i]) ω / (1+b)^n) atTop (𝓝 0))
    (hts : t ≤ s) :
    (fun ω => (P[CF s | F t]) ω / discountDenom (fun _ => b) t s) =ᵐ[Q]
      fun ω => (Q[CF s | F t]) ω / discountDenom r t s := by
  apply valuation_equivalence_of_proportional_value
    (T := s) (g := fun _ => a) (A := fun _ => (1+a)/(b-a))
    hequiv (fun i _ => hP i) (fun i _ => hQ i) (hknown t)
    (fun i _ => hg i) _ _ (fun _ _ => hb.ne') (fun i _ => hr i)
    (fun i _ => hp i) (fun i _ => hq i) hts le_rfl
  · intro i _
    exact (gordon_growth_iff_transversality hP hV (hknown (i+1))
      (hknownV (i+1)) hg ha hb hab hp).mpr (htv (i+1))
  · intro i _
    have hn : 0 ≤ (1+a)/(b-a) := div_nonneg ha (sub_pos.mpr hab).le
    linarith

end MathFinLib.DCF
