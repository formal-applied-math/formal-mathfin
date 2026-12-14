/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.RiskNeutralValuation
public import MathFin.Pricing.FTAP.FTAP
public import Mathlib.Tactic.Ring

/-!
# Discounted gains and the risk-neutral pricing recursion

For deterministic risk-free rates, the discounted gains process includes the ex-payment
value and all discounted payments through the current date, starting at date one.
The equivalence of Q (a probability measure) to P, adaptedness and integrability are
separate hypotheses; the recursion alone does not imply them.

## Main definitions

* `discountedPayments`, `discountedGains`

## Main results

* `isEMM_discountedGains_iff`: the gains martingale condition is equivalent to the
  one-period risk-neutral pricing recursion under the stated analytic assumptions.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, equivalent martingale measure, risk-neutral valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFin.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- The cumulative payments discounted to date zero, excluding date zero itself. -/
noncomputable def discountedPayments (r : ℕ → ℝ) (CF : Process Ω) (t : ℕ) : Ω → ℝ :=
  ∑ s ∈ Finset.Ioc 0 t, (discountDenom r 0 s)⁻¹ • CF s

/-- Discounted ex-payment value plus cumulative discounted payments. -/
noncomputable def discountedGains (r : ℕ → ℝ) (CF V : Process Ω) : Process Ω :=
  fun t => (discountDenom r 0 t)⁻¹ • V t + discountedPayments r CF t

/-- For a probability measure Q equivalent to P, deterministic positive gross risk-free rates,
adapted integrable payments and values, a discounted gains martingale up to the
horizon is equivalent to the almost sure one-period risk-neutral pricing recursion. -/
theorem isEMM_discountedGains_iff {P Q : Measure Ω} {F : Filtration ℕ m}
    {CF V : Process Ω} {r : ℕ → ℝ} {T : ℕ}
    (hequiv : IsEquivProbMeasure P Q)
    (hr : ∀ i < T, 0 < 1+r i)
    (hCF : ∀ i < T, Integrable (CF (i+1)) Q)
    (hV : ∀ i ≤ T, Integrable (V i) Q)
    (hCFknown : ∀ i < T, Measurable[F (i+1)] (CF (i+1)))
    (hVknown : ∀ i ≤ T, Measurable[F i] (V i)) :
    IsEMM F P (discountedGains r CF V) T Q ↔
      ∀ i < T, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i] := by
  haveI := hequiv.isProb
  have hA (t : ℕ) (ht : t ≤ T) :
      StronglyMeasurable[F t] (discountedPayments r CF t) ∧
        Integrable (discountedPayments r CF t) Q := by
    induction t with
    | zero => simp [discountedPayments, stronglyMeasurable_zero]
    | succ t ih =>
      obtain ⟨hm, hi⟩ := ih (Nat.le_of_succ_le ht)
      rw [discountedPayments, Finset.sum_Ioc_succ_top (Nat.zero_le t)]
      change StronglyMeasurable[F (t+1)]
        (discountedPayments r CF t + (discountDenom r 0 (t+1))⁻¹ • CF (t+1)) ∧
        Integrable
          (discountedPayments r CF t + (discountDenom r 0 (t+1))⁻¹ • CF (t+1)) Q
      exact ⟨(hm.mono (F.mono (Nat.le_succ t))).add
        ((hCFknown t ht).stronglyMeasurable.const_smul _),
        hi.add ((hCF t ht).const_mul _)⟩
  have hGm (t : ℕ) (ht : t ≤ T) :
      StronglyMeasurable[F t] (discountedGains r CF V t) :=
    ((hVknown t ht).stronglyMeasurable.const_smul _).add (hA t ht).1
  have hGi (t : ℕ) (ht : t ≤ T) : Integrable (discountedGains r CF V t) Q :=
    ((hV t ht).const_mul _).add (hA t ht).2
  have hstep (t : ℕ) (ht : t < T) :
      (discountedGains r CF V t =ᵐ[Q] Q[discountedGains r CF V (t+1) | F t]) ↔
      (1+r t) • V t =ᵐ[Q] Q[CF (t+1) + V (t+1) | F t] := by
    have hB := discountDenom_ne_zero (t := 0) (s := t)
      (fun i hi => (hr i hi).ne') ht.le
    have hpay : Integrable ((discountDenom r 0 (t+1))⁻¹ • (CF (t+1) + V (t+1))) Q :=
      ((hCF t ht).add (hV (t+1) ht)).const_mul _
    have heq : discountedGains r CF V (t+1) =
        (discountDenom r 0 (t+1))⁻¹ • (CF (t+1) + V (t+1)) +
          discountedPayments r CF t := by
      funext ω
      simp only [discountedGains, discountedPayments,
        Finset.sum_Ioc_succ_top (Nat.zero_le t), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hc : Q[discountedGains r CF V (t+1) | F t] =ᵐ[Q]
        (discountDenom r 0 (t+1))⁻¹ • Q[CF (t+1) + V (t+1) | F t] +
          discountedPayments r CF t := by
      rw [heq]
      filter_upwards [condExp_add hpay (hA t ht.le).2 (F t),
        condExp_smul (discountDenom r 0 (t+1))⁻¹ (CF (t+1) + V (t+1)) (F t)
          (μ := Q)] with ω hadd hsmul
      rw [hadd]
      simp only [Pi.add_apply]
      rw [hsmul, condExp_of_stronglyMeasurable (F.le t) (hA t ht.le).1 (hA t ht.le).2]
    apply eventually_congr
    filter_upwards [hc] with ω hω
    rw [hω]
    simp only [discountedGains, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      discountDenom_succ r (Nat.zero_le t)]
    rw [add_right_cancel_iff, inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff hB (mul_ne_zero hB (hr t ht).ne')]
    constructor
    · intro h
      apply mul_right_cancel₀ hB
      convert h using 1 <;> ring
    · intro h
      convert congrArg (fun x : ℝ => x * discountDenom r 0 t) h using 1 <;> ring
  constructor
  · intro h t ht
    exact (hstep t ht).mp (h.condExp_eq (Nat.le_succ t) ht).symm
  · intro h
    exact IsEMM.of_condExp_succ hequiv hGm hGi
      (fun t ht => (hstep t ht).mpr (h t ht))

end MathFin.DCF
