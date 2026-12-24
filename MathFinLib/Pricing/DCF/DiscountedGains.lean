/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler, Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.RiskNeutralValuation
public import MathFinLib.Pricing.FTAP.DalangMortonWillinger
public import Mathlib.Tactic.Ring

/-!
# Discounted gains and the risk-neutral pricing recursion

For deterministic risk-free rates, the discounted gains process includes the ex-payment
value and all discounted payments through the current date. Setting `CF 0 = 0` gives
the convention where payments start at date one.
The equivalence of Q (a probability measure) to P, adaptedness and integrability are
separate hypotheses; the recursion alone does not imply them.

## Main definitions

* `discountedPayments`, `discountedGains`

## Main results

* `isEMM_discountedGains_iff`: the gains martingale condition is equivalent to the
  one-period risk-neutral pricing recursion under the stated analytic assumptions.
* `valuationWithContinuation_of_isEMM`: conditional DCF through a finite cutoff under an EMM.
* `noArbitrage_discountedGains_iff_exists_riskNeutral`: the finite-horizon FTAP
  for the single dividend-paying asset, with bounded payments and values.

## References

* [R. C. Dalang, A. Morton, W. Willinger, *Equivalent martingale measures and no-arbitrage in
  stochastic securities market models*][DalangMortonWillinger1990].
  Applied here to cum-dividend gains.
* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, equivalent martingale measure, risk-neutral valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- The cumulative discounted payments from date zero through `t`. -/
noncomputable def discountedPayments (r : ℕ → ℝ) (CF : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  ∑ s ∈ Finset.range (t + 1), (discountDenom r 0 s)⁻¹ • CF s

/-- Discounted ex-payment value plus cumulative discounted payments. -/
noncomputable def discountedGains (r : ℕ → ℝ) (CF V : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun t => (discountDenom r 0 t)⁻¹ • V t + discountedPayments r CF t

/-- The cumulative discounted payments are integrable when each payment is integrable. -/
theorem integrable_discountedPayments {Q : Measure Ω} {CF : ℕ → Ω → ℝ} (r : ℕ → ℝ)
    {t : ℕ} (hCF : ∀ i ≤ t, Integrable (CF i) Q) :
    Integrable (discountedPayments r CF t) Q := by
  unfold discountedPayments
  refine integrable_finsetSum' _ fun s hs ↦ ?_
  change Integrable (fun ω ↦ (discountDenom r 0 s)⁻¹ * CF s ω) Q
  exact (hCF s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).const_mul _

/-- Discounted payments through `t` are known at `t` when each payment is known on its date. -/
theorem stronglyMeasurable_discountedPayments {F : Filtration ℕ m}
    {CF : ℕ → Ω → ℝ} (r : ℕ → ℝ) {t : ℕ}
    (hCFknown : ∀ i ≤ t, Measurable[F i] (CF i)) :
    StronglyMeasurable[F t] (discountedPayments r CF t) := by
  unfold discountedPayments
  refine Finset.stronglyMeasurable_sum _ fun s hs ↦ ?_
  have hs' : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  exact ((hCFknown s hs').stronglyMeasurable.mono (F.mono hs')).const_smul _

/-- The discounted gains are adapted when payments and ex-payment values are adapted. -/
theorem stronglyMeasurable_discountedGains {F : Filtration ℕ m}
    {CF V : ℕ → Ω → ℝ} (r : ℕ → ℝ) {t : ℕ}
    (hCFknown : ∀ i ≤ t, Measurable[F i] (CF i))
    (hVknown : Measurable[F t] (V t)) :
    StronglyMeasurable[F t] (discountedGains r CF V t) :=
  (hVknown.stronglyMeasurable.const_smul _).add (stronglyMeasurable_discountedPayments r hCFknown)

/-- For a probability measure Q equivalent to P, deterministic positive gross risk-free rates,
adapted integrable payments and values, a discounted gains martingale up to the
horizon is equivalent to the almost sure one-period risk-neutral pricing recursion. -/
theorem isEMM_discountedGains_iff {P Q : Measure Ω} {F : Filtration ℕ m}
    {CF V : ℕ → Ω → ℝ} {r : ℕ → ℝ} {T : ℕ}
    (hequiv : IsEquivProbMeasure P Q)
    (hr : ∀ i < T, 0 < 1+r i)
    (hCF : ∀ i ≤ T, Integrable (CF i) Q)
    (hV : ∀ i ≤ T, Integrable (V i) Q)
    (hCFknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hVknown : ∀ i ≤ T, Measurable[F i] (V i)) :
    IsEMM F P (discountedGains r CF V) T Q ↔
      ∀ i < T, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i] := by
  have := hequiv.isProb
  have hA (t : ℕ) (ht : t ≤ T) : Integrable (discountedPayments r CF t) Q :=
    integrable_discountedPayments r fun i hi ↦ hCF i (hi.trans ht)
  have hp (t : ℕ) (ht : t ≤ T) : StronglyMeasurable[F t] (discountedPayments r CF t) :=
    stronglyMeasurable_discountedPayments r fun i hi ↦ hCFknown i (hi.trans ht)
  have hGm (t : ℕ) (ht : t ≤ T) :
      StronglyMeasurable[F t] (discountedGains r CF V t) :=
    stronglyMeasurable_discountedGains r (fun i hi ↦ hCFknown i (hi.trans ht)) (hVknown t ht)
  have hGi (t : ℕ) (ht : t ≤ T) : Integrable (discountedGains r CF V t) Q :=
    ((hV t ht).const_mul _).add (hA t ht)
  have hstep (t : ℕ) (ht : t < T) :
      (discountedGains r CF V t =ᵐ[Q] Q[discountedGains r CF V (t+1) | F t]) ↔
      (1+r t) • V t =ᵐ[Q] Q[CF (t+1) + V (t+1) | F t] := by
    have hB := discountDenom_ne_zero (t := 0) (s := t)
      (fun i hi => (hr i hi).ne') ht.le
    have hpay : Integrable ((discountDenom r 0 (t+1))⁻¹ • (CF (t+1) + V (t+1))) Q :=
      ((hCF (t+1) ht).add (hV (t+1) ht)).const_mul _
    have heq : discountedGains r CF V (t+1) =
        (discountDenom r 0 (t+1))⁻¹ • (CF (t+1) + V (t+1)) +
          discountedPayments r CF t := by
      funext ω
      simp only [discountedGains, discountedPayments,
        Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hc : Q[discountedGains r CF V (t+1) | F t] =ᵐ[Q]
        (discountDenom r 0 (t+1))⁻¹ • Q[CF (t+1) + V (t+1) | F t] +
          discountedPayments r CF t := by
      rw [heq]
      filter_upwards [condExp_add hpay (hA t ht.le) (F t),
        condExp_smul (discountDenom r 0 (t+1))⁻¹ (CF (t+1) + V (t+1)) (F t)
          (μ := Q)] with ω hadd hsmul
      rw [hadd]
      simp only [Pi.add_apply]
      rw [hsmul, condExp_of_stronglyMeasurable (F.le t) (hp t ht.le) (hA t ht.le)]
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

/-- An equivalent martingale measure of the discounted gains prices the cash flows through a
cutoff and the ex-payment continuation at that cutoff. -/
theorem valuationWithContinuation_of_isEMM {P Q : Measure Ω} {F : Filtration ℕ m}
    {CF V : ℕ → Ω → ℝ} {r : ℕ → ℝ} {T t u : ℕ}
    (hQ : IsEMM F P (discountedGains r CF V) T Q)
    (hr : ∀ i < T, 0 < 1 + r i)
    (hCF : ∀ i ≤ T, Integrable (CF i) Q) (hV : ∀ i ≤ T, Integrable (V i) Q)
    (hCFknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hVknown : ∀ i ≤ T, Measurable[F i] (V i)) (htu : t ≤ u) (hu : u ≤ T) :
    V t =ᵐ[Q] fun ω ↦
      (∑ s ∈ Finset.Ioc t u, (Q[CF s | F t]) ω / discountDenom r t s) +
        (Q[V u | F t]) ω / discountDenom r t u := by
  haveI := hQ.isProb
  exact valuationWithContinuation (fun i hi ↦ hCF (i + 1) hi) hV (hVknown t (htu.trans hu))
    (fun i hi ↦ (hr i hi).ne')
    ((isEMM_discountedGains_iff hQ.toIsEquivProbMeasure hr hCF hV hCFknown hVknown).mp hQ) htu hu

/-- **Finite-horizon FTAP for a dividend-paying asset.** With deterministic positive gross
rates and bounded adapted payments and ex-payment values, no arbitrage for the discounted
cum-dividend gains is equivalent to an equivalent probability measure satisfying the
one-period risk-neutral pricing equation. Boundedness ensures both processes are integrable
under the measure supplied by Dalang–Morton–Willinger. -/
theorem noArbitrage_discountedGains_iff_exists_riskNeutral {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {r : ℕ → ℝ} {T : ℕ} {C : ℝ}
    (hr : ∀ i < T, 0 < 1 + r i)
    (hCFknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hVknown : ∀ i ≤ T, Measurable[F i] (V i))
    (hCFbounded : ∀ i ≤ T, ∀ ω, ‖CF i ω‖ ≤ C)
    (hVbounded : ∀ i ≤ T, ∀ ω, ‖V i ω‖ ≤ C) :
    NoArbitrage F P (discountedGains r CF V) T ↔
      ∃ Q : Measure Ω, IsEquivProbMeasure P Q ∧
        ∀ i < T, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i] := by
  have bridge (Q : Measure Ω) (hequiv : IsEquivProbMeasure P Q) := by
    have := hequiv.isProb
    exact isEMM_discountedGains_iff hequiv hr
      (fun i hi ↦ Integrable.of_bound
        ((hCFknown i hi).mono (F.le i) le_rfl).aestronglyMeasurable C
        (ae_of_all Q (hCFbounded i hi)))
      (fun i hi ↦ Integrable.of_bound
        ((hVknown i hi).mono (F.le i) le_rfl).aestronglyMeasurable C (ae_of_all Q (hVbounded i hi)))
      hCFknown hVknown
  refine (noArbitrage_iff_exists_isEMM (fun t ht ↦ stronglyMeasurable_discountedGains r
    (fun i hi ↦ hCFknown i (hi.trans ht)) (hVknown t ht))).trans ?_
  exact ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q, hQ.toIsEquivProbMeasure, (bridge Q hQ.toIsEquivProbMeasure).mp hQ⟩,
    fun ⟨Q, hequiv, h⟩ ↦ ⟨Q, (bridge Q hequiv).mpr h⟩⟩

end MathFinLib.DCF
