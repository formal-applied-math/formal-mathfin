/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.ValuationEquivalence
public import Mathlib.Tactic

/-!
# Laitenberger–Löffler: cash-flow growth, cost of capital and price-dividend ratios

Jörg Laitenberger and Andreas Löffler (2006), The structure of the distributions
of cash flows and discount rates in multiperiod valuation problems,
OR Spectrum 28, 289–299, Propositions 1 and 2. DOI: 10.1007/s00291-005-0001-8.

A is the reciprocal of the dividend yield where defined.
We state proportionality without dividing by the cash flow. Rates indexed by t
refer to the period from t to t+1. The identities allow signed growth.
The infinite-life limit result is an extension, not a quotation.

## Main results

* `finite_ratio` and `perpetual_ratio_iff`: price-dividend ratios for finite and infinite life.
* `termwise_of_ratio`: agreement for each future payment.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorems 2.2 and 2.3 (background).
* [J. Laitenberger and A. Löffler, *The structure of the distributions of cash flows and
  discount rates in multiperiod valuation problems*][LaitenbergerLoeffler2006],
  Propositions 1 and 2.

## Tags

discounted cash flow, transversality, valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology
namespace MathFinLib.DCF.LaitenbergerLoeffler

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {t : ℕ}

/-- A deterministic next-period price-dividend ratio factors out of the
conditional expectation of the combined payment and ex-dividend value. -/
theorem condExp_payoff_of_deterministic_ratio {B : ℝ}
    (h : V (t+1) =ᵐ[P] B • CF (t+1)) :
    P[CF (t+1) + V (t+1) | F t] =ᵐ[P] (1+B) • P[CF (t+1) | F t] := by
  have he : CF (t+1) + V (t+1) =ᵐ[P] (1+B) • CF (t+1) := by
    filter_upwards [h] with w hw
    change V (t+1) w = B * CF (t+1) w at hw
    change CF (t+1) w + V (t+1) w = (1+B) * CF (t+1) w
    rw [hw]
    ring
  exact (condExp_congr_ae (m := F t) he).trans (condExp_smul _ _ _)

/-- Proposition 1, (ii) and (iii) imply (i). No limit is taken. -/
theorem cost_of_growth_ratio {a b d : ℝ}
    (ha : a ≠ 0) (hv : ∀ᵐ w ∂P, V t w ≠ 0)
    (h0 : V t =ᵐ[P] a • CF t) (h1 : V (t+1) =ᵐ[P] b • CF (t+1))
    (hm : P[CF (t+1) | F t] =ᵐ[P] (1+d) • CF t) :
    costOfCapital P F CF V t =ᵐ[P] fun _ => (1+b)*(1+d)/a-1 := by
  unfold costOfCapital
  apply (return_iff_grossValue (payoff := P[CF (t+1) + V (t+1) | F t]) hv).mpr
  filter_upwards [h0, hm, condExp_payoff_of_deterministic_ratio (F := F) h1] with w he hg hp
  change V t w = a * CF t w at he
  change (P[CF (t+1) | F t]) w = (1+d) * CF t w at hg
  change (P[CF (t+1) + V (t+1) | F t]) w = (1+b) * (P[CF (t+1) | F t]) w at hp
  change (1+((1+b)*(1+d)/a-1)) * V t w = (P[CF (t+1) + V (t+1) | F t]) w
  rw [hp, hg, he]
  field_simp [ha]
  ring

/-- Proposition 1, (i) and (iii) determine gross growth, not its net sign. -/
theorem growth_of_cost_ratio {a b c : ℝ}
    (hb : 1+b ≠ 0)
    (h0 : V t =ᵐ[P] a • CF t) (h1 : V (t+1) =ᵐ[P] b • CF (t+1))
    (hc : (1+c) • V t =ᵐ[P] P[CF (t+1) + V (t+1) | F t]) :
    P[CF (t+1) | F t] =ᵐ[P] ((1+c)*a/(1+b)) • CF t := by
  have hpay := condExp_payoff_of_deterministic_ratio (F := F) h1
  filter_upwards [h0, hc.trans hpay] with w he hp
  change V t w = a * CF t w at he
  change (1+c) * V t w = (1+b) * (P[CF (t+1) | F t]) w at hp
  change (P[CF (t+1) | F t]) w = (1+c)*a/(1+b) * CF t w
  rw [he] at hp
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm _ (1+b), ← hp]
  ring

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {g k r A : ℕ → ℝ} {T s : ℕ}

/-- Proposition 1, (i) and (ii) imply (iii), finite life. -/
theorem finite_ratio
    (h : ValuationInputs P F CF V k T)
    (hCF : ∀ i ≤ T, Integrable (CF i) P)
    (hknown : Measurable[F t] (CF t))
    (hg : DeterministicCashFlowGrowth P F CF g T)
    (hend : V T =ᵐ[P] 0) (ht : t ≤ T) :
    V t =ᵐ[P] cashFlowValueMultiplier g k t T • CF t :=
  valuation_proportional_to_cashFlow h hCF hknown hg hend ht

/-- Perpetual extension. With nonzero current cash flow, convergence of
the deterministic series follows from P-transversality, not an extra premise. -/
theorem perpetual_ratio_iff
    (hCF : ∀ i, Integrable (CF i) P) (hV : ∀ i, Integrable (V i) P)
    (hC : Measurable[F t] (CF t)) (hv : Measurable[F t] (V t))
    (hne : ∀ᵐ w ∂P, CF t w ≠ 0)
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i)
    (hk : ∀ i, 1+k i ≠ 0)
    (hp : ∀ i, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i]) :
    (∀ᵐ w ∂P, Tendsto (fun n =>
      (P[V (t+n) | F t]) w / discountDenom k t (t+n)) atTop (𝓝 0)) ↔
    ∃ L : ℝ, Tendsto (fun n => cashFlowValueMultiplier g k t (t+n)) atTop (𝓝 L) ∧
      V t =ᵐ[P] L • CF t := by
  constructor
  · intro ht
    have hs := (infinite_valuation_iff_conditional_transversality
      (fun i => hCF (i+1)) hV hv hk hp).mpr ht
    have hc : ∀ᵐ w ∂P, ∀ j : ℕ, t ≤ j →
        (P[CF j | F t]) w = discountDenom g t j * CF t w := by
      rw [ae_all_iff]
      intro j
      by_cases hj : t ≤ j
      · have h := condExp_cashFlow_of_growth (T := j) (g := g)
          (fun i _ => hCF i) hC (fun i _ => hg i) hj le_rfl
        filter_upwards [h] with w hw _
        exact hw
      · exact ae_of_all _ fun _ h => (hj h).elim
    obtain ⟨w, hw, hlim, hcond⟩ := (hne.and (hs.and hc)).exists
    have he : (fun n : ℕ => ∑ j ∈ Finset.Ioc t (t+n),
        (P[CF j | F t]) w / discountDenom k t j) =
        fun n => cashFlowValueMultiplier g k t (t+n) * CF t w := by
      funext n
      rw [cashFlowValueMultiplier, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcond j (Finset.mem_Ioc.mp hj).1.le]
      ring
    rw [he] at hlim
    have hL : Tendsto (fun n => cashFlowValueMultiplier g k t (t+n))
        atTop (𝓝 (V t w / CF t w)) := by
      simpa only [mul_div_cancel_right₀ _ hw] using hlim.div_const (CF t w)
    exact ⟨_, hL, (infinite_proportional_value_iff_transversality
      hCF hV hC hv hg hk hp hL).mpr ht⟩
  · rintro ⟨L, hL, hratio⟩
    exact (infinite_proportional_value_iff_transversality
      hCF hV hC hv hg hk hp hL).mp hratio

/-- Proposition 2: s is the date of the payment, not an end of life. -/
theorem termwise_of_ratio
    (he : IsEquivProbMeasure P Q)
    (hP : ∀ i ≤ s, Integrable (CF i) P) (hQ : ∀ i ≤ s, Integrable (CF i) Q)
    (hc : Measurable[F t] (CF t))
    (hg : DeterministicCashFlowGrowth P F CF g s)
    (hv : ∀ i < s, V (i+1) =ᵐ[P] A (i+1) • CF (i+1))
    (ha : ∀ i < s, 1+A (i+1) ≠ 0)
    (hk : ∀ i < s, 1+k i ≠ 0) (hr : ∀ i < s, 1+r i ≠ 0)
    (hp : ∀ i < s, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hq : ∀ i < s, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i])
    (hts : t ≤ s) :
    (fun w => (P[CF s | F t]) w / discountDenom k t s) =ᵐ[Q]
      fun w => (Q[CF s | F t]) w / discountDenom r t s :=
  valuation_equivalence_of_proportional_value he hP hQ hc hg hv ha hk hr hp hq hts le_rfl

end MathFinLib.DCF.LaitenbergerLoeffler
