/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler, Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.ProportionalValue
public import MathFinLib.Pricing.DCF.Transversality
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-!
# Infinite-horizon valuation with deterministic cash-flow growth

Convergence of the deterministic cash-flow multiplier is distinct from
transversality of the firm value. Under the one-period valuation equations,
the limiting multiplier represents the firm value if and only if the
subjective conditional continuation vanishes.

For constant growth and cost of capital, positive gross rates and growth below
the cost of capital imply convergence of the multiplier to (1 + g)/(k - g).
They do not alone imply transversality of an independently given value process.

## Main results

* `cashFlowValueMultiplier_const_eq`
* `cashFlowValueMultiplier_const_limit`
* `cashFlow_partialSums_eq_multiplier` factors the conditional sums on one full-measure set.
* `gordon_growth_diverges` gives divergence to positive infinity at positive current cash flow
  when growth meets or exceeds the cost of capital.
* `infinite_proportional_value_iff_transversality`
* `gordon_growth_iff_transversality`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorem 2.2, p. 59.
* [M. J. Gordon and E. Shapiro, *Capital Equipment Analysis: The Required Rate of
  Profit*][GordonShapiro1956]

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

/-- A constant gross rate gives a power over an interval starting at any date. -/
theorem discountDenom_const_add (a : ℝ) (t n : ℕ) :
    discountDenom (fun _ => a) t (t+n) = (1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, discountDenom_succ _ (Nat.le_add_right t n), ih, pow_succ]

/-- The finite geometric multiplier, with the first payment one period ahead. -/
theorem cashFlowValueMultiplier_const_eq (g k : ℝ) (t n : ℕ)
    (hk : 1+k ≠ 0) (hgk : g ≠ k) :
    cashFlowValueMultiplier (fun _ => g) (fun _ => k) t (t+n) =
      (1+g)/(k-g) * (1-((1+g)/(1+k))^n) := by
  let q : ℝ := (1+g)/(1+k)
  have hq : (1+g)/(k-g) * (1-q) = q := by
    have hdiff : k-g ≠ 0 := sub_ne_zero.mpr (Ne.symm hgk)
    dsimp [q]
    field_simp [hk, hdiff]; ring
  change cashFlowValueMultiplier (fun _ => g) (fun _ => k) t (t+n) =
    (1+g)/(k-g) * (1-q^n)
  induction n with
  | zero => simp [cashFlowValueMultiplier]
  | succ n ih =>
    have hp : discountDenom (fun _ => g) t (t+(n+1)) /
        discountDenom (fun _ => k) t (t+(n+1)) = q^(n+1) := by
      rw [discountDenom_const_add, discountDenom_const_add]
      exact (div_pow _ _ _).symm
    rw [Nat.add_succ]
    unfold cashFlowValueMultiplier at *
    rw [Finset.sum_Ioc_succ_top (Nat.le_add_right t n), ih]
    have hp' : discountDenom (fun _ => g) t (t+n+1) /
        discountDenom (fun _ => k) t (t+n+1) = q^(n+1) := hp
    rw [hp', pow_succ]
    calc
      _ = (1+g)/(k-g) * (1-q^n) + q^n * q := by ring
      _ = (1+g)/(k-g) * (1-q^n) +
          q^n * ((1+g)/(k-g) * (1-q)) := by rw [hq]
      _ = _ := by ring

/-- The constant-rate multiplier converges without a condition on firm value. -/
theorem cashFlowValueMultiplier_const_limit (g k : ℝ) (t : ℕ)
    (hg : 0 ≤ 1+g) (hk : 0 < 1+k) (hgk : g < k) :
    Tendsto (fun n => cashFlowValueMultiplier (fun _ => g) (fun _ => k) t (t+n))
      atTop (𝓝 ((1+g)/(k-g))) := by
  let q : ℝ := (1+g)/(1+k)
  have hq0 : 0 ≤ q := div_nonneg hg hk.le
  have hqlt : q < 1 := (div_lt_iff₀ hk).2 (by linarith)
  have hpow : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hqlt
  have he : (fun n => cashFlowValueMultiplier (fun _ => g) (fun _ => k) t (t+n)) =
      fun n => (1+g)/(k-g) * (1-q^n) := by
    funext n
    exact cashFlowValueMultiplier_const_eq g k t n hk.ne' hgk.ne
  rw [he]
  have hsub : Tendsto (fun n : ℕ => 1-q^n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hpow
  simpa only [mul_one] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1+g)/(k-g))
      atTop (𝓝 ((1+g)/(k-g)))).mul hsub

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ}
  {g k : ℕ → ℝ} {t : ℕ}

/-- All finite conditional sums factor through the same current cash flow. -/
theorem cashFlow_partialSums_eq_multiplier
    (hCF : ∀ i, Integrable (CF i) P)
    (hknown : Measurable[F t] (CF t))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i) (k : ℕ → ℝ) :
    ∀ᵐ ω ∂P, (fun n => ∑ s ∈ Finset.Ioc t (t+n),
      (P[CF s | F t]) ω / discountDenom k t s) =
        fun n => cashFlowValueMultiplier g k t (t+n) * CF t ω := by
  have hc : ∀ᵐ ω ∂P, ∀ s : ℕ, t ≤ s →
      (P[CF s | F t]) ω = discountDenom g t s * CF t ω := by
    rw [ae_all_iff]
    intro s
    by_cases hts : t ≤ s
    · have h := condExp_cashFlow_of_growth (T := s)
        (fun i _ => hCF i) hknown (fun i _ => hg i) hts le_rfl
      filter_upwards [h] with ω hw _
      exact hw
    · exact ae_of_all _ fun _ hs => (hts hs).elim
  filter_upwards [hc] with ω hc
  funext n
  rw [cashFlowValueMultiplier, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hc s (Finset.mem_Ioc.mp hs).1.le]
  ring

/-- At or above the cost of capital every discounted growth factor is at least
one, including when the two rates coincide. -/
theorem cashFlowValueMultiplier_const_atTop {a b : ℝ} (t : ℕ) (hb : 0 < 1+b) (hba : b ≤ a) :
    Tendsto (fun n ↦ cashFlowValueMultiplier (fun _ ↦ a) (fun _ ↦ b) t (t+n)) atTop atTop := by
  have hq : 1 ≤ (1+a)/(1+b) := (le_div_iff₀ hb).2 (by linarith)
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  change (n : ℝ) ≤ cashFlowValueMultiplier (fun _ ↦ a) (fun _ ↦ b) t (t+n)
  induction n with
  | zero => simp [cashFlowValueMultiplier]
  | succ n ih =>
    unfold cashFlowValueMultiplier at *
    rw [Nat.cast_succ, Nat.add_succ, Finset.sum_Ioc_succ_top (Nat.le_add_right t n)]
    refine add_le_add ih ?_
    rw [Nat.add_assoc, discountDenom_const_add, discountDenom_const_add, ← div_pow]
    exact one_le_pow₀ hq

/-- The divergent Gordon–Shapiro branch. At every scenario outside a null set
with positive current cash flow the discounted conditional sums grow without bound.
At zero current cash flow every partial sum is zero. -/
theorem gordon_growth_diverges {a b : ℝ}
    (hCF : ∀ i, Integrable (CF i) P)
    (hknown : Measurable[F t] (CF t))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+a) • CF i)
    (hb : 0 < 1+b) (hba : b ≤ a) :
    ∀ᵐ ω ∂P,
      let sums := fun n => ∑ s ∈ Finset.Ioc t (t+n),
        (P[CF s | F t]) ω / discountDenom (fun _ ↦ b) t s
      (0 < CF t ω → Tendsto sums atTop atTop) ∧ (CF t ω = 0 → ∀ n, sums n = 0) := by
  filter_upwards [cashFlow_partialSums_eq_multiplier (g := fun _ ↦ a) hCF hknown hg
    (fun _ ↦ b)] with ω he
  rw [he]
  exact ⟨fun h ↦ (cashFlowValueMultiplier_const_atTop t hb hba).atTop_mul_const h,
    fun h n ↦ by simp [h]⟩

/-- At a fixed date the limit of expected discounted cash-flow partial sums is
the current cash flow multiplied by the limit of the deterministic multiplier. -/
theorem cashFlow_partialSums_limit {L : ℝ}
    (hCF : ∀ i, Integrable (CF i) P)
    (hknown : Measurable[F t] (CF t))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i)
    (hL : Tendsto (fun n => cashFlowValueMultiplier g k t (t+n)) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t+n),
      (P[CF s | F t]) ω / discountDenom k t s) atTop (𝓝 (L * CF t ω)) := by
  filter_upwards [cashFlow_partialSums_eq_multiplier hCF hknown hg k] with ω he
  rw [he]
  exact hL.mul tendsto_const_nhds

/-- Given convergent multipliers and the one-period pricing equations,
proportionality of the value is equivalent to subjective conditional transversality. -/
theorem infinite_proportional_value_iff_transversality {L : ℝ}
    (hCF : ∀ i, Integrable (CF i) P)
    (hV : ∀ i, Integrable (V i) P)
    (hknownCF : Measurable[F t] (CF t))
    (hknownV : Measurable[F t] (V t))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i)
    (hk : ∀ i, 1+k i ≠ 0)
    (hstep : ∀ i, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hL : Tendsto (fun n => cashFlowValueMultiplier g k t (t+n)) atTop (𝓝 L)) :
    (V t =ᵐ[P] L • CF t) ↔
      (∀ᵐ ω ∂P, Tendsto (fun n =>
        (P[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) := by
  have hlim := cashFlow_partialSums_limit hCF hknownCF hg hL
  rw [← infinite_valuation_iff_conditional_transversality
    (fun i => hCF (i+1)) hV hknownV hk hstep]
  constructor
  · intro hv
    filter_upwards [hv, hlim] with ω hv hl
    change V t ω = L * CF t ω at hv
    rw [hv]
    exact hl
  · intro hv
    filter_upwards [hv, hlim] with ω hv hl
    exact tendsto_nhds_unique hv hl

/-- Gordon-Shapiro valuation of an independently given firm value is equivalent
to subjective conditional transversality when constant growth is below constant
cost of capital. No automatic transfer from the risk-neutral condition is assumed. -/
theorem gordon_growth_iff_transversality {a b : ℝ}
    (hCF : ∀ i, Integrable (CF i) P)
    (hV : ∀ i, Integrable (V i) P)
    (hknownCF : Measurable[F t] (CF t))
    (hknownV : Measurable[F t] (V t))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+a) • CF i)
    (ha : 0 ≤ 1+a) (hb : 0 < 1+b) (hab : a < b)
    (hstep : ∀ i, (1+b) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i]) :
    (V t =ᵐ[P] ((1+a)/(b-a)) • CF t) ↔
      (∀ᵐ ω ∂P, Tendsto (fun n =>
        (P[V (t+n) | F t]) ω / (1+b)^n) atTop (𝓝 0)) := by
  have h := infinite_proportional_value_iff_transversality
    (g := fun _ => a) (k := fun _ => b) hCF hV hknownCF hknownV hg
    (fun _ => hb.ne') hstep (cashFlowValueMultiplier_const_limit a b t ha hb hab)
  simpa only [discountDenom_const_add] using h

end MathFinLib.DCF
