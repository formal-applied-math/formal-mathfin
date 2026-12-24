/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# What the right to exercise a put early can be worth

A desk prices an American put with the European formula. How far off can it be? In the
Black–Scholes market without dividends the American put is worth the European put plus the
discounted interest on the strike over the time spent in the exercise region. The probability of
that region is at most one, so the difference is at most the interest on the strike,
`K (1 - e^{-rT})`, whatever the spot and the volatility (`premium_le`).

For a strike of 100, six months and a rate of 4%, the European formula is always too low, and by at
most 2 (`half_year_put`). At a zero rate it is exact (`zero_rate`).

## What the library supplies

* `americanPrice_eq_price_europeanPut_add_premium`: the premium as an integral over the exercise
  region.
* `price_europeanPut_lt_americanPrice_iff`: the premium is positive exactly for a positive rate.

## What it does not supply

The bound itself needs no model: it is the put–call inequality for American options. What the
formula adds is the integrand, the probability of the exercise region at each time. The bound does
not see the spot, and far out of the money the true premium is much smaller. It is for a stock
without dividends. With a negative yield it fails: at a zero rate it would be zero, and the premium
is positive (`bsDivPutPrice_lt_americanPutValue_iff`).

## Source

P. Carr, R. A. Jarrow and R. Myneni, *Alternative characterizations of American put options*
(1992), for the premium formula. The contract is illustrative.
-/

@[expose] public section

namespace MathFinLibExamples.EarlyExercisePremium

open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open MathFinLib.BlackScholes.AmericanPut.Stopping
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S₀ m r σ K : ℝ} {T : ℝ≥0}

/-- The price of the American put less the price of the European put, in the Black–Scholes market
under its pricing measure for the horizon `T`. -/
noncomputable def premium (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (S₀ m r σ K : ℝ) (T : ℝ≥0) : ℝ :=
  (market μ hWmeas S₀ m r σ).americanPrice (constGirsanovMeasure hW hWmeas ((m - r) / σ) T)
      (europeanPutPayoff K) T -
    (market μ hWmeas S₀ m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) T)
      (europeanPut K T)

/-- **Early exercise is worth at most the interest on the strike**, at every spot and volatility. -/
theorem premium_le (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hσ : 0 < σ) (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S₀)
    (hT : 0 < T) : premium hW hWmeas S₀ m r σ K T ≤ K * (1 - Real.exp (-r * T)) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) T
  rw [premium, americanPrice_eq_price_europeanPut_add_premium hWmeas hW hpaths hσ le_rfl hK hr hS
    hT, add_sub_cancel_left]
  have hFTC : ∫ u in (0 : ℝ)..T, Real.exp (-r * u) * (r * K) = K * (1 - Real.exp (-r * T)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -K * Real.exp (-r * u))
      (fun u _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp only [mul_zero, Real.exp_zero]
      ring
    · convert! (((hasDerivAt_id u).const_mul (-r)).exp).const_mul (-K) using 1
      simp only [id]
      ring
  rw [← hFTC, intervalIntegral.integral_of_le T.coe_nonneg,
    intervalIntegral.integral_of_le T.coe_nonneg]
  have h0 (u : ℝ) : 0 ≤ Real.exp (-r * u) * (r * K) := by positivity
  exact integral_mono_of_nonneg (ae_of_all _ fun u ↦ mul_nonneg (h0 u) measureReal_nonneg)
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun u ↦ mul_le_of_le_one_right (h0 u) measureReal_le_one)

/-- **A six-month put struck at 100, at a rate of 4%.** At every spot and volatility the European
price is too low for the American put, by at most 2. -/
theorem half_year_put (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hσ : 0 < σ) (hS : 0 < S₀) :
    0 < premium hW hWmeas S₀ m (4 / 100) σ 100 (1 / 2) ∧
      premium hW hWmeas S₀ m (4 / 100) σ 100 (1 / 2) ≤ 2 := by
  refine ⟨sub_pos.mpr ((price_europeanPut_lt_americanPrice_iff hWmeas hW hpaths hσ le_rfl
    (by norm_num) (by norm_num) hS (by norm_num)).mpr (by norm_num)), ?_⟩
  refine (premium_le hW hWmeas hpaths hσ (by norm_num) (by norm_num) hS (by norm_num)).trans ?_
  have h := Real.add_one_le_exp (-(4 / 100) * ((1 / 2 : ℝ≥0) : ℝ))
  push_cast at h ⊢
  linarith

/-- **At a zero rate early exercise is worth nothing**: the two prices agree. -/
theorem zero_rate (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) (hσ : 0 < σ) (hK : 0 < K) (hS : 0 < S₀) (hT : 0 < T) :
    premium hW hWmeas S₀ m 0 σ K T = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using premium_le (m := m) hW hWmeas hpaths hσ hK le_rfl hS hT
  · rw [premium, americanPrice_eq_price_europeanPut_add_premium hWmeas hW hpaths hσ le_rfl hK le_rfl
      hS hT]
    simp

end MathFinLibExamples.EarlyExercisePremium
