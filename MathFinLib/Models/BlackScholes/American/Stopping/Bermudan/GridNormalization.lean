/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.BrownianBellman

/-! # Exact strike and time rescaling of finite-grid American put prices

The deterministic Bellman recursion only sees log drift and Gaussian variance
over each step. Both are unchanged by the Black--Scholes normalization.

## Main results

* `cappedGridTime_scale`: `cappedGridTime (a*T) (a*δ) i = a * cappedGridTime T δ i`.
* `walkStoppingValue_gaussianStepLaw_scale`: for `0 ≤ K`, drift and variance rescaled by `a` and
  rewards related by `Z i (x+d) = K * Z' i x`, the grid recursion for `Z` at `x+d` is `K` times that
  for `Z'` on the grid scaled by `a`.
* `discountedLogPayoff_scale`: for `0 < K` and `k*a = r`, the discounted log payoff at
  `x + log K` is `K` times the strike-`1`, rate-`k` payoff at time `a*t`.
* `brownianGridPrice_scale`: for `0 < K`, `0 < a`, `k*a = r`, `h*a = q` and `2*a = σ^2`, the
  grid price at `x + log K` is `K` times the strike-`1`, volatility-`√2` price on the grid
  scaled by `a`.

## Tags

rescaling, normalization, Bellman recursion, finite-grid American put, Black–Scholes scaling,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

theorem cappedGridTime_scale (a T δ : ℝ≥0) (i : ℕ) :
    cappedGridTime (a*T) (a*δ) i = a*cappedGridTime T δ i := by
  simp only [cappedGridTime,mul_min]
  congr 1
  ring

theorem walkStoppingValue_gaussianStepLaw_scale {Z Z' : ℕ → ℝ → ℝ} {K d β β' σ σ' : ℝ}
    {a : ℝ≥0} (hK : 0 ≤ K) (hβ : β' * (a : ℝ) = β) (hσ : σ' ^ 2 * (a : ℝ) = σ ^ 2)
    (hZ : ∀ i x, Z i (x + d) = K * Z' i x) (T δ : ℝ≥0) (n i : ℕ) (x : ℝ) :
    walkStoppingValue (gaussianStepLaw β σ (cappedGridTime T δ)) Z n i (x+d) =
      K*walkStoppingValue (gaussianStepLaw β' σ' (cappedGridTime (a*T) (a*δ))) Z' n i x := by
  have hlaw : gaussianStepLaw β' σ' (cappedGridTime (a*T) (a*δ)) =
      gaussianStepLaw β σ (cappedGridTime T δ) := by
    funext j
    simp only [gaussianStepLaw, cappedGridTime_scale, NNReal.coe_mul, ← mul_sub, ← mul_assoc,
      hβ, hσ]
  rw [hlaw]
  induction n generalizing i x with
  | zero => exact hZ i x
  | succ n ih =>
    simp only [walkStoppingValue]
    rw [mul_max_of_nonneg _ _ hK, hZ, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [add_right_comm]
    exact ih (i+1) (x+y)

theorem discountedLogPayoff_scale {K r k : ℝ} {a : ℝ≥0}
    (hK : 0 < K) (hk : k * (a : ℝ) = r) (t : ℝ≥0) (x : ℝ) :
    discountedLogPayoff K r t (x+Real.log K) = K*discountedLogPayoff 1 k (a*t) x := by
  have hpay : max (K-Real.exp (x+Real.log K)) 0 = K*max (1-Real.exp x) 0 := by
    rw [mul_max_of_nonneg _ _ hK.le,Real.exp_add,Real.exp_log hK,mul_zero]
    congr 1
    ring
  unfold discountedLogPayoff
  rw [hpay]
  simp only [NNReal.coe_mul,neg_mul,← mul_assoc,hk]
  ring

theorem brownianGridPrice_scale {K r q σ k h : ℝ} {a : ℝ≥0}
    (hK : 0 < K) (ha : 0 < a) (hk : k * (a : ℝ) = r) (hh : h * (a : ℝ) = q)
    (hσ : 2 * (a : ℝ) = σ ^ 2) (T δ : ℝ≥0) (x : ℝ) :
    brownianGridPrice K r q σ T δ (x+Real.log K) =
      K*brownianGridPrice 1 k h (Real.sqrt 2) (a*T) (a*δ) x := by
  have hcount : a*T/(a*δ) = T/δ := mul_div_mul_left T δ ha.ne'
  have hβ : (k-h-(Real.sqrt 2)^2/2)*(a : ℝ) = r-q-σ^2/2 := by
    rw [Real.sq_sqrt zero_le_two]
    nlinarith [hk,hh,hσ]
  have hv : (Real.sqrt 2)^2*(a : ℝ) = σ^2 := by
    rwa [Real.sq_sqrt zero_le_two]
  unfold brownianGridPrice
  rw [hcount]
  apply walkStoppingValue_gaussianStepLaw_scale hK.le hβ hv
  intro i y
  rw [cappedGridTime_scale]
  exact discountedLogPayoff_scale hK hk _ y

theorem brownianGridPrice_normalization {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (T δ : ℝ≥0) (x : ℝ) :
    brownianGridPrice K r q σ T δ (x+Real.log K) =
      K*brownianGridPrice 1 (normalizedRate r σ) (normalizedRate q σ) (Real.sqrt 2)
        ((σ^2/2).toNNReal*T) ((σ^2/2).toNNReal*δ) x := by
  have ha : 0 < σ^2/2 := by positivity
  apply brownianGridPrice_scale hK (Real.toNNReal_pos.mpr ha)
  · rw [Real.coe_toNNReal _ ha.le]
    unfold normalizedRate
    field_simp
  · rw [Real.coe_toNNReal _ ha.le]
    unfold normalizedRate
    field_simp
  · rw [Real.coe_toNNReal _ ha.le]
    ring

end MathFinLib.BlackScholes.AmericanPut.Stopping
