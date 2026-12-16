/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.CanonicalMaster
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A rational low-rate bound for the phase

The normalized perpetual level and the wave speed give a sufficient low-rate condition
for the first-sheet sign.

## Main results

* `pick_low_rate_uniform`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickRange.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Stopping

variable {k h a : ℝ}

/-- The dividend-free product decreases with the rate. The log tangent
inequality applied to the ratio of the two arguments avoids differentiation. -/
private theorem pick_log_decreasing (hk : 0 < k) (hka : k ≤ a) :
    (1 + a) * Real.log (1 + 1/a) ≤ (1 + k) * Real.log (1 + 1/k) := by
  have ha := hk.trans_le hka
  have hp : 0 < 1 + 1/k := by positivity
  have hq : 0 < 1 + 1/a := by positivity
  have ht := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne', inv_div] at ht
  have hb := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+k by positivity)
  rw [show (1+k) * (1-(1+1/a)/(1+1/k)) = (a-k) * (1/a) by field_simp; ring] at hb
  have hc : Real.log (1 + 1/a) ≤ 1/a := by
    linarith [Real.log_le_sub_one_of_pos hq]
  linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hka)]

/-- The lower bound is sharp when `h = 0` and `k = a`. -/
theorem pick_range_bound (hk : 0 < k) (hh : 0 ≤ h) (hka : k ≤ a) (ha : a ≤ 1) :
    (1 + a) / 2 * Real.log (1 + 1/a) ≤ speed k h * (-Real.log (floorBoundary k h)) := by
  have hb := perpetualExponent_pos (h := h) hk
  have hbg : perpetualExponent k h * (negativeRootMagnitude k h - 1) ≥ 0 := by
    rw [← balance_floor_gamma hk h]
    exact mul_nonneg hh (floor_pos hk h).le
  have hg : 0 ≤ negativeRootMagnitude k h - 1 := nonneg_of_mul_nonneg_right hbg hb
  have hbk : perpetualExponent k h ≤ k := by linarith [balance_beta_gamma hk h]
  have hv : (1+k)/2 ≤ speed k h := by
    have he : perpetualExponent k h + negativeRootMagnitude k h = 2 * speed k h := by
      rw [perpetualExponent_eq_speed_add, negativeRootMagnitude_eq_speed_sub]
      ring
    have hp := mul_nonneg (sub_nonneg.mpr (hbk.trans (hka.trans ha))) hg
    linarith [balance_beta_gamma hk h]
  have he : (floorBoundary k h)⁻¹ = 1 + 1 / perpetualExponent k h := by
    rw [floorBoundary, inv_div]
    field_simp
    ring
  have hl : Real.log (1+1/k) ≤ -Real.log (floorBoundary k h) := by
    rw [← Real.log_inv, he]
    exact Real.log_le_log (by positivity)
      (add_le_add_right (one_div_le_one_div_of_le hb hbk) _)
  have hu : 0 ≤ Real.log (1+1/k) := Real.log_nonneg (by simp [hk.le])
  calc
    _ ≤ (1+k)/2 * Real.log (1+1/k) := by linarith [pick_log_decreasing hk hka]
    _ ≤ _ := mul_le_mul hv hl hu (speed_pos hk h).le

theorem pick_range_zero_dividend (hk : 0 < k) :
    speed k 0 * (-Real.log (floorBoundary k 0)) = (1+k)/2 * Real.log (1+1/k) := by
  have hg : negativeRootMagnitude k 0 = 1 := by
    have hbg := balance_floor_gamma hk 0
    rw [zero_mul, eq_comm, mul_eq_zero] at hbg
    exact sub_eq_zero.mp (hbg.resolve_left (perpetualExponent_pos (h := 0) hk).ne')
  have hb := balance_beta_gamma hk 0
  rw [hg, mul_one] at hb
  have hv : speed k 0 = (1+k)/2 := by
    rw [negativeRootMagnitude_eq_speed_sub] at hg
    linarith
  have he : (floorBoundary k 0)⁻¹ = 1+1/k := by
    rw [floorBoundary, hb, inv_div]
    field_simp
    ring
  rw [hv, ← Real.log_inv, he]

/-- A rational certificate at the endpoint, using `530 = 2^9 * (530/512)`. -/
private theorem pick_numeric :
    Real.pi < (1 + 1/529)/2 * Real.log (1 + 1/(1/529)) := by
  have he := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 530/512 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (512 : ℝ) = 2^9 by norm_num,
    Real.log_pow] at he
  rw [show (1:ℝ) + 1/(1/529) = 530 by norm_num]
  norm_num at he
  linarith [Real.pi_lt_d4, Real.log_two_gt_d9]

theorem pick_low_rate_uniform (hk : 0 < k) (hh : 0 ≤ h) (hsmall : k ≤ 1 / 529) :
    Real.pi < speed k h * (-Real.log (floorBoundary k h)) :=
  pick_numeric.trans_le (pick_range_bound hk hh hsmall (by norm_num))

end MathFin.BlackScholes.AmericanPut.Hyper
