/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailData
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.Kernel

/-!
# A primitive for the late-maturity chord bound

A cap on the secant intercept controls the two endpoints of the primitive.
Its derivative changes sign at the expiry wall.

## Main definitions

* `capPrimitive`: the primitive of the discounted source at a given comparison intercept.

## Main results

* `capPrimitive_nonneg`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailPrimitive.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Hyper Set Stopping

noncomputable section

/-- The primitive based at `z = 0` of the discounted source at comparison intercept `d`. -/
def capPrimitive (k h d z : ℝ) : ℝ :=
  perpetualExponent k h - (1 + perpetualExponent k h) * Real.exp d +
    Real.exp (-(negativeRootMagnitude k h) * z) *
      ((1 + perpetualExponent k h) * Real.exp (d + z) - perpetualExponent k h)

theorem capPrimitive_zero (k h d : ℝ) : capPrimitive k h d 0 = 0 := by
  simp only [capPrimitive, mul_zero, Real.exp_zero, one_mul, add_zero]
  ring

theorem capPrimitive_deriv {k : ℝ} (hk : 0 < k) (h d z : ℝ) :
    HasDerivAt (capPrimitive k h d)
      (Real.exp (-(negativeRootMagnitude k h)*z) * (k-h*Real.exp (d+z))) z := by
  have hg := balance_beta_gamma hk h
  have he : h = (negativeRootMagnitude k h - 1) * (1 + perpetualExponent k h) := by
    have hs : perpetualExponent k h - negativeRootMagnitude k h = k - h - 1 := by
      rw [perpetualExponent_eq_speed_add, negativeRootMagnitude_eq_speed_sub]
      ring
    linarith
  have ha := ((hasDerivAt_id' z).const_mul (-(negativeRootMagnitude k h))).exp
  have hb := (((hasDerivAt_id' z).const_add d).exp.const_mul (1 + perpetualExponent k h)).sub_const
    (perpetualExponent k h)
  convert! (ha.mul hb).const_add (perpetualExponent k h - (1 + perpetualExponent k h) * Real.exp d)
    using 1
  linear_combination -Real.exp (-(negativeRootMagnitude k h)*z) * hg -
    Real.exp (-(negativeRootMagnitude k h)*z) * Real.exp (d+z) * he

theorem floor_lt_cap {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    Real.log (floorBoundary k h) < chordCap k h := by
  have hb := perpetualExponent_pos (h := h) hk
  have hf := floor_pos hk h
  have hh := hk.trans hkh
  apply lt_min
  · apply Real.log_lt_log hf
    rw [floorBoundary, div_lt_div_iff₀ (by positivity) hh]
    nlinarith [perpetualExponent_quadratic (h := h) hk.le]
  · apply Real.log_lt_log hf
    exact lt_add_of_pos_right _ (by positivity)

private theorem capPrimitive_endpoint {k h d : ℝ} (hk : 0 < k) (hd : d ≤ chordCap k h) :
    0 ≤ capPrimitive k h d (-d) := by
  have hb := perpetualExponent_pos (h := h) hk
  have hf := floor_pos hk h
  have hg : 0 < negativeRootMagnitude k h := pos_of_mul_pos_right
    ((balance_beta_gamma hk h).symm ▸ hk) hb.le
  have hbound : Real.exp d ≤
      floorBoundary k h +
        Real.exp (negativeRootMagnitude k h * d) / (1 + perpetualExponent k h) := by
    rcases le_total d (Real.log (floorBoundary k h)) with hle | hle
    · have hd' := Real.exp_le_exp.mpr hle
      rw [Real.exp_log hf] at hd'
      exact hd'.trans (le_add_of_nonneg_right (by positivity))
    · have hd' := Real.exp_le_exp.mpr (hd.trans (min_le_right _ _))
      rw [Real.exp_log (by positivity)] at hd'
      exact hd'.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hg.le)) (by positivity)))
  rw [floorBoundary, ← add_div, le_div_iff₀ (by positivity)] at hbound
  rw [capPrimitive, add_neg_cancel, Real.exp_zero, neg_mul_neg]
  linarith

/-- The derivative changes sign at most once, from positive to negative.
Both endpoint values are nonnegative under the chord cap. -/
theorem capPrimitive_nonneg {k h d z : ℝ} (hk : 0 < k) (hkh : k < h)
    (hd : d ≤ chordCap k h) (hz : 0 ≤ z) (hx : d + z ≤ 0) :
    0 ≤ capPrimitive k h d z := by
  have hh := hk.trans hkh
  have hdv := capPrimitive_deriv hk h d
  rcases le_total (d+z) (expiryWall k h) with hleft | hright
  · have hmono : MonotoneOn (capPrimitive k h d) (Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ ↦ (hdv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hdv x).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro x hx'
      rw [(hdv x).deriv]
      have he := Real.exp_le_exp.mpr (show d+x ≤ expiryWall k h by linarith [hx'.2])
      rw [wall_exp hk hkh, le_div_iff₀ hh] at he
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by rwa [mul_comm]))
    rw [← capPrimitive_zero k h d]
    exact hmono (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  · have hanti : AntitoneOn (capPrimitive k h d) (Icc z (-d)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ ↦ (hdv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hdv x).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro x hx'
      rw [(hdv x).deriv]
      have he := Real.exp_le_exp.mpr (show expiryWall k h ≤ d+x by linarith [hx'.1])
      rw [wall_exp hk hkh, div_le_iff₀ hh] at he
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (by rwa [mul_comm]))
    have hzd : z ≤ -d := by linarith
    exact (capPrimitive_endpoint hk hd).trans
      (hanti (left_mem_Icc.mpr hzd) (right_mem_Icc.mpr hzd) hzd)

end

end MathFinLib.BlackScholes.AmericanPut.Geometry
