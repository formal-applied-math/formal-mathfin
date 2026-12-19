/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailRecovery

/-!
# An explicit convexity deadline for the put exercise boundary

The perpetual gap decays exponentially toward the floor. The chord cap and decay
bound give a sufficient deadline when the dividend yield exceeds the rate.

## Main definitions

* `gapFactor`, `capWidth`: the multiplier in the gap bound and the distance to the cap.
* `clockStart`, `recoveryClock`, `recoveryDeadline`: sufficient times derived from the gap bound.

## Main results

* `canonicalLogBoundary_convexOn_after_recoveryDeadline`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailClock.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open Hyper
variable {k h m : ℝ}

/-- Coefficient in the exponential comparison with the perpetual put. -/
def gapFactor (k h : ℝ) : ℝ :=
  let a := (k-h-1)/2
  let s := floorBoundary k h
  4 * (Real.exp |a| * Real.exp (|a| * (-Real.log s))) / s

/-- The distance from the perpetual log boundary to the cap on the secant intercept. -/
def capWidth (k h : ℝ) := chordCap k h - Real.log (floorBoundary k h)

/-- For `0 < k < h` and `1 < m`, the exponential gap estimate places the log boundary within
`capWidth k h / m` of its perpetual level at this time. -/
def clockStart (k h m : ℝ) :=
  Real.log (1 + m * gapFactor k h / capWidth k h) / speed k h ^ 2

/-- Every choice of m > 1 works. -/
def recoveryClock (k h m : ℝ) :=
  clockStart k h m * m / (m-1)

/-- Zero for yields no greater than the interest rate. -/
def recoveryDeadline (k h : ℝ) := if h ≤ k then 0 else recoveryClock k h 2

theorem gapFactor_pos (hk : 0 < k) (h : ℝ) : 0 < gapFactor k h :=
  div_pos (by positivity) (floor_pos hk h)

theorem capWidth_pos (hk : 0 < k) (hkh : k < h) : 0 < capWidth k h :=
  sub_pos.mpr (floor_lt_cap hk hkh)

theorem gapFactor_bound (hk : 0 < k) (hh : 0 ≤ h) {t : ℝ} (ht : 0 < t) :
    canonicalLogBoundary k h t - Real.log (floorBoundary k h) ≤
      gapFactor k h * Real.exp (-(speed k h ^ 2)*t) := by
  have hv := log_gap_bound hk hh ht
  simp only [logGap, maturityLogBoundary, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (log_floor_strict hk hh ht).le)] at hv
  exact hv

theorem clockStart_pos (hk : 0 < k) (hkh : k < h) (hm : 1 < m) :
    0 < clockStart k h m :=
  div_pos (Real.log_pos (lt_add_of_pos_right _
    (div_pos (mul_pos (zero_lt_one.trans hm) (gapFactor_pos hk h)) (capWidth_pos hk hkh))))
    (pow_pos (speed_pos hk h) _)

theorem clockStart_below (hk : 0 < k) (hkh : k < h) (hm : 1 < m) :
    m * (canonicalLogBoundary k h (clockStart k h m) - Real.log (floorBoundary k h)) <
      capWidth k h := by
  have hm' : 0 < m := zero_lt_one.trans hm
  have hW := capWidth_pos hk hkh
  have hC := gapFactor_pos hk h
  have hX : 0 < 1 + m * gapFactor k h / capWidth k h := by positivity
  apply lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (gapFactor_bound hk (hk.trans hkh).le
      (clockStart_pos hk hkh hm)) hm'.le)
  rw [clockStart, neg_mul, mul_div_cancel₀ _ (pow_pos (speed_pos hk h) 2).ne',
    Real.exp_neg, Real.exp_log hX, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ hX, mul_add,
    mul_one, mul_div_cancel₀ _ hW.ne']
  linarith

theorem clockStart_lt_cap (hk : 0 < k) (hkh : k < h) (hm : 1 < m) :
    canonicalLogBoundary k h (clockStart k h m) < chordCap k h := by
  have hlt := clockStart_below hk hkh hm
  unfold capWidth at hlt
  have hpos := log_floor_strict hk (hk.trans hkh).le (clockStart_pos hk hkh hm)
  nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hpos)]

theorem recoveryClock_pos (hk : 0 < k) (hkh : k < h) (hm : 1 < m) :
    0 < recoveryClock k h m :=
  div_pos (mul_pos (clockStart_pos hk hkh hm) (zero_lt_one.trans hm)) (sub_pos.mpr hm)

theorem chordDeadline_lt_clock (hk : 0 < k) (hkh : k < h) (hm : 1 < m) :
    chordDeadline k h (clockStart k h m) < recoveryClock k h m := by
  rw [chordDeadline,recoveryClock,div_lt_div_iff₀
    (sub_pos.mpr (clockStart_lt_cap hk hkh hm)) (sub_pos.mpr hm),mul_assoc,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (clockStart_pos hk hkh hm)
  have hlt := clockStart_below hk hkh hm
  unfold capWidth at hlt
  linarith

theorem canonicalLogBoundary_convexOn_after_recoveryClock (hk : 0 < k) (hkh : k < h) (hm : 1 < m) :
    ConvexOn ℝ (Ioi (recoveryClock k h m)) (canonicalLogBoundary k h) :=
  (canonicalLogBoundary_convexOn_after_chordDeadline hk hkh (clockStart_pos hk hkh hm)
    (clockStart_lt_cap hk hkh hm)).subset
    (Ioi_subset_Ioi (chordDeadline_lt_clock hk hkh hm).le) (convex_Ioi _)

theorem recoveryDeadline_nonneg (hk : 0 < k) (h : ℝ) : 0 ≤ recoveryDeadline k h := by
  unfold recoveryDeadline
  split
  · exact le_rfl
  · next hkh => exact (recoveryClock_pos hk (not_le.mp hkh) (by norm_num : (1 : ℝ) < 2)).le

theorem canonicalLogBoundary_convexOn_after_recoveryDeadline (hk : 0 < k) (hh : 0 ≤ h) :
    ConvexOn ℝ (Ioi (recoveryDeadline k h)) (canonicalLogBoundary k h) := by
  rw [recoveryDeadline]
  split
  · next hhk => exact canonicalLogBoundary_convexOn hk hh hhk
  · next hkh =>
    exact canonicalLogBoundary_convexOn_after_recoveryClock hk (not_le.mp hkh) (by norm_num)

end

end MathFinLib.BlackScholes.AmericanPut.Geometry
