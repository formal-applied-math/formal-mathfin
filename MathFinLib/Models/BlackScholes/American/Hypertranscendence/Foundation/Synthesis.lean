/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.TraceLaw

/-! # The first continuation sheet of the master identity

This module defines the first sheet, a germ in the square-root coordinate `w` built from an
entire `source` and the degree-one remainder transform, shows it is analytic at `w = 0`, and
shows that under a `MasterIdentity` it equals the rate transform of the log gap on `re z < 0`.

## Main definitions

* `firstSheet k h source w`: `source (w - v) / (v ^ 2 - w ^ 2)` minus the degree-one remainder
  transform, with `v = speed k h`.

## Main results

* `firstSheet_analytic`: for entire `source`, the first sheet is analytic at `0`.
* `master_firstSheet`: under `MasterIdentity k h source`, the rate transform of the log gap at
  `z` with `re z < 0` equals the first sheet at `principalRate k h z + speed k h`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, analytic continuation, branch point, MSC 35R35, MSC 44A10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
variable {k h : ℝ}

/-- The first sheet: the case `n = 1` in the square-root coordinate `w`, before any contour
inversion. It is `source (w - v) / (v ^ 2 - w ^ 2)` minus the degree-one remainder transform,
with `v = speed k h`. -/
noncomputable def firstSheet (k h : ℝ) (source : ℂ → ℂ) (w : ℂ) : ℂ :=
  source (w - speed k h) / ((speed k h : ℂ)^2 - w^2) -
    remainderTransform k h (negativeRootMagnitude k h) 1 (w - speed k h) ((speed k h : ℂ)^2 - w^2)

theorem firstSheet_analytic (hk : 0 < k) (hh : 0 ≤ h) {source : ℂ → ℂ}
    (he : AnalyticOnNhd ℂ source Set.univ) : AnalyticAt ℂ (firstSheet k h source) 0 := by
  have hv := Complex.ofReal_ne_zero.mpr (speed_pos hk h).ne'
  have hs : AnalyticAt ℂ (fun w => source (w - speed k h)) 0 :=
    (he _ (Set.mem_univ _)).comp (analyticAt_id.sub analyticAt_const)
  apply (hs.div (analyticAt_const.sub (analyticAt_id.pow 2)) _).sub
    (logGapRemainder_at_firstThreshold hk hh (negativeRootMagnitude k h) le_rfl)
  simpa using pow_ne_zero 2 hv

theorem master_firstSheet (hk : 0 < k) (hh : 0 ≤ h) {source : ℂ → ℂ}
    (hm : MasterIdentity k h source) {z : ℂ} (hz : z.re < 0) :
    rateTransform 0 (logGap k h) z =
      firstSheet k h source (principalRate k h z + speed k h) := by
  have he := qKernel_rate_split hk hh (hz.trans (pow_pos (speed_pos hk h) 2))
    (negativeRootMagnitude k h) (principalRate k h z) (n := 1) le_rfl
  rw [hm.identity z hz, Finset.Icc_eq_empty_of_lt (by decide : 1 < (2:ℕ)),
    Finset.sum_empty,add_zero] at he
  have hs : (principalRate k h z + speed k h)^2 = (speed k h : ℂ)^2 - z := by
    simp only [principalRate,neg_add_cancel_comm,Complex.sqrt,Complex.cpow_ofNat_inv_pow]
  rw [firstSheet,add_sub_cancel_right,hs,sub_sub_cancel]
  exact eq_sub_of_add_eq he.symm

end MathFinLib.BlackScholes.AmericanPut.Hyper
