/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.PremiumDilation
public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.DilationWeight

/-!
# The initial bound for the actual premium under parabolic dilation

For the normalized American put with `0 ≤ k`, `0 ≤ h` and `1 ≤ ρ ≤ 2`, the parabolic dilation
`canonicalPremiumDilation k h ρ x t` is the premium at `(ρ * x, ρ ^ 2 * t)` minus the premium at
`(x, t)`. This module defines the error coefficient `D = dilationErrorCoefficient k h ρ`, linear
in `ρ - 1`, and bounds the dilation at `t = 0` by `D * dilationWeight x`.

## Main definitions

* `dilationErrorCoefficient k h ρ`: `(2 * |k - h - 1| + 4 * h + 1) * (ρ - 1)`.

## Main results

* `dilationErrorCoefficient_nonneg`, `dilationErrorCoefficient_ge_increment`: `0 ≤ D` and
  `ρ - 1 ≤ D` for `h ≥ 0` and `ρ ≥ 1`.
* `canonicalPremiumDilation_initial_bound`: the bound at `t = 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, free boundary, parabolic dilation, maximum principle, comparison, MSC 35R35,
MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

/-- The error coefficient `(2 * |k - h - 1| + 4 * h + 1) * (ρ - 1)` of the dilation comparison,
linear in `ρ - 1`. -/
noncomputable def dilationErrorCoefficient (k h ρ : ℝ) : ℝ :=
  (2*|k-h-1|+4*h+1)*(ρ-1)

theorem dilationErrorCoefficient_nonneg {k h ρ : ℝ} (hh : 0 ≤ h) (hρ : 1 ≤ ρ) :
    0 ≤ dilationErrorCoefficient k h ρ := by
  unfold dilationErrorCoefficient
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hρ)

theorem dilationErrorCoefficient_ge_increment {k h ρ : ℝ} (hh : 0 ≤ h) (hρ : 1 ≤ ρ) :
    ρ-1 ≤ dilationErrorCoefficient k h ρ := by
  have hm := mul_nonneg (show 0 ≤ 2*|k-h-1|+4*h by positivity) (sub_nonneg.mpr hρ)
  unfold dilationErrorCoefficient
  nlinarith

theorem canonicalPremiumDilation_initial_bound {k h ρ : ℝ} (hk : 0 ≤ k)
    (hh : 0 ≤ h) (hρ : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (x : ℝ) :
    canonicalPremiumDilation k h ρ x 0 ≤
      dilationErrorCoefficient k h ρ*dilationWeight x := by
  have hD := dilationErrorCoefficient_nonneg (k := k) hh hρ
  have hinc := dilationErrorCoefficient_ge_increment (k := k) hh hρ
  have he := (dilation_exp_sub_le_weight hρ hρ2 (x := x)).trans
    (mul_le_mul_of_nonneg_right hinc (dilationWeight_pos x).le)
  unfold canonicalPremiumDilation canonicalIntrinsicPremium
  simp only [mul_zero,Real.toNNReal_zero,canonicalPrice_initial hk]
  rcases le_total x 0 with hx | hx
  · rw [putPayoff_of_nonpos hx,putPayoff_of_nonpos (show ρ*x ≤ 0 by nlinarith)]
    simpa only [sub_self] using mul_nonneg hD (dilationWeight_pos x).le
  · have hp (y : ℝ) (hy : 0 ≤ y) : putPayoff y = 0 :=
      max_eq_right (sub_nonpos.mpr (Real.one_le_exp_iff.mpr hy))
    rw [hp x hx,hp (ρ*x) (by nlinarith)]
    linarith

end MathFinLib.BlackScholes.AmericanPut.Stopping
