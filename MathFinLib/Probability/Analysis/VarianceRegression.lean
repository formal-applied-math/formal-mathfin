/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Variance of a linear regression residual

## Main results

* `variance_sub_mul`: expand the variance of `Y − h·X` as a quadratic in `h`.
* `variance_sub_mul_at_regression`: evaluate the quadratic at `Cov(Y, X) / Var(X)`.
* `variance_sub_mul_regression_le`: the regression coefficient minimizes the residual variance.

## Tags

variance, covariance, linear regression, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {Y X : Ω → ℝ}

/-- Expand the variance of `Y − h·X` for square-integrable `Y` and `X`. -/
theorem variance_sub_mul (hY : MemLp Y 2 P) (hX : MemLp X 2 P) (h : ℝ) :
    Var[fun ω ↦ Y ω - h * X ω; P]
      = Var[Y; P] - 2 * h * cov[Y, X; P] + h ^ 2 * Var[X; P] := by
  rw [variance_fun_sub hY (hX.const_mul h), covariance_const_mul_right, variance_const_mul]
  ring

/-- The variance at the regression coefficient is `Var(Y) − Cov(Y, X)² / Var(X)`. -/
theorem variance_sub_mul_at_regression (hY : MemLp Y 2 P) (hX : MemLp X 2 P)
    (hvar : Var[X; P] ≠ 0) :
    Var[fun ω ↦ Y ω - cov[Y, X; P] / Var[X; P] * X ω; P]
      = Var[Y; P] - cov[Y, X; P] ^ 2 / Var[X; P] := by
  rw [variance_sub_mul hY hX]
  field_simp [hvar]
  ring

/-- The regression coefficient minimizes the variance of `Y − h·X`. -/
theorem variance_sub_mul_regression_le (hY : MemLp Y 2 P) (hX : MemLp X 2 P)
    (hvar : Var[X; P] ≠ 0) (h : ℝ) :
    Var[fun ω ↦ Y ω - cov[Y, X; P] / Var[X; P] * X ω; P]
      ≤ Var[fun ω ↦ Y ω - h * X ω; P] := by
  have hpoly : Var[fun ω ↦ Y ω - h * X ω; P]
      = Var[fun ω ↦ Y ω - cov[Y, X; P] / Var[X; P] * X ω; P]
        + Var[X; P] * (h - cov[Y, X; P] / Var[X; P]) ^ 2 := by
    rw [variance_sub_mul_at_regression hY hX hvar, variance_sub_mul hY hX]
    field_simp [hvar]
    ring
  rw [hpoly]
  exact le_add_of_nonneg_right (mul_nonneg (variance_nonneg X P) (sq_nonneg _))

end MathFinLib
