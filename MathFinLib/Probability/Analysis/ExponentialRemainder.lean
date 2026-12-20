/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-!
# A global quadratic exponential remainder bound

The tangent inequality for the exponential gives a remainder bound on the entire
nonnegative half-line. Both the boundary gap and its stock transform use this bound.

## Main results

* `Real.exp_sub_one_sub_le_sq_mul_exp`: the quadratic bound with exponential weight.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickStock.lean`.

## Tags

exponential, Taylor remainder, inequality, MSC 26D07
-/

@[expose] public section

/-- For nonnegative `x`, the exponential's remainder after its linear term
is bounded by `x² exp x`. -/
theorem Real.exp_sub_one_sub_le_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left h hx]
