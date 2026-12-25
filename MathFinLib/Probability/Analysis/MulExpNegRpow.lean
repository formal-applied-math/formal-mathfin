/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The bound of `x e^{−b x^p}`

For `b, p > 0` the function `x e^{−b x^p}` is bounded on `x ≥ 0`, by `(b p)^{−1/p}`. The bound is
not the maximum, which is `(e b p)^{−1/p}`; it follows from `1 + z ≤ e^z` alone.

## Main results

* `mul_exp_neg_rpow_le`: the bound.

## Tags

exponential, power, inequality, MSC 26D07
-/

@[expose] public section

namespace MathFinLib

/-- `x e^{−b x^p}` is bounded in `x ≥ 0`. -/
theorem mul_exp_neg_rpow_le {b p x : ℝ} (hb : 0 < b) (hp : 0 < p) (hx : 0 ≤ x) :
    x * Real.exp (-(b * x ^ p)) ≤ ((b * p) ^ (1 / p))⁻¹ := by
  have h1 : (b * p * x ^ p) ^ (1 / p) ≤ Real.exp (b * x ^ p) := by
    have h := Real.add_one_le_exp (b * p * x ^ p)
    calc (b * p * x ^ p) ^ (1 / p) ≤ Real.exp (b * p * x ^ p) ^ (1 / p) := by
          gcongr
          linarith
      _ = Real.exp (b * x ^ p) := by rw [← Real.exp_mul]; congr 1; field_simp
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx, mul_one_div_cancel hp.ne',
    Real.rpow_one] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    le_div_iff₀ (by positivity), mul_comm]
  exact h1

end MathFinLib
