/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.QKernel
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential kernel at unit negative-root magnitude

At `γ = 1` the factorial series of `qKernel 1 (z - 1) f` sums to the exponential quotient
`(1 - Complex.exp (-z * f)) / z` for `z ≠ 0`.

## Main results

* `yan_kernel_mul`: `qKernel 1 (z - 1) f * z = 1 - Complex.exp (-z * f)`.
* `yan_kernel`: for `z ≠ 0`, `qKernel 1 (z - 1) f = (1 - Complex.exp (-z * f)) / z`.

## References

* [C. Yan, *The American Put Boundary as a Fixed Point of Inverse First
  Passage*][YanInverseFirstPassage]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, exponential kernel, removable singularity, entire function,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
noncomputable section

/-- `qKernel 1 (z - 1) f * z = 1 - Complex.exp (-z * f)` for all `z`, `f`. -/
theorem yan_kernel_mul (z f : ℂ) :
    qKernel 1 (z-1) f * z = 1 - Complex.exp (-z*f) := by
  have hs := ((hasSum_nat_add_iff' 1).mpr
    (NormedSpace.expSeries_div_hasSum_exp (-z*f))).neg
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    neg_sub, ← Complex.exp_eq_exp_ℂ] at hs
  rw [qKernel, ← tsum_mul_right, ← hs.tsum_eq]
  apply tsum_congr
  intro n
  simp only [recurrenceCoeff, weight, Nat.add_sub_cancel, sub_add_cancel, sub_self, zero_mul,
    sub_zero, one_mul, mul_pow, pow_succ]
  rw [← mul_pow (-1 : ℂ) z n, neg_one_mul]
  ring

/-- For `z ≠ 0`, `qKernel 1 (z - 1) f = (1 - Complex.exp (-z * f)) / z`. -/
theorem yan_kernel (z f : ℂ) (hz : z ≠ 0) :
    qKernel 1 (z-1) f = (1 - Complex.exp (-z*f))/z :=
  (eq_div_iff hz).mpr (yan_kernel_mul z f)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
