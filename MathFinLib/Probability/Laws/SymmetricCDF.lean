/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.CDF

/-!
# The distribution function of a symmetric law

A law on `ℝ` without atoms that is invariant under negation has a distribution function with
`F(−x) = 1 − F(x)`. The standard normal law (`Phi_neg`) and the Student-t law
(`cdf_studentT_neg`) are instances.

## Main results

* `cdf_neg_of_map_neg_eq_self`: `F(−x) = 1 − F(x)` for an atomless law invariant under negation.

## References

* [W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II][Feller1971]

## Tags

symmetric distribution, distribution function, reflection, MSC 60E05
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set

/-- **Reflection of the distribution function**: for a probability law on `ℝ` without atoms that is
invariant under negation, `F(−x) = 1 − F(x)`. -/
theorem cdf_neg_of_map_neg_eq_self {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ.map Neg.neg = μ) (x : ℝ) : cdf μ (-x) = 1 - cdf μ x := by
  have h : μ.real (Iic (-x)) = μ.real (Ici x) := by
    conv_lhs => rw [← hμ]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Iic (-x) = Ici x by ext y; simp]
  rw [cdf_eq_real, cdf_eq_real, h, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
    measureReal_congr Ioi_ae_eq_Ici]

end ProbabilityTheory
