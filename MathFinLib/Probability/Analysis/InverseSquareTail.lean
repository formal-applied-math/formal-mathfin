/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The inverse-square tail of a bounded function

A function `f` that is bounded above by `M` and non-negative on `(A, ∞)` has an inverse-square
tail integral `∫_{(A,∞)} f K · K⁻²`, finite because `∫_{(A,∞)} K⁻² = 1 / A`; when `f` is also
antitone on the positive reals, the tail is at most `f A / A`, since the integrand is at most
`f A · K⁻²` there. These are the two facts behind the strike-strip tails of
`Models/ModelFree/StrikeStripTail.lean`, where `f` is a call price function and `K⁻²` the weight of
the variance-swap strip.

## Main results

* `integrableOn_mul_rpow_neg_two_of_le`: a measurable `f` with `0 ≤ f ≤ M` on `(A, ∞)` has
  `f K · K ^ (-2)` integrable on `(A, ∞)`, for `A > 0`.
* `integral_Ioi_mul_rpow_neg_two_le`: for `A > 0` and `f` antitone on the positive reals with
  `f K · K ^ (-2)` integrable on `(A, ∞)`, that integral is at most `f A / A`.
* `div_sq_eq_mul_rpow_neg_two`: `f / K ^ 2 = f · K ^ (-2)` for `K ≥ 0`, the form in which the
  strip integrand is written.

## References

* [R. White, *Equity Variance Swap with Dividends*][White2012EquityVarianceSwaps], §1, eq. (15)

## Tags

improper integral, inverse-square weight, monotone function, tail bound, variance swap strip,
MSC 28A25, JEL G13
-/

@[expose] public section

open MeasureTheory Set

namespace MathFinLib

/-- For `K ≥ 0`, dividing by `K ^ 2` is multiplying by `K ^ (-2 : ℝ)`. -/
theorem div_sq_eq_mul_rpow_neg_two (a : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    a / K ^ 2 = a * K ^ (-2 : ℝ) := by
  rw [div_eq_mul_inv, Real.rpow_neg hK, Real.rpow_ofNat]

/-- **A bounded non-negative function has an integrable inverse-square tail.** For `A > 0` and a
measurable `f` with `0 ≤ f K ≤ M` on `(A, ∞)`, the function `f K · K ^ (-2)` is integrable on
`(A, ∞)`: it is dominated by `M · K ^ (-2)`, whose integral is `M / A`
(`integrableOn_Ioi_rpow_of_lt`). -/
theorem integrableOn_mul_rpow_neg_two_of_le {f : ℝ → ℝ} {A M : ℝ} (hA : 0 < A)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Ioi A)))
    (h0 : ∀ K ∈ Ioi A, 0 ≤ f K) (hM : ∀ K ∈ Ioi A, f K ≤ M) :
    IntegrableOn (fun K ↦ f K * K ^ (-2 : ℝ)) (Ioi A) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := A)
      (show (-2 : ℝ) < -1 by norm_num) hA).integrable.const_mul M)
    (hmeas.mul (ContinuousOn.aestronglyMeasurable
      (fun K hK ↦ (Real.continuousAt_rpow_const K (-2 : ℝ)
        (Or.inl (hA.trans (mem_Ioi.1 hK)).ne')).continuousWithinAt) measurableSet_Ioi)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with K hK
  have hKpos : 0 < K := hA.trans (mem_Ioi.1 hK)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 K hK) (Real.rpow_nonneg hKpos.le _))]
  exact mul_le_mul_of_nonneg_right (hM K hK) (Real.rpow_nonneg hKpos.le _)

/-- **The inverse-square tail of an antitone function**: for `A > 0` and `f` antitone on the
positive reals with `f K · K ^ (-2)` integrable on `(A, ∞)`, that integral is at most `f A / A`: the
integrand is at most `f A · K ^ (-2)` there, and the integral of `K ^ (-2)` over `(A, ∞)` is
`1 / A`. -/
theorem integral_Ioi_mul_rpow_neg_two_le {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hant : AntitoneOn f (Ioi 0))
    (hint : IntegrableOn (fun K ↦ f K * K ^ (-2 : ℝ)) (Ioi A)) :
    ∫ K in Ioi A, f K * K ^ (-2 : ℝ) ≤ f A / A := by
  calc ∫ K in Ioi A, f K * K ^ (-2 : ℝ)
      ≤ ∫ K in Ioi A, f A * K ^ (-2 : ℝ) :=
        setIntegral_mono_on hint
          ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := A)
            (show (-2 : ℝ) < -1 by norm_num) hA).integrable.const_mul (f A))
          measurableSet_Ioi fun K hK ↦ mul_le_mul_of_nonneg_right
            (hant (mem_Ioi.2 hA) (mem_Ioi.2 (hA.trans (mem_Ioi.1 hK))) (mem_Ioi.1 hK).le)
            (Real.rpow_nonneg (hA.trans (mem_Ioi.1 hK)).le _)
    _ = f A / A := by
        have hA0 : A ≠ 0 := hA.ne'
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hA]
        norm_num
        rw [Real.rpow_neg_one]
        field_simp

end MathFinLib
