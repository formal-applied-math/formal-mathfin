/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise

/-!
# The covariation of two correlated Brownian motions

For independent Brownian motions `B`, `Z` on one filtration and `W = ρ B + √(1 - ρ²) Z`, the
process `B_t W_t - ρ t` is a martingale: `ρ t` is what the product of the two correlated
motions gains on average. It follows from the martingale `X_t² - t` of a single Brownian
motion, applied to `B`, `Z` and `(B + Z) / √2`.

## Main results

* `IsBrownianFamily.martingale_mul_correlatedNoise`
* `IsBrownianFamily.martingale_mul`: the case `ρ = 0`, for two members of any Brownian family.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

correlated Brownian motions, covariation, martingale, MSC 60J65, MSC 60G44
-/

@[expose] public section

namespace MathFinLib.FilteredIto.CommonNoise

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B Z : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- **The product of two correlated Brownian motions compensated by `ρ t`** is a martingale.
The identity holds for every `ρ`; `correlatedNoise ρ B Z` is a Brownian motion when
`|ρ| ≤ 1`. -/
theorem IsBrownianFamily.martingale_mul_correlatedNoise (h : IsBrownianFamily ![B, Z] ℱ μ)
    (ρ : ℝ) :
    Martingale (fun t ω ↦ B t ω * correlatedNoise ρ B Z t ω - ρ * t) ℱ μ := by
  have hc : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]
  have hS := h.linear_brownian (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (by rw [hc]; norm_num)
  have := h.left
  have := h.right
  have hB := IsFilteredPreBrownian.squareSubTime_isMartingale (X := B) (𝓕 := ℱ) (P := μ)
  have hZ := IsFilteredPreBrownian.squareSubTime_isMartingale (X := Z) (𝓕 := ℱ) (P := μ)
  have hsum := IsFilteredPreBrownian.squareSubTime_isMartingale
    (X := linearNoise (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ B Z) (𝓕 := ℱ) (P := μ)
  have heq : (fun (t : ℝ≥0) ω ↦ B t ω * correlatedNoise ρ B Z t ω - ρ * t) =
      ρ • (fun (t : ℝ≥0) ω ↦ B t ω ^ 2 - (t : ℝ))
        + orthogonalWeight ρ •
          ((fun (t : ℝ≥0) ω ↦
              linearNoise (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ B Z t ω ^ 2 - (t : ℝ))
            - (2 : ℝ)⁻¹ • (fun (t : ℝ≥0) ω ↦ B t ω ^ 2 - (t : ℝ))
            - (2 : ℝ)⁻¹ • fun (t : ℝ≥0) ω ↦ Z t ω ^ 2 - (t : ℝ)) := by
    funext t ω
    simp only [correlatedNoise, linearNoise, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ← mul_add, mul_pow, hc]
    ring
  rw [heq]
  exact (hB.smul ρ).add (((hsum.sub (hB.smul (2 : ℝ)⁻¹)).sub (hZ.smul (2 : ℝ)⁻¹)).smul
    (orthogonalWeight ρ))

/-- **The product of two different members of a Brownian family is a martingale**: their
covariation is zero. -/
theorem IsBrownianFamily.martingale_mul {J : Type*} {W : J → ℝ≥0 → Ω → ℝ}
    (h : IsBrownianFamily W ℱ μ) {j k : J} (hjk : j ≠ k) :
    Martingale (fun t ω ↦ W j t ω * W k t ω) ℱ μ := by
  simpa [correlatedNoise, linearNoise, orthogonalWeight] using
    (h.pair hjk).martingale_mul_correlatedNoise 0

end MathFinLib.FilteredIto.CommonNoise
