/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Probability.Brownian.Ito.IntegralBase
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The perpetual stream that pays a power of a geometric Brownian motion

The stream pays `X_t ^ p` per unit of time for ever, where
`X_t = x exp((m - σ²/2) t + σ B_t)` is a geometric Brownian motion, and is discounted at the rate
`δ`. The mean of `X_t ^ p` is `x ^ p exp(κ t)` with `κ = p m + p (p - 1) σ² / 2`
(`integral_rpow_gbmValue`), so for `δ > κ` the expected discounted value of the stream is
`x ^ p / (δ - κ)`. The exponent `p` and the rate `δ` may have any sign.

At `p = 1` this is the continuous-time form of the Gordon growth formula. In
`Pricing/DCF/GordonGrowth.lean` a stream that grows at the rate `g` per period, discounted at `k`,
with its first payment one period ahead, is worth `(1 + g) / (k - g)` times the current payment.
Here the stream is paid continuously from now on and is worth `1 / (δ - m)` times the current
payment. No limit of the discrete formula is proved.

## Main results

* `integral_discounted_rpow_geometricBrownian`: the value of the stream.

## References

* [M. J. Gordon and E. Shapiro, *Capital Equipment Analysis: The Required Rate of
  Profit*][GordonShapiro1956]

## Tags

perpetuity, Gordon growth model, geometric Brownian motion, lognormal moments, MSC 91G30, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open MathFinLib.Contracts.BlackScholes
open MathFinLib.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The perpetual stream of a power of a geometric Brownian motion.** Let
`X_t = x exp((m - σ²/2) t + σ B_t)` with `x > 0`, and let the discount rate `δ` exceed
`κ = p m + p (p - 1) σ² / 2`, the growth rate of `E[X_t ^ p]`. Then `e^{-δt} X_t ^ p` is integrable
in time and outcome, and its expected integral over all times is `x ^ p / (δ - κ)`. The continuity
of the paths is what makes `(t, ω) ↦ B t ω` jointly measurable: the laws of `B` do not. -/
theorem integral_discounted_rpow_geometricBrownian (hB : IsPreBrownianReal B μ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {x m σ p δ : ℝ}
    (hx : 0 < x) (hκ : p * m + p * (p - 1) * σ ^ 2 / 2 < δ) :
    Integrable (fun q : ℝ≥0 × Ω ↦ Real.exp (-(δ * q.1)) * gbmValue x m σ q.1 (B q.1 q.2) ^ p)
        ((timeMeasure.restrict (Ioi 0)).prod μ) ∧
      ∫ ω, (∫ t in Ioi 0, Real.exp (-(δ * t)) * gbmValue x m σ t (B t ω) ^ p ∂timeMeasure) ∂μ
        = x ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2)) := by
  set c : ℝ := δ - (p * m + p * (p - 1) * σ ^ 2 / 2) with hc
  have hc0 : -c < 0 := neg_lt_zero.2 (sub_pos.2 hκ)
  set F : ℝ≥0 × Ω → ℝ := fun q ↦
    Real.exp (-(δ * q.1)) * gbmValue x m σ q.1 (B q.1 q.2) ^ p with hF
  -- the mean at each date
  have hE (t : ℝ≥0) : ∫ ω, F (t, ω) ∂μ = x ^ p * Real.exp (-c * t) := by
    simp only [hF]
    rw [integral_const_mul, integral_rpow_gbmValue hB hx, mul_left_comm, ← Real.exp_add, hc]
    congr 2
    ring
  -- the integrals of the exponential over all times
  have he := measurableEmbedding_nnrealCoe
  have hmap : (timeMeasure.restrict (Ioi 0)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioi 0) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioi 0 = Ioi 0 := by
      ext s
      simp
    have hsub : Ioi (0 : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun y hy ↦ ⟨⟨y, le_of_lt hy⟩, rfl⟩
    rw [← hpre, ← he.restrict_map, timeMeasure, he.map_comap,
      Measure.restrict_restrict_of_subset hsub]
  have hexp : Integrable (fun t : ℝ≥0 ↦ Real.exp (-c * t)) (timeMeasure.restrict (Ioi 0)) :=
    (he.integrable_map_iff (g := fun y ↦ Real.exp (-c * y))).1
      (by rw [hmap]; exact integrableOn_exp_mul_Ioi hc0 0)
  have hint : ∫ t : ℝ≥0, Real.exp (-c * t) ∂(timeMeasure.restrict (Ioi 0)) = 1 / c := by
    rw [← he.integral_map (g := fun y ↦ Real.exp (-c * y)), hmap, integral_exp_mul_Ioi hc0,
      mul_zero, Real.exp_zero, neg_div_neg_eq]
  -- Tonelli for integrability, Fubini for the value
  have hBj : Measurable fun q : ℝ≥0 × Ω ↦ B q.1 q.2 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hBc
      fun t ↦ (hBm t).stronglyMeasurable).measurable
  have hFm : Measurable F := by
    simp only [hF, gbmValue]
    fun_prop
  have hF0 (q : ℝ≥0 × Ω) : 0 ≤ F q :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg hx.le (Real.exp_pos _).le) _)
  have hFi : Integrable F ((timeMeasure.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · simp only [hF]
      exact (integrable_rpow_gbmValue hB hx m σ p t).const_mul _
    · simp only [Real.norm_of_nonneg (hF0 _), hE]
      exact hexp.const_mul _
  refine ⟨hFi, (integral_prod_symm F hFi).symm.trans ((integral_prod F hFi).trans ?_)⟩
  simp only [hE]
  rw [integral_const_mul, hint, mul_one_div]

end MathFinLib
