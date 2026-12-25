/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Using the library: how often does a square-root price hit zero?

A share price follows `dS = r S dt + σ √S dW` and stays at zero once it gets there: the CEV model
with `β = 1/2`. What is the probability that the share is worthless at the date `T`?

It is `exp(−2 s₀ e^{rT} / (σ² ∫₀ᵀ e^{rs} ds))` (`measureReal_eq_zero`), and `exp(−2 s₀ / (σ² T))` at
the rate zero (`measureReal_eq_zero_of_rate_zero`). The probability is positive, and still the mean
of the price is the forward `s₀ e^{rT}` (`integral_eq_forward`): the surviving paths make up for the
lost ones.

## What the library supplies

* `MathFinLib.CEV.IsAbsorbedCEV.measure_gt`: the transition law. At the strike `0` it is the
  probability of survival.
* `MathFinLib.noncentralChiSquaredMeasure_zero`: at noncentrality zero the law is a gamma law. For
  `β = 1/2` it has two degrees of freedom and is exponential.

## Limits

The probability is at a fixed date and under the pricing measure. That the price stays at zero is
part of the model.

## Main results

* `MathFinLib.Examples.SquareRootAbsorption.measureReal_eq_zero`,
  `MathFinLib.Examples.SquareRootAbsorption.measureReal_eq_zero_of_rate_zero`,
  `MathFinLib.Examples.SquareRootAbsorption.integral_eq_forward`.

## References

* [A. E. Lindsay and D. R. Brecher, *Simulation of the CEV process and the local martingale
  property*][LindsayBrecher2012]

## Tags

constant elasticity of variance, square-root diffusion, absorption, default probability,
MSC 60J60, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.CEV MathFinLib.FilteredIto
open scoped NNReal

namespace MathFinLib.Examples.SquareRootAbsorption

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {r σ s₀ : ℝ}
  {hW : IsFilteredPreBrownian W ℱ μ} {hβ : (0 : ℝ) ≤ 1 / 2}

/-- **The probability that a square-root price is zero at `T`.** -/
theorem measureReal_eq_zero (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T) :
    μ.real {ω | S T ω = 0}
      = Real.exp (-(2 * (s₀ * Real.exp (r * T))
          / (σ ^ 2 * ∫ s in (0 : ℝ)..T, Real.exp (r * s)))) := by
  have hm := ((h.adapted T).mono (ℱ.le T)).measurable
  have hset : {ω | S T ω = 0} = {ω | 0 < S T ω}ᶜ :=
    Set.ext fun ω ↦ ⟨fun h0 h1 ↦ h1.ne' h0, fun h0 ↦ le_antisymm (not_lt.1 h0) (h.nonneg T ω)⟩
  have h0 : besselCoord (1 / 2) r σ T 0 = 0 := by norm_num [besselCoord]
  have hx : (besselCoord (1 / 2) r σ T (s₀ * Real.exp (r * T)) : ℝ)
      = 2 * (s₀ * Real.exp (r * T)) / (σ ^ 2 * ∫ s in (0 : ℝ)..T, Real.exp (r * s)) := by
    rw [coe_besselCoord T.coe_nonneg (by positivity), clock,
      show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, Real.rpow_one]
    simp only [show 2 * r * (1 - 1 / 2) = r by ring]
    field_simp
    norm_num
  rw [hset, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm), measureReal_def,
    h.measure_gt hWc (by norm_num) hσ hs₀ hT le_rfl, h0, mul_zero, noncentralChiSquaredMeasure_zero,
    show (1 : ℝ) / (1 - 1 / 2) / 2 = 1 by norm_num, ← hx]
  have h2 := cdf_expMeasure_eq (r := 1 / 2) (by norm_num)
    (2 * (besselCoord (1 / 2) r σ T (s₀ * Real.exp (r * T)) : ℝ))
  have := isProbabilityMeasure_expMeasure (r := 1 / 2) (by norm_num)
  rw [cdf_eq_real, ite_eq_left (by positivity)] at h2
  change 1 - (expMeasure (1 / 2)).real (Set.Iic _) = _
  rw [h2]
  ring_nf

/-- At the rate zero the probability is `e^{−2 s₀ / (σ² T)}`. -/
theorem measureReal_eq_zero_of_rate_zero (h : IsAbsorbedCEV hW hβ 0 σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T) :
    μ.real {ω | S T ω = 0} = Real.exp (-(2 * s₀ / (σ ^ 2 * T))) := by
  simpa using measureReal_eq_zero h hWc hσ hs₀ hT

/-- **The mean is the forward price**, although the price can be zero at `T`. -/
theorem integral_eq_forward (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T) :
    ∫ ω, S T ω ∂μ = s₀ * Real.exp (r * T) :=
  (h.integral_eq hWc (by norm_num) hσ hs₀ hT).2

end MathFinLib.Examples.SquareRootAbsorption
