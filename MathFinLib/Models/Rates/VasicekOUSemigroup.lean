/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.OUSemigroup
public import MathFinLib.Models.Rates.VasicekSDEGaussian

/-!
# The Vasicek short rate carries the OU semigroup

`Probability/Brownian/SDE/OUSemigroup.lean` defines the Ornstein–Uhlenbeck semigroup
`ouSemigroup f σ κ t x` as a heat-kernel integral and proves it equals `𝔼[f(X)]` for any `X`
with the OU terminal law `N(e^{-κt}·x, ouVar σ κ t)`; no process appears there, and `ouVar`
restates the variance of `Models/Rates/VasicekSDE.lean`. This file is the join in the `Models/`
layer: `ouVar` is `vasicekSDEVariance`, and the centred Vasicek short rate `r_T − θ`, started at
`r₀ − θ`, has expectation `∫ f(r_T − θ) = ouSemigroup f σ κ T (r₀ − θ)`, by the Gaussian law of
`vasicekShortRate_hasLaw_gaussian`.

## Main results

* `MathFinLib.OUSemigroup.ouVar_eq_vasicekSDEVariance`: `ouVar σ κ t = vasicekSDEVariance σ κ t`.
* `MathFinLib.OUSemigroup.integral_vasicekShortRate_eq_ouSemigroup`: for continuous `f`,
  `𝔼[f(r_T − θ)] = ouSemigroup f σ κ T (r₀ − θ)`.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], ch. 4
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]

## Tags

Ornstein–Uhlenbeck, Vasicek model, semigroup, heat kernel, mean reversion,
MSC 91G30, MSC 60J60, JEL E43
-/

@[expose] public section

namespace MathFinLib.OUSemigroup

open MeasureTheory ProbabilityTheory WienerIntegralL2
open scoped NNReal

/-- The OU terminal variance is the Vasicek SDE variance. -/
theorem ouVar_eq_vasicekSDEVariance (σ κ t : ℝ) :
    ouVar σ κ t = vasicekSDEVariance σ κ t := by
  unfold ouVar ouHeatTime vasicekSDEVariance
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The Vasicek short rate carries the OU semigroup.** For the Vasicek short rate `r_T` started
at `r₀`, in its Wiener representation, and a continuous `f`, the expectation of `f(r_T − θ)`
is the OU semigroup of `f` at time `T` and the centred start `r₀ − θ`:
`∫ f(r_T − θ) ∂μ = ouSemigroup f σ κ T (r₀ − θ)`. The centred rate is Gaussian with mean
`e^{-κT}·(r₀ − θ)` and variance `ouVar σ κ T`
(`vasicekShortRate_hasLaw_gaussian` shifted by `θ`). -/
theorem integral_vasicekShortRate_eq_ouSemigroup (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ)
    {σ κ : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {f : ℝ → ℝ}
    (hfc : Continuous f) :
    ∫ ω, f (vasicekSDEMean r₀ θ κ T
        + σ * wienerIntegralLp B hB T (vasicekKernelLp κ hκ.le T) ω - θ) ∂μ
      = ouSemigroup f σ κ T (r₀ - θ) := by
  have h := gaussianReal_sub_const (vasicekShortRate_hasLaw_gaussian hB r₀ θ σ hκ T) θ
  have hmean : vasicekSDEMean r₀ θ κ T - θ = Real.exp (-(κ * T)) * (r₀ - θ) := by
    unfold vasicekSDEMean
    ring
  rw [hmean, ← ouVar_eq_vasicekSDEVariance] at h
  exact ouSemigroup_eq_expectation_of_hasLaw hfc hσ hκ hT h

end MathFinLib.OUSemigroup
