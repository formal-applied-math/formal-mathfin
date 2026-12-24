/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian VaR and CVaR closed forms

The closed forms of value-at-risk and expected shortfall for a loss `L ~ N(μ, σ²)`, as functions of
the mean, the standard deviation and the normal quantile `z = Φ⁻¹(α)`:

  `gaussianVaR μ σ z = μ + σ z`,    `gaussianCVaR μ σ z α = μ + σ ϕ(z) / (1 − α)`.

They are the risk measures of the random variable `L`: `valueAtRisk_of_hasLaw_gaussianReal`
(`Risk/GaussianValueAtRisk.lean`) and `expectedShortfall_of_hasLaw_gaussianReal`
(`Risk/GaussianExpectedShortfall.lean`). Statements about Gaussian losses are made there.

## Main definitions

* `gaussianVaR`: the Gaussian VaR `μ + σ z` of a loss `L ~ N(μ, σ²)` at the quantile
  `z = Φ⁻¹(α)`.
* `gaussianCVaR`: the Gaussian CVaR `μ + σ ϕ(z) / (1 − α)` at the quantile `z` and level `α`.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Ch 2; Ch 2.2.4; Ch 2.3

## Tags

Gaussian VaR, Gaussian CVaR, normal quantile, parametric VaR, variance-covariance method,
MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open ProbabilityTheory Real

/-- Gaussian VaR at quantile `z = Φ⁻¹(α)` for a loss `L ~ N(μ, σ²)`. -/
noncomputable def gaussianVaR (μ σ z : ℝ) : ℝ := μ + σ * z

/-- Gaussian CVaR at quantile `z` and level `α` for a loss `L ~ N(μ, σ²)`. -/
noncomputable def gaussianCVaR (μ σ z α : ℝ) : ℝ :=
  μ + σ * (gaussianPDFReal 0 1 z / (1 - α))

end MathFinLib
