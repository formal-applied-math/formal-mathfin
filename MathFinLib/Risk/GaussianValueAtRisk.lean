/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ValueAtRisk
public import MathFinLib.Risk.Gaussian
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Value-at-risk of a Gaussian loss

`Risk/Gaussian.lean` records the closed form `gaussianVaR μ σ z = μ + σ z` in a quantile
parameter `z` with `Φ(z) = α`. This file proves that the closed form is the value-at-risk of the
law: for a loss `X ~ N(m, σ²)`,

  `VaR_α(X) = m + σ Φ⁻¹(α) = gaussianVaR m σ (Φ⁻¹ α)`

(`valueAtRisk_of_hasLaw_gaussianReal`). The parameter `z` of the closed-form lemmas is forced:
`Φ z = α` holds exactly when `z = Φ⁻¹(α)` (`Phi_eq_iff`, in `NormalQuantile`).

## Main results

* `valueAtRisk_of_hasLaw_gaussianReal`: `VaR_α(X) = gaussianVaR m σ (Φ⁻¹ α)` for `X ~ N(m, σ²)`.
* `valueAtRisk_of_hasGaussianLaw`: the same for any Gaussian `X`, in terms of `E X` and `Var X`.
* `valueAtRisk_of_hasLaw_stdNormal`, `valueAtRisk_affine_of_hasGaussianLaw`: the standard normal
  value `Φ⁻¹(α)`, and the value of `a X + b` for `a ≥ 0`.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Example 2.11

## Tags

Gaussian VaR, normal quantile, inverse normal CDF, value at risk closed form, normal loss,
MSC 91G70, MSC 60E05, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {α : ℝ}

/-- **The value-at-risk of a Gaussian loss** is the closed form of `Risk/Gaussian.lean`
at the normal quantile: `VaR_α(X) = m + σ Φ⁻¹(α)` for `X ~ N(m, σ²)`. -/
theorem valueAtRisk_of_hasLaw_gaussianReal {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) (hα : α ∈ Ioo 0 1) :
    valueAtRisk X P α = gaussianVaR m √(v : ℝ) (PhiInv α) := by
  rw [valueAtRisk_eq_quantile hX, quantile_gaussianReal m v hα, gaussianVaR]

/-- **The value-at-risk of a Gaussian random variable** in terms of its mean and variance:
`VaR_α(X) = E X + sd(X) Φ⁻¹(α)`. -/
theorem valueAtRisk_of_hasGaussianLaw (hX : HasGaussianLaw X P) (hα : α ∈ Ioo 0 1) :
    valueAtRisk X P α = P[X] + √Var[X; P] * PhiInv α := by
  have := hX.isProbabilityMeasure
  rw [valueAtRisk_of_hasLaw_gaussianReal ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩ hα, gaussianVaR,
    Real.coe_toNNReal _ (variance_nonneg X P)]

/-- **The value-at-risk of a standard normal loss** is the normal quantile. -/
theorem valueAtRisk_of_hasLaw_stdNormal (hX : HasLaw X (gaussianReal 0 1) P) (hα : α ∈ Ioo 0 1) :
    valueAtRisk X P α = PhiInv α := by
  rw [valueAtRisk_of_hasLaw_gaussianReal hX hα, gaussianVaR, NNReal.coe_one, Real.sqrt_one, one_mul,
    zero_add]

/-- **The value-at-risk of an affine position in a Gaussian loss**:
`VaR_α(a X + b) = a (E X + sd(X) Φ⁻¹(α)) + b` for `a ≥ 0`. -/
theorem valueAtRisk_affine_of_hasGaussianLaw (hX : HasGaussianLaw X P) (hα : α ∈ Ioo 0 1) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) :
    valueAtRisk (fun ω ↦ a * X ω + b) P α = a * (P[X] + √Var[X; P] * PhiInv α) + b := by
  have := hX.isProbabilityMeasure
  rw [valueAtRisk_add_const (hX.aemeasurable.const_mul a) hα,
    valueAtRisk_const_mul hX.aemeasurable hα ha, valueAtRisk_of_hasGaussianLaw hX hα]

end MathFinLib
