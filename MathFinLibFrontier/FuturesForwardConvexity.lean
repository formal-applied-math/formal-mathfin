/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Futures–forward convexity adjustment for a Ho–Lee term rate

Issue #68; frontier node `thm:futures-forward-convexity`.

The issue asks: in the Ho–Lee model with volatility `σ`, the expectation under the pricing measure
of the continuously compounded rate over `[T₁, T₂]` (its futures rate) exceeds the forward rate by
`½σ²T₁T₂`.

## Faithfulness note

* **Model.** The Ho–Lee HJM model of the library, `MathFinLib.HJM.hoLee`: forward curve
  `f(t,u) = f₀(u) + σ²t(u − t/2) + σ B_t`, over a continuous Brownian motion `B` on `(Ω, μ)`.
  `μ` is the pricing measure: the HJM drift condition holds under it (`hoLee_starDrift_eq`).
  The initial curve `f₀` is any continuous curve, so the model is calibrated to any initial term
  structure.
* **The rate.** `R(T₁,T₂) = −ln P(T₁,T₂)/(T₂ − T₁)`, with `P(T₁,T₂) = M.bond T₁ T₂`, the bond price
  at time `T₁` of the HJM model. Its `μ`-expectation is the futures rate.
* **The forward rate** `F(T₁,T₂) = (ln P(0,T₁) − ln P(0,T₂))/(T₂ − T₁)`, from today's bond prices
  `M.bond 0 ·` (deterministic: `hoLee_bond_zero`; it is written as a `μ`-integral of a constant,
  as `bond` takes a path).
* **Conclusion.** `𝔼^μ[R] − F = ½σ²T₁T₂`. Narrowing: the rate is the continuously compounded
  one, and the "futures rate" is read as `𝔼^μ[R]` (the margining of a futures contract is not
  modelled). The statement needs `T₁ < T₂ ≤ H` for the rate to be defined.

## Main results

* `MathFinLibFrontier.futuresForwardConvexity_hoLee`: the statement, proof `sorry`.
* `MathFinLibFrontier.exists_hoLee_setting`: vacuity probe, a continuous Brownian motion exists.

## Tags

Ho–Lee model, convexity adjustment, futures rate, forward rate, HJM, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLibFrontier

open MathFinLib MathFinLib.HJM

/-- **Futures–forward convexity adjustment in the Ho–Lee model.** For `T₁ < T₂ ≤ H`, the expected
continuously compounded rate over `[T₁, T₂]` exceeds the forward rate implied by today's bonds
by `σ² T₁ T₂ / 2`. -/
theorem futuresForwardConvexity_hoLee {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (σ : ℝ)
    (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀) {T₁ T₂ : ℝ≥0} (h12 : T₁ < T₂) (hT₂ : T₂ ≤ H) :
    (∫ ω, -Real.log ((hoLee hB hBmeas hBc H σ f₀ hf₀).bond T₁ T₂ ω) / ((T₂ : ℝ) - T₁) ∂μ)
      - (∫ ω, (Real.log ((hoLee hB hBmeas hBc H σ f₀ hf₀).bond 0 T₁ ω)
          - Real.log ((hoLee hB hBmeas hBc H σ f₀ hf₀).bond 0 T₂ ω)) ∂μ) / ((T₂ : ℝ) - T₁)
      =σ ^ 2 * T₁ * T₂ / 2 := by
  sorry

/-- **Vacuity probe**: the setting of `futuresForwardConvexity_hoLee` is inhabited, by a Brownian
motion with continuous paths on a probability space. -/
theorem exists_hoLee_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B μ ∧ (∀ t, Measurable (B t)) ∧
        ∀ ω, Continuous fun t ↦ B t ω := by
  have h := isPreBrownianReal_preBrownian
  exact ⟨_, _, _, inferInstance, h.mk _, h.isBrownianReal_mk.toIsPreBrownianReal,
    h.measurable_mk, h.continuous_mk⟩

end MathFinLibFrontier
