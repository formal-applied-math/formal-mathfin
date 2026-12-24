/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Futures–forward convexity adjustment for a term rate (Ho–Lee)

Library issue #68; frontier node `thm:futures-forward-convexity`.

In the Ho–Lee model with volatility `σ`, the expectation under the pricing measure of the
continuously compounded rate over `[T₁, T₂]` (its futures rate) exceeds the forward rate by
`½σ²T₁T₂`.

The statement uses the library's HJM Ho–Lee model `MathFinLib.HJM.hoLee`: `P(T₁,T₂) =
exp(−∫_{T₁}^{T₂} f(T₁,u) du)` is `HJMModel.bond`, with `f(t,u) = f₀(u) + σ²t(u − t/2) +
σ(B_t − B_0)`. The rate over `[T₁,T₂]` is `R = −ln P(T₁,T₂)/τ`, `τ = T₂ − T₁`. The forward rate
is read off today's bonds, `(ln P(0,T₁) − ln P(0,T₂))/τ`; since `bond 0 T` takes a path, it
is written as a `μ`-integral of this path-independent quantity.

## Faithfulness

* Model: any continuous initial curve `f₀`, any continuous Brownian motion on `(Ω, μ)`,
  `T₁ < T₂ ≤ H`, `μ` the measure carrying the driver (the HJM drift is the risk-neutral one).
* Narrowing: the HJM Ho–Lee model, not the short-rate model with `θ` (the two agree at time `0`,
  `hoLee_integral_discount_eq_shortRate`); the futures rate is read as `𝔼^μ[R]` (no margining).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLibFrontier

open MathFinLib MathFinLib.HJM

/-- **Ho–Lee futures–forward convexity adjustment**: `𝔼[R] − F = ½σ²T₁T₂` for the
continuously compounded rate `R` over `[T₁,T₂]` and the forward rate `F` from the initial bonds. -/
theorem futuresForwardConvexity_hoLee {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (H : ℝ≥0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀) {T₁ T₂ : ℝ≥0}
    (h12 : T₁ < T₂) (hH : T₂ ≤ H) :
    (∫ ω, -Real.log ((hoLee hB hBmeas hBc H σ f₀ hf₀).bond T₁ T₂ ω) / ((T₂ : ℝ) - T₁) ∂μ)
      - (∫ ω, (Real.log ((hoLee hB hBmeas hBc H σ f₀ hf₀).bond 0 T₁ ω)
          - Real.log ((hoLee hB hBmeas hBc H σ f₀ hf₀).bond 0 T₂ ω)) / ((T₂ : ℝ) - T₁) ∂μ)
      = σ ^ 2 * T₁ * T₂ / 2 := by
  sorry

end MathFinLibFrontier
