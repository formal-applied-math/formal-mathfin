/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia
-/
module

public import MathFinLib.Markets.Microstructure.KyleUniqueness

/-!
# MF-OP-008: the solution

The pinned statement of `Catedra/MF_OP_008/Challenge.lean`, proved by
`MathFinLib.kyleEquilibrium_unique`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **MF-OP-008: uniqueness of the one-period Gaussian Kyle equilibrium.** Let `V ~ N(m, τ²)`
and `U ~ N(0, σ²)` be independent. If a Borel strategy `φ` and a Borel pricing rule `p` form an
equilibrium (the insider's order `φ v` maximises `E[(v - p(x + U)) x]` over `x` for every value
`v`, and `p(φ(V) + U) = E[V | φ(V) + U]` almost surely), then `φ` is Kyle's linear strategy
`v ↦ (σ/τ)(v - m)` at every `v`, and the price is `m + (τ/(2σ))(φ(V) + U)` almost surely. -/
theorem MathFinLibFrontier.kyle_equilibrium_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℝ) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    {V U : Ω → ℝ} (hV : Measurable V) (hU : Measurable U)
    (hVlaw : μ.map V = gaussianReal m (τ ^ 2)) (hUlaw : μ.map U = gaussianReal 0 (σ ^ 2))
    (hindep : IndepFun V U μ) {φ p : ℝ → ℝ} (hφ : Measurable φ) (hp : Measurable p)
    (hprofit : ∀ v x : ℝ,
      ∫ ω, (v - p (x + U ω)) * x ∂μ ≤ ∫ ω, (v - p (φ v + U ω)) * φ v ∂μ)
    (hefficient : (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ]
      μ[V | MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance]) :
    (∀ v, φ v = σ / τ * (v - m)) ∧
      (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ] fun ω ↦ m + τ / (2 * σ) * (φ (V ω) + U ω) :=
  MathFinLib.kyleEquilibrium_unique μ m hτ hσ hV hU hVlaw hUlaw hindep hφ hp hprofit hefficient
