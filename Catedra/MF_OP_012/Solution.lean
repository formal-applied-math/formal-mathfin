/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Filtering.ZakaiUniqueness

/-!
# MF-OP-012, the comparator's solution

The statement of `Catedra/MF_OP_012/Challenge.lean`, repeated verbatim and proved by
`MathFinLib.ae_forall_eq_of_isZakaiSolution`.
-/

@[expose] public section

open MeasureTheory Set MathFinLib
open MathFinLib.FilteredIto.CommonNoise
open scoped ENNReal NNReal

/-- **MF-OP-012: the Zakai equation of a singularly controlled signal has at most one solution**
(the case left open by Calvia and Ferrari 2022 after Theorem 4.7). The control is adapted and
right-continuous with paths of finite variation. Its jump times may accumulate. The initial law has
a square integrable density. Two solutions with values in the finite measures agree almost surely at
all times of `[0, T]`. -/
theorem MathFinLibFrontier.zakai_unique_of_singularControl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι J : Type*} [Fintype ι] [Fintype J] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ P) (T : ℝ≥0) {b : ℝ≥0 → Ω → E → E}
    {σ : ℝ≥0 → Ω → E → PiLp 2 fun _ : ι ↦ E} {g : ℝ≥0 → Ω → E → EuclideanSpace ℝ J}
    {ν : ℝ≥0 → Ω → E} {Lb Lσ : ℝ≥0} {Kb Kσ Cg : ℝ}
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg)
    (hν : ∀ ω, BoundedVariationOn (fun s ↦ ν s ω) univ)
    {ξ : Measure E} {p₀ : E → ℝ} (hp : Measurable p₀) (hp0 : ∀ x, 0 ≤ p₀ x)
    (hp2 : MemLp p₀ 2) (hξ : ξ = volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {ζ₁ ζm₁ ζ₂ ζm₂ : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ₁ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₁ t ω)] [∀ t ω, IsFiniteMeasure (ζ₂ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₂ t ω)] (h₁ : IsZakaiSolution hB T b σ g hν ξ ζ₁ ζm₁)
    (h₂ : IsZakaiSolution hB T b σ g hν ξ ζ₂ ζm₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ζ₁ t ω = ζ₂ t ω :=
  ae_forall_eq_of_isZakaiSolution hS hp hp0 hp2 hξ h₁ h₂
