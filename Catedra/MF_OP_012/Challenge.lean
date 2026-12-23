/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Filtering.ZakaiUniqueness

/-!
# MF-OP-012: the statement

The statement `MathFinLibFrontier.zakai_unique_of_singularControl`, closed by `sorry`.
`Catedra/MF_OP_012/Solution.lean` restates it and proves it, and `lake comparator`
(`comparator/MF-OP-012.json`) checks that the two state the same theorem.

Calvia and Ferrari (*Nonlinear Filtering of Partially Observed Systems Arising in Singular
Stochastic Optimal Control*, Theorem 4.7) prove that the unnormalised filter of a singularly
controlled signal is the unique solution of the Zakai equation when the jump times of the control do
not accumulate. They leave the case of accumulating jump times open. The question is uniqueness, and
the statement answers it for every control: the equation has at most one solution with values in the
finite measures. That the filter is a solution is Theorem 3.4 of the source, for every control. It
is not stated here. The first public written account of a proof is Zhouding Liu's (preprint,
December 2026); the Lean proof is by axknxla, later and independent.

The statement uses these definitions of the library. `IsBrownianFamily` is a finite family of
Brownian motions on a filtration. `ZakaiSetting` collects the assumptions: continuous Brownian
paths, coefficients that are jointly measurable, adapted and bounded, `b` and `σ` Lipschitz in
space, and an adapted right-continuous control. `IsZakaiSolution` is a solution with its family of
left limits. It uses `zakaiControl` for the control terms, with the jumps `Function.jump` at the
times in `leftJumpSet`. The integrands of its stochastic integrals are assumed predictable with
square integrable paths. This holds when `g` does not depend on the outcome and the family of left
limits starts at the value of the solution at time zero.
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
    ∀ᵐ ω ∂P, ∀ t ≤ T, ζ₁ t ω = ζ₂ t ω := by
  sorry
