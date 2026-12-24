/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.Counterexamples

/-!
# MF-OP-004, the comparator's solution

The statements of `Catedra/MF_OP_004/Challenge.lean`, repeated verbatim and proved by
`MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials`,
`MathFinLib.SpxVix.exists_smiles_for_integrable_potentials`,
`MathFinLib.SpxVix.integrable_potentials`,
`MathFinLib.SpxVix.exists_isMinEntropy_without_potentials` and
`MathFinLib.SpxVix.exists_potentials_not_integrable`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set MathFinLib MathFinLib.SpxVix
open scoped ENNReal

/-- **MF-OP-004: integrable Schrödinger potentials for joint SPX/VIX calibration, from the three
smiles.** Let the smiles pass the test `IsCalibratingWeight`: the forward and the variance swap have
the right prices, and two bounded functions `ψ₁`, `ψ₂` of the later index level satisfy a list of
moment conditions and keep a density that is linear in `X`, `log X` and `V²` at least `δ > 0`. Let
`R` have the null sets of a product measure and let the product of the smiles have finite entropy
relative to `R`. Then there is exactly one calibrated law of least entropy, and it has potentials.
For all of them the static parts are integrable, the dynamic gain is integrable with conditional
mean zero under every calibrated law of finite entropy, and the potentials solve the dual problem if
`R` is equivalent to the product. -/
theorem MathFinLibFrontier.spxVix_integrable_potentials {τ : ℝ} {μ θ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    (hm : IsSmile μ θ ν) {ψ₁ ψ₂ : ℝ → ℝ} {δ : ℝ} (hψ : IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ δ)
    {R : Measure ((ℝ × ℝ) × ℝ)} [IsProbabilityMeasure R] (hR : IsEquivProd R)
    (hPR : klDiv ((μ.prod θ).prod ν) R ≠ ∞) :
    (∃! Q, IsMinEntropy (calibratedLaws τ μ θ ν) R Q) ∧
    ∀ Q, IsMinEntropy (calibratedLaws τ μ θ ν) R Q →
      (∃ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ) ∧
      ∀ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ →
        Integrable f μ ∧ Integrable g θ ∧ Integrable h ν ∧
        ∫ x, f x ∂μ + ∫ v, g v ∂θ + ∫ y, h y ∂ν = (klDiv Q R).toReal ∧
        (∀ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ →
          Integrable (dynamicGain τ Δ Γ) Q' ∧ Q'[dynamicGain τ Δ Γ | info] =ᵐ[Q'] 0 ∧
          Integrable (llr Q R) Q' ∧ ∫ ω, llr Q R ω ∂Q' = (klDiv Q R).toReal) ∧
        (R ≪ (μ.prod θ).prod ν → ∫ ω, Real.exp (payoff τ f g h Δ Γ ω) ∂R = 1 ∧
          IsGreatest (dualValues τ μ θ ν R Q) (klDiv Q R).toReal) :=
  MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials hm hψ hR hPR

/-- **MF-OP-004: the test can be passed.** Let `Y > 0` have a law that no two points carry, with a
mean for `Y` and `log Y`. For every `τ > 0` there are laws of `X` and `V` with densities, on compact
intervals of positive numbers, such that the three smiles pass the test. -/
theorem MathFinLibFrontier.spxVix_exists_smiles {τ : ℝ} (hτ : 0 < τ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hpos : ∀ᵐ y ∂ν, 0 < y) (h₁ : Integrable (fun y ↦ y) ν)
    (h₂ : Integrable Real.log ν) (h₃ : ∀ y₁ y₂ : ℝ, ν {y₁, y₂} < 1) :
    ∃ (μ θ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (ψ₁ ψ₂ : ℝ → ℝ), (μ ≪ volume ∧ θ ≪ volume) ∧
      (∃ a > 0, ∃ b, (∀ᵐ x ∂μ, x ∈ Icc a b) ∧ ∀ᵐ v ∂θ, v ∈ Icc a b) ∧
      IsSmile μ θ ν ∧ IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ (1 / 2) :=
  MathFinLib.SpxVix.exists_smiles_for_integrable_potentials hτ hpos h₁ h₂ h₃

/-- **MF-OP-004: the same without a small spread, if a calibrated law is given.** The smiles of `X`
and `V` have no atoms and live on compact intervals of positive numbers. `Y` exceeds with positive
probability a level that `X` does not exceed. The product of the smiles has finite entropy relative
to `R`, which has the null sets of a product measure, and some calibrated law of finite entropy
charges every event that this product charges. The last hypothesis is not a condition on the smiles,
and it is necessary: without such a law there are no potentials. The conclusions are those of
`spxVix_integrable_potentials`. -/
theorem MathFinLibFrontier.spxVix_integrable_potentials_of_law {τ : ℝ} (hτ : 0 < τ)
    {μ θ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    (hm : IsSmile μ θ ν) [NullSingletonClass μ] [NullSingletonClass θ] {x₀ x₁ v₀ v₁ : ℝ}
    (hx₀ : 0 < x₀) (hμ : ∀ᵐ x ∂μ, x ∈ Icc x₀ x₁) (hv₀ : 0 < v₀)
    (hθ : ∀ᵐ v ∂θ, v ∈ Icc v₀ v₁) (hE : ∃ c, (∀ᵐ x ∂μ, x ≤ c) ∧ 0 < ν (Ioi c))
    {R : Measure ((ℝ × ℝ) × ℝ)} [IsProbabilityMeasure R] (hR : IsEquivProd R)
    (hPR : klDiv ((μ.prod θ).prod ν) R ≠ ∞) {Q : Measure ((ℝ × ℝ) × ℝ)}
    (hQ : IsMinEntropy (calibratedLaws τ μ θ ν) R Q)
    (hQ' : ∃ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ ∧ (μ.prod θ).prod ν ≪ Q') :
    (∃ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ) ∧
    ∀ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ →
      Integrable f μ ∧ Integrable g θ ∧ Integrable h ν ∧
      ∫ x, f x ∂μ + ∫ v, g v ∂θ + ∫ y, h y ∂ν = (klDiv Q R).toReal ∧
      (∀ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ →
        Integrable (dynamicGain τ Δ Γ) Q' ∧ Q'[dynamicGain τ Δ Γ | info] =ᵐ[Q'] 0 ∧
        Integrable (llr Q R) Q' ∧ ∫ ω, llr Q R ω ∂Q' = (klDiv Q R).toReal) ∧
      (R ≪ (μ.prod θ).prod ν → ∫ ω, Real.exp (payoff τ f g h Δ Γ ω) ∂R = 1 ∧
        IsGreatest (dualValues τ μ θ ν R Q) (klDiv Q R).toReal) :=
  MathFinLib.SpxVix.integrable_potentials hτ hm hx₀ hμ hv₀ hθ hE hR hPR hQ hQ'

/-- **MF-OP-004, first limit: smiles without potentials.** For every `τ > 0` there are smiles with
densities on compact intervals of positive numbers for which the calibrated law of least entropy
relative to `μ ⊗ θ ⊗ ν` exists and has no potentials, although the conditional mean of `(Y, -(2/τ)
log Y)` stays in a compact subset of the interior of the convex hull of its support. The obstruction
is the known reducibility of martingale couplings; the constraint on the VIX does not remove it. -/
theorem MathFinLibFrontier.spxVix_exists_without_potentials {τ : ℝ} (hτ : 0 < τ) :
    ∃ (μ θ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (_ : IsProbabilityMeasure ν) (hm : IsSmile μ θ ν),
      (μ ≪ volume ∧ θ ≪ volume ∧ ν ≪ volume) ∧
      (∃ a > 0, ∃ b, (∀ᵐ x ∂μ, x ∈ Icc a b) ∧ (∀ᵐ v ∂θ, v ∈ Icc a b) ∧ ∀ᵐ y ∂ν, y ∈ Icc a b) ∧
      (∃ N, IsCompact N ∧ N ⊆ (problem τ hm).body ∧
        ∀ᵐ x ∂μ, ∀ᵐ v ∂θ, (problem τ hm).S (x, v) ∈ N) ∧
      ∃ Q, IsMinEntropy (calibratedLaws τ μ θ ν) ((μ.prod θ).prod ν) Q ∧
        ¬∃ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ :=
  MathFinLib.SpxVix.exists_isMinEntropy_without_potentials hτ

/-- **MF-OP-004, second limit: `h` is not integrable.** For every `τ > 0` there are smiles
with densities, where the VIX lives on a compact interval of positive numbers and the index stays
away from zero and is unbounded at both dates, for which the calibrated law of least entropy
relative to `μ ⊗ θ ⊗ ν` has potentials and `h` is not integrable for any choice of them. -/
theorem MathFinLibFrontier.spxVix_exists_potentials_not_integrable {τ : ℝ} (hτ : 0 < τ) :
    ∃ (μ θ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (_ : IsProbabilityMeasure ν) (_ : IsSmile μ θ ν),
      (μ ≪ volume ∧ θ ≪ volume ∧ ν ≪ volume) ∧
      (∃ a > 0, ∃ b, (∀ᵐ x ∂μ, a ≤ x) ∧ (∀ᵐ v ∂θ, v ∈ Icc a b) ∧ ∀ᵐ y ∂ν, a ≤ y) ∧
      (∀ c, 0 < μ (Ioi c) ∧ 0 < ν (Ioi c)) ∧
      ∃ Q, IsMinEntropy (calibratedLaws τ μ θ ν) ((μ.prod θ).prod ν) Q ∧
        (∃ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ) ∧
        ∀ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ → ¬Integrable h ν :=
  MathFinLib.SpxVix.exists_potentials_not_integrable hτ
