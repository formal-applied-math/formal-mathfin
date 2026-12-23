/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.Counterexamples

/-!
# MF-OP-004: the statement

Five statements, closed by `sorry`: `MathFinLibFrontier.spxVix_integrable_potentials`,
`MathFinLibFrontier.spxVix_exists_smiles`, `MathFinLibFrontier.spxVix_integrable_potentials_of_law`,
`MathFinLibFrontier.spxVix_exists_without_potentials` and
`MathFinLibFrontier.spxVix_exists_potentials_not_integrable`. `Catedra/MF_OP_004/Solution.lean`
restates them and proves them, and `lake comparator` (`comparator/MF-OP-004.json`) checks that the
two state the same theorems.

Nutz and Wiesel (*On the martingale Schrödinger bridge between two distributions*, p. 3) say that
the existence of integrable potentials for the joint SPX/VIX calibration problem, "from first
principles", is open. The record asks for explicit hypotheses for continuous marginals under which
the law of least entropy has integrable dual potentials, and for their limits. The first public
written account of an answer is a preprint of Zhouding Liu (*Integrable potentials for joint SPX and VIX calibration*, 2026), which is
cited in the record; the Lean proof is by axknxla, later and independent. The first statement here is close to its Theorem 1.1. The answer here is a
theorem with a test on the three smiles, a statement that smiles with densities pass the test, a
more general theorem for the case that a calibrated law is given, and two examples. The test is
sufficient and not claimed to be necessary. It holds only if `X` stays in a compact interval of
positive numbers and `V` is bounded, and never for `τ = 0`. The dynamic gain in the conclusions is
the gain from `Δ` and `Γ` together; that each of the two is integrable is not stated.

The statements use these definitions of the library, in the namespace `MathFinLib.SpxVix`. `IsSmile`
collects the standing assumptions on the three laws: positive index levels, a VIX that is not
negative, first moments of `X`, `log X`, `V²`, `Y`, `log Y`, and a law of `Y` that is not carried by
two points. `IsCalibratingWeight` is the test. `calibratedLaws` are the laws of `(X, V, Y)` with the
three marginals and the two conditional means. `IsMinEntropy` is a law of least entropy in a set.
`payoff` is the payoff of the portfolio `(f, g, h, Δ, Γ)`, `dynamicGain` its part from `Δ` and `Γ`,
and `info` what is known at the first date. `IsPotential` says that the density is the exponential
of the payoff, and `dualValues` are the values of the dual problem. `IsEquivProd` says that a law
has the null sets of a product measure.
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
          IsGreatest (dualValues τ μ θ ν R Q) (klDiv Q R).toReal) := by
  sorry

/-- **MF-OP-004: the test can be passed.** Let `Y > 0` have a law that no two points carry, with a
mean for `Y` and `log Y`. For every `τ > 0` there are laws of `X` and `V` with densities, on compact
intervals of positive numbers, such that the three smiles pass the test. -/
theorem MathFinLibFrontier.spxVix_exists_smiles {τ : ℝ} (hτ : 0 < τ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hpos : ∀ᵐ y ∂ν, 0 < y) (h₁ : Integrable (fun y ↦ y) ν)
    (h₂ : Integrable Real.log ν) (h₃ : ∀ y₁ y₂ : ℝ, ν {y₁, y₂} < 1) :
    ∃ (μ θ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (ψ₁ ψ₂ : ℝ → ℝ), (μ ≪ volume ∧ θ ≪ volume) ∧
      (∃ a > 0, ∃ b, (∀ᵐ x ∂μ, x ∈ Icc a b) ∧ ∀ᵐ v ∂θ, v ∈ Icc a b) ∧
      IsSmile μ θ ν ∧ IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ (1 / 2) := by
  sorry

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
        IsGreatest (dualValues τ μ θ ν R Q) (klDiv Q R).toReal) := by
  sorry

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
        ¬∃ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ := by
  sorry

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
        ∀ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ → ¬Integrable h ν := by
  sorry
