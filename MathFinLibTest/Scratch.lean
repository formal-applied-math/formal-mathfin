import MathFinLib.Models.Jumps.JumpDiffusionMeasureChange
import MathFinLib.Models.Jumps.KouEsscher
import MathFinLib.Probability.Jumps.ItoLevyGenerator
import MathFinLib.Probability.Jumps.JumpMeasure

namespace Scratch0

open MeasureTheory ProbabilityTheory MathFinLib Set
open scoped NNReal

theorem kou_exp_moment_finite_iff {p η₁ η₂ u : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (h₁ : 0 < η₁)
    (h₂ : 0 < η₂) :
    Integrable (fun x ↦ Real.exp (u * x)) (kouJumpLaw p η₁ η₂) ↔ u ∈ Ioo (-η₂) η₁ :=
  integrable_exp_mul_kouJumpLaw_iff hp₀ hp₁ h₁ h₂

theorem kou_esscher_measure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {p η₁ η₂ b σ S₀ : ℝ} {Λ : ℝ≥0}
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ (kouJumpLaw p η₁ η₂)) (hp₀ : 0 < p) (hp₁ : p < 1)
    (h₁ : 1 < η₁) (h₂ : 0 < η₂) (hΛ : 0 < Λ) (hS₀ : S₀ ≠ 0) (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃! θ, (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) :=
  h.existsUnique_isPricingMeasure_tilted_kou hp₀ hp₁ h₁ h₂ hΛ hS₀ r hT

end Scratch0

namespace Scratch1

open MeasureTheory ProbabilityTheory MathFinLib Set
open scoped NNReal ENNReal

theorem jump_count_compensator {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsComplete P]
    {m : Ω → Measure (ℝ × E)} {ν : Measure E} [SigmaFinite ν] (h : HasJumpIntensity 𝓕 P m ν)
    {K : Set E} (hK : MeasurableSet K) (hKν : ν K ≠ ∞) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P A (fun (t : ℝ≥0) _ ↦ (ν K).toReal * t) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, A t ω = (m ω).real (Ioc (0 : ℝ) t ×ˢ K) :=
  h.exists_isCompensator_count hK hKν

theorem jump_integral_compensator {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsComplete P]
    {m : Ω → Measure (ℝ × E)} {ν : Measure E} [SigmaFinite ν] (h : HasJumpIntensity 𝓕 P m ν)
    {G : (ℝ≥0 × Ω) × E → ℝ} (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGi : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    ∃ A B : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P A B ∧ ∀ᵐ ω ∂P, ∀ t,
      A t ω = markIntegral m G t ω ∧
        B t ω = markIntegral (fun _ ↦ referenceIntensity ν) G t ω :=
  h.exists_isCompensator hG hGi

theorem compound_sum_compensator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {Λ : ℝ≥0}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    {u : ℝ → ℝ} (hu : Measurable u) (hui : Integrable u ν) :
    IsCompensator 𝓕 P (fun t ω ↦ compoundSum (N t) (fun i ω ↦ u (J i ω)) ω)
      (fun (t : ℝ≥0) _ ↦ Λ * (∫ x, u x ∂ν) * t) :=
  h.isCompensator_compoundSum hu hui

end Scratch1

namespace Scratch2

open MeasureTheory ProbabilityTheory MathFinLib
open scoped NNReal

theorem ito_levy_continuous_part {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {W X : ℝ≥0 → Ω → ℝ} {m : Ω → Measure (ℝ × E)} {ν : Measure E} {b σ : ℝ≥0 × Ω → ℝ}
    {γ : (ℝ≥0 × Ω) × E → ℝ} (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω + markIntegral m γ t ω) ∧
      ∀ T, HasItoDifferential (.singleton h.brownian) T Y (fun s ω ↦ b (s, ω))
        fun _ s ω ↦ σ (s, ω) :=
  h.exists_hasItoDifferential

end Scratch2
