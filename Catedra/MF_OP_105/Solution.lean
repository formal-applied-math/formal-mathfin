/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.SystemicRiskSets

/-!
# MF-OP-105: the solution

The pinned statement of `Catedra/MF_OP_105/Challenge.lean`, repeated and proved by
`MathFinLib.exists_systemicRiskSet_pair_mixture_ne`: the aggregation counts the failures of two
firms, and the two laws let each firm gain `0` or `1`.
-/

@[expose] public section

open MeasureTheory Set

/-- **MF-OP-105: the pair of systemic value-at-risk and systemic expected shortfall does not in
general have convex level sets**, in any dimension `d ≥ 2`. -/
theorem MathFinLibFrontier.exists_systemicVaR_systemicES_not_convexLevelSets {d : ℕ} (hd : 2 ≤ d) :
    ∃ Λ : (Fin d → ℝ) → ℝ, Monotone Λ ∧ Measurable Λ ∧ (∃ C, ∀ y, |Λ y| ≤ C) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1,
      let VaR (β : ℝ) (μ : Measure ℝ) : ℝ := -sInf {x | β ≤ μ.real (Iic x)}
      let ES (μ : Measure ℝ) : ℝ := α⁻¹ * ∫ β in (0 : ℝ)..α, VaR β μ
      let R (ρ : Measure ℝ → ℝ) (F : Measure (Fin d → ℝ)) : Set (Fin d → ℝ) :=
        {k | ρ (F.map fun y ↦ Λ (y + k)) ≤ 0}
      let T (F : Measure (Fin d → ℝ)) : Set (Fin d → ℝ) × Set (Fin d → ℝ) := (R (VaR α) F, R ES F)
      let 𝓕 : Set (Set (Fin d → ℝ)) := {A | IsClosed A ∧ IsUpperSet A ∧ A ≠ univ}
      ∃ F₀ F₁ : Measure (Fin d → ℝ), IsProbabilityMeasure F₀ ∧ IsProbabilityMeasure F₁ ∧
        T F₀ = T F₁ ∧ T F₀ ∈ 𝓕 ×ˢ 𝓕 ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
          let F := ENNReal.ofReal (1 - t) • F₀ + ENNReal.ofReal t • F₁
          T F ∈ 𝓕 ×ˢ 𝓕 ∧ T F ≠ T F₀ := by
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  set Λ := MathFinLib.failureAggregation (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩
  have hm : Measurable Λ := MathFinLib.measurable_failureAggregation _ _
  refine ⟨Λ, MathFinLib.monotone_failureAggregation _ _, hm,
    ⟨5, MathFinLib.abs_failureAggregation_le _ _⟩, ?_⟩
  intro α hα VaR ES R T 𝓕
  -- on probability measures the paper's functionals are the library's
  have hV (μ : Measure ℝ) [IsProbabilityMeasure μ] (β : ℝ) :
      VaR β μ = -MathFinLib.quantile μ β := by
    simp only [VaR, MathFinLib.quantile, ProbabilityTheory.cdf_eq_real]
  have hE (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      ES μ = -MathFinLib.lowerExpectedShortfall μ α := by
    simp only [ES, hV, intervalIntegral.integral_of_le hα.1.le, integral_neg, mul_neg,
      MathFinLib.lowerExpectedShortfall]
  have hT (F : Measure (Fin d → ℝ)) [IsProbabilityMeasure F] :
      T F = (MathFinLib.systemicRiskSet (fun μ ↦ -MathFinLib.quantile μ α) Λ F,
        MathFinLib.systemicRiskSet (fun μ ↦ -MathFinLib.lowerExpectedShortfall μ α) Λ F) := by
    have (k : Fin d → ℝ) : IsProbabilityMeasure (F.map fun y ↦ Λ (y + k)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hm.comp (measurable_id.add_const k)).aemeasurable).2 ‹_›
    simp only [T, R, hV, hE, MathFinLib.systemicRiskSet]
  obtain ⟨F₀, F₁, h₀, h₁, he, hv, h⟩ :=
    MathFinLib.exists_systemicRiskSet_pair_mixture_ne h01 hα
  refine ⟨F₀, F₁, h₀, h₁, by rw [hT, hT]; exact he, by rw [hT]; exact hv, ?_⟩
  intro t ht F
  have hc1 : (1 - t).toNNReal ≤ 1 := Real.toNNReal_le_one.2 (by linarith [ht.1])
  have hF : F = (1 - t).toNNReal • F₀ + (1 - (1 - t).toNNReal) • F₁ := by
    have : 1 - (1 - t).toNNReal = t.toNNReal := by
      ext
      rw [NNReal.coe_sub hc1, Real.coe_toNNReal _ (by linarith [ht.2]), Real.coe_toNNReal _ ht.1.le,
        NNReal.coe_one, sub_sub_cancel]
    rw [this]
    rfl
  have : IsProbabilityMeasure F := hF ▸ MathFinLib.isProbabilityMeasure_mixture hc1
  rw [hT F, hT F₀, hF]
  exact h _ (Real.toNNReal_pos.2 (by linarith [ht.2])) (Real.toNNReal_lt_one.2 (by linarith [ht.1]))
