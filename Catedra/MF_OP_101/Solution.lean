/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.LambdaValueAtRisk

/-!
# MF-OP-101: the solution

The pinned statement of `Catedra/MF_OP_101/Challenge.lean`, repeated and proved by
`MathFinLib.exists_infConvolution_lambdaValueAtRisk_ne`: the capacities are two probabilities with
bounded densities, and the levels are step functions with three values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

/-- **MF-OP-101: the inf-convolution of Lambda values at risk under continuous capacities is not in
general a Lambda value at risk.** -/
theorem MathFinLibFrontier.exists_infConvolution_lambdaVaR_ne_lambdaVaR :
    -- a capacity: increasing on the measurable sets, `0` at `∅` and `1` at the whole space
    let IsCapacity (w : Set ℝ → ℝ) : Prop := w ∅ = 0 ∧ w univ = 1 ∧
      ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → w A ≤ w B
    -- a continuous capacity: `w (Aₙ) → 0` when the measurable sets `Aₙ` decrease to `∅`
    let IsContinuous (w : Set ℝ → ℝ) : Prop := ∀ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n)) →
      Antitone A → ⋂ n, A n = ∅ → Tendsto (fun n ↦ w (A n)) atTop (𝓝 0)
    -- the Lambda value at risk, an infimum in the extended reals
    let VaR (w : Set ℝ → ℝ) (Λ : ℝ → ℝ) (X : ℝ → ℝ) : EReal :=
      sInf {r | ∃ x : ℝ, w {ω | x < X ω} ≤ Λ x ∧ r = x}
    ∃ (w₁ w₂ : Set ℝ → ℝ) (Λ₁ Λ₂ : ℝ → ℝ),
      IsCapacity w₁ ∧ IsContinuous w₁ ∧ IsCapacity w₂ ∧ IsContinuous w₂ ∧
      (∀ x, Λ₁ x ∈ Ioo 0 1) ∧ (∃ ε > 0, ∀ x, ε ≤ Λ₁ x) ∧
      (∀ x, Λ₂ x ∈ Ioo 0 1) ∧ (∃ ε > 0, ∀ x, ε ≤ Λ₂ x) ∧
      ∀ 𝒳 : Set (ℝ → ℝ), (∀ X ∈ 𝒳, Measurable X) →
        (∀ X, Measurable X → (∃ C, ∀ ω, |X ω| ≤ C) → X ∈ 𝒳) →
        ∀ (w : Set ℝ → ℝ) (Λ : ℝ → ℝ), IsCapacity w → (∀ x, Λ x ∈ Icc 0 1) →
          ∃ X ∈ 𝒳,
            sInf {r | ∃ X₁ ∈ 𝒳, ∃ X₂ ∈ 𝒳, X₁ + X₂ = X ∧ r = VaR w₁ Λ₁ X₁ + VaR w₂ Λ₂ X₂} ≠
              VaR w Λ X := by
  intro IsCapacity IsContinuous VaR
  have hc (P : Measure ℝ) [IsProbabilityMeasure P] : IsCapacity P.real ∧ IsContinuous P.real :=
    have h := MathFinLib.isContinuousCapacity_real P
    ⟨⟨h.empty, h.univ, fun _ _ hA hB hAB ↦ h.mono hA hB hAB⟩, h.tendsto_zero⟩
  have hl {Λ : ℝ → ℝ} (h : ∀ x, Λ x ∈ Icc (1 / 20) (1 / 5)) :
      (∀ x, Λ x ∈ Ioo 0 1) ∧ ∃ ε > 0, ∀ x, ε ≤ Λ x :=
    ⟨fun x ↦ ⟨by linarith [(h x).1], by linarith [(h x).2]⟩, 1 / 20, by norm_num, fun x ↦ (h x).1⟩
  obtain ⟨P₁, P₂, _, _, -, -, Λ₁, Λ₂, h₁, h₂, h⟩ :=
    MathFinLib.exists_infConvolution_lambdaValueAtRisk_ne
  exact ⟨P₁.real, P₂.real, Λ₁, Λ₂, (hc P₁).1, (hc P₁).2, (hc P₂).1, (hc P₂).2, (hl h₁).1, (hl h₁).2,
    (hl h₂).1, (hl h₂).2, fun 𝒳 hm hb w Λ _ _ ↦ h 𝒳 hm hb w Λ⟩
