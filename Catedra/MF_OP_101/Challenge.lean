/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# MF-OP-101: the pinned statement

Is the inf-convolution of Lambda values at risk under capacities again a Lambda value at risk?

P. Liu and A. Schied, *Lambda Value-at-Risk under ambiguity and risk sharing* (arXiv:2511.00717v1),
define for a capacity `w` and a function `Λ : ℝ → [0, 1]` the risk measure
`ΛVaR^w(X) = inf {x : w(X > x) ≤ Λ(x)}`, with values in `[-∞, ∞]`. For continuous capacities and
functions `Λᵢ : ℝ → (0, 1)` with a positive infimum, they prove that the inf-convolution of the
`Λᵢ`-values at risk is again of this form if all `Λᵢ` are increasing, or all are decreasing. After
Proposition 8 and in the conclusion they ask whether this holds for general `Λᵢ`.

The statement says that it does not: there are two agents, with capacities and functions as in
Proposition 8 on the real line with its Borel sets, whose inf-convolution is `ΛVaR^w` for no capacity
`w` and no `Λ : ℝ → [0, 1]`. The paper leaves the class `𝒳` of random variables open and asks that it
contain the bounded ones, and the statement holds for every such class.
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
  sorry
