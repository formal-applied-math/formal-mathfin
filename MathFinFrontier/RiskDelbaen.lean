/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# Delbaen's representation of coherent risk measures

Frontier node `thm:delbaen-representation` (issue #478): a coherent risk measure on
`L^∞(Ω, P)` with the Fatou property is the supremum of `E_Q[X]` over a set of probability
measures `Q ≪ P` (Delbaen, *Coherent risk measures on general probability spaces*, 2002).

The statement is in the losses convention of the library (`ρ (X + m) = ρ X + m`, a larger loss is
worse), on `Lp ℝ ∞ P` with `P` a probability measure.

## Faithfulness

* Hypotheses: monotone for the a.e. order, translation invariance by a.e.-constants, positive
  homogeneity, subadditivity, and the Fatou property (`Xₙ → Y` a.e. with `‖Xₙ‖ ≤ M` gives
  `ρ Y ≤ liminf ρ Xₙ`).
* Conclusion: a set `S` of probability measures `Q ≪ P` such that `ρ X` is the least upper bound
  of `∫ X dQ`, `Q ∈ S`.
* Narrowing: the axioms are written on `Lp ℝ ∞ P`, not through `MathFin.IsCoherentRiskMeasure`,
  which is stated on integrable functions and would force coherence on `L¹`. The converse
  direction is not stated. Maintainer's call whether to add an `L^∞` structure.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

/-- **Delbaen's representation theorem** (Delbaen 2002, Thm 3.2): a coherent risk measure on
`L^∞(P)` with the Fatou property is the supremum of expectations under a set of probability
measures absolutely continuous with respect to `P`. -/
theorem MathFinFrontier.delbaen_representation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Lp ℝ ∞ P → ℝ)
    (mono : ∀ X Y : Lp ℝ ∞ P, (∀ᵐ ω ∂P, X ω ≤ Y ω) → ρ X ≤ ρ Y)
    (transl : ∀ (X C : Lp ℝ ∞ P) (m : ℝ), (∀ᵐ ω ∂P, C ω = m) → ρ (X + C) = ρ X + m)
    (homog : ∀ (c : ℝ) (X : Lp ℝ ∞ P), 0 ≤ c → ρ (c • X) = c * ρ X)
    (subadd : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (fatou : ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P) (M : ℝ), (∀ n, ‖X n‖ ≤ M) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (nhds (Y ω))) →
      ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) := by
  sorry
