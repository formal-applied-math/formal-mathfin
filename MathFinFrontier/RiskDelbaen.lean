/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# Delbaen's representation of coherent risk measures

Frontier node `thm:delbaen-representation` (issue #478).

Source: Delbaen, *Coherent risk measures on general probability spaces* (2002), Theorem 3.2:
a coherent risk measure on `L^∞(Ω, P)` with the Fatou property is the supremum of `E_Q[X]` over a
set of probability measures `Q ≪ P`.

## Faithfulness note

Losses convention: a larger `X` is worse, `ρ` is monotone, `ρ (X + m) = ρ X + m`. The axioms are
written on `Lp ℝ ∞ P`, not through `MathFin.IsCoherentRiskMeasure`, which is stated on integrable
functions and would force coherence on `L¹`, stronger than the source. Fatou: `Xₙ → Y` a.e. with
`‖Xₙ‖ ≤ M` gives `ρ Y ≤ liminf ρ Xₙ`. The conclusion is a set `S` of probability measures
`Q ≪ P` with `ρ X = sup_{Q ∈ S} ∫ X dQ` as a least upper bound. The converse direction is not
stated, and the statement does not assert `S` is closed or convex.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

theorem MathFinFrontier.delbaen_representation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ρ : Lp ℝ ∞ P → ℝ)
    (mono : ∀ X Y : Lp ℝ ∞ P, X ≤ Y → ρ X ≤ ρ Y)
    (translation : ∀ (X C : Lp ℝ ∞ P) (m : ℝ), (C : Ω → ℝ) =ᵐ[P] (fun _ ↦ m) →
      ρ (X + C) = ρ X + m)
    (homogeneous : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (subadditive : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (fatou : ∀ (Xs : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P) (M : ℝ), (∀ n, ‖Xs n‖ ≤ M) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ (Xs n : Ω → ℝ) ω) atTop (nhds ((Y : Ω → ℝ) ω))) →
      ρ Y ≤ liminf (fun n ↦ ρ (Xs n)) atTop) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, (X : Ω → ℝ) ω ∂Q) '' S) (ρ X) := by
  sorry
