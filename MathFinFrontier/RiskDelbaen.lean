/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# Delbaen's representation of coherent risk measures

Frontier node `thm:delbaen-representation` (library issue #478).

> A coherent risk measure on `L^∞(Ω, P)` with the Fatou property is the supremum of `E_Q[X]` over
> a set of probability measures `Q ≪ P` (Delbaen 2002, *Coherent risk measures on general
> probability spaces*, Thm 3.2).

The statement is on `Lp ℝ ∞ P`, losses convention (`ρ X = sup_Q E_Q[X]`).

## Faithfulness

* Monotone, translation-equivariant (`ρ (X + m) = ρ X + m`), positively homogeneous and
  subadditive are written out on `Lp ℝ ∞ P`: `MathFin.IsCoherentRiskMeasure` is stated on
  integrable functions and would impose coherence on `L¹`, which is stronger than the issue.
* Fatou: `Xₙ → Y` a.e. with `‖Xₙ‖` uniformly bounded gives `ρ Y ≤ liminf ρ Xₙ`.
* Conclusion: a set `S` of probability measures `Q ≪ P` with `ρ X` the least upper bound of
  `∫ X dQ` over `S`, for every `X`. The finite-state case is `thm:coherent-risk-representation`.

The proof is open: it needs a Krein–Šmulian-type lemma for the `(L^∞, L¹)` pairing, absent
from Mathlib.
-/

@[expose] public section

open MeasureTheory Filter ENNReal

/-- **Delbaen's representation theorem** (Delbaen 2002, Thm 3.2). -/
theorem MathFinFrontier.delbaen_representation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ρ : Lp ℝ ∞ P → ℝ)
    (hmono : ∀ X Y : Lp ℝ ∞ P, X ≤ Y → ρ X ≤ ρ Y)
    (htrans : ∀ (X : Lp ℝ ∞ P) (m : ℝ) (C : Lp ℝ ∞ P), (∀ᵐ ω ∂P, C ω = m) →
      ρ (X + C) = ρ X + m)
    (hhom : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (hsub : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (hfatou : ∀ (Xn : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P) (M : ℝ), (∀ n, ‖Xn n‖ ≤ M) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ Xn n ω) atTop (nhds (Y ω))) →
      ρ Y ≤ liminf (fun n ↦ ρ (Xn n)) atTop) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) := by
  sorry
