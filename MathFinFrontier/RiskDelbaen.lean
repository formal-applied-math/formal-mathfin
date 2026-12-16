/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# Delbaen's representation of coherent risk measures (statement)

Library issue #478, frontier node `thm:delbaen-representation`.

The issue: "A coherent risk measure of losses on L^∞(Ω, P) with the Fatou property is the supremum
of E_Q[X] over a set of probability measures Q ≪ P (Delbaen 2002)."

The statement is on `Lp ℝ ∞ P` for a probability measure `P`. The four axioms are written out on
`Lp ℝ ∞ P` (loss convention of `MathFin.IsCoherentRiskMeasure`: monotone, translation
`ρ (X + m) = ρ X + m`, positively homogeneous, subadditive), because
`MathFin.IsCoherentRiskMeasure` is stated on integrable functions and would force `ρ` to be
coherent on `L¹`, which is stronger than the issue asks. The Fatou property: if `Xₙ → Y` almost
surely with `‖Xₙ‖∞` uniformly bounded then `ρ Y ≤ liminf ρ Xₙ` (the `liminf` is of a bounded real
sequence, since `|ρ X| ≤ ‖X‖∞` follows from the axioms). The conclusion: a set `S` of probability
measures `Q ≪ P` with `ρ X` the least upper bound of `∫ X dQ`, `Q ∈ S`, for every `X`.

Where it narrows: nothing intended. The expected-shortfall and finite-state cases are instances,
not yet derived. The proof is the Prover's (Krein–Šmulian-type step, see the issue's comments).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

/-- **Delbaen's representation theorem** (Delbaen 2002): a coherent risk measure on `L^∞(P)` with
the Fatou property is the supremum of `E_Q[X]` over a set of probability measures `Q ≪ P`. -/
theorem MathFinFrontier.delbaen_representation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ρ : Lp ℝ ∞ P → ℝ)
    (mono : ∀ X Y : Lp ℝ ∞ P, (X : Ω → ℝ) ≤ᵐ[P] Y → ρ X ≤ ρ Y)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (fatou : ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), (∃ C, ∀ n, ‖X n‖ ≤ C) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n : Ω → ℝ) ω) atTop (nhds ((Y : Ω → ℝ) ω))) →
      ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, (X : Ω → ℝ) ω ∂Q) '' S) (ρ X) := by
  sorry
