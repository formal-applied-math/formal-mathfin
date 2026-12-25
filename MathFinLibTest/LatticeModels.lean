/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The willow-tree constraints hold together

`WillowMomentConstraints` is the list of constraints on the transition matrices of a willow tree.
The two nodes `-1` and `1` with probabilities `(1 ± β)/2` satisfy it for every correlation `β`,
and these probabilities are nonnegative when `|β| ≤ 1`.
-/

@[expose] public section

open MathFinLib

namespace MathFinLibTest.LatticeModels

/-- The two nodes of the tree. -/
noncomputable def nodes : Fin 2 → ℝ := ![-1, 1]

example (β : ℕ → ℝ) :
    WillowMomentConstraints nodes β (fun k i j ↦ (1 + β k * nodes i * nodes j) / 2) := by
  have h0 : nodes 0 = -1 := rfl
  have h1 : nodes 1 = 1 := rfl
  have hsq : ∀ i : Fin 2, nodes i ^ 2 = 1 :=
    Fin.forall_fin_two.2 ⟨by rw [h0]; norm_num, by rw [h1]; norm_num⟩
  refine ⟨fun k i ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_⟩
  · simp only [Fin.sum_univ_two, h0, h1]
    ring
  · simp only [Fin.sum_univ_two, h0, h1]
    ring
  · simp only [Fin.sum_univ_two, h0, h1]
    rw [hsq i]
    ring

/-- The probabilities are nonnegative when `|β k| ≤ 1`. -/
example (β : ℕ → ℝ) (k : ℕ) (hβ : |β k| ≤ 1) (i j : Fin 2) :
    0 ≤ (1 + β k * nodes i * nodes j) / 2 := by
  rw [abs_le] at hβ
  have h : ∀ i : Fin 2, nodes i = -1 ∨ nodes i = 1 :=
    Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
  rcases h i with hi | hi <;> rcases h j with hj | hj <;> rw [hi, hj] <;> linarith [hβ.1, hβ.2]

end MathFinLibTest.LatticeModels
