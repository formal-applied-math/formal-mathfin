/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.SignedNetworkBalance

/-!
# MF-OP-119: the solution

The pinned statement of `Catedra/MF_OP_119/Challenge.lean`, repeated and proved by
`MathFinLib.SignedGraph.exists_connected_not_isBalanced`: the product of a triangle with positive
edges and a triangle with negative edges.
-/

@[expose] public section

open Matrix NormedSpace

/-- **MF-OP-119, the negation of the conjecture.** There is a connected signed graph with
`R(A) = 1` that is neither balanced nor antibalanced. -/
theorem MathFinLibFrontier.exists_signedGraph_conditioning_eq_one_not_balanced :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A : Matrix V V ℝ),
      G.Connected ∧ A.IsSymm ∧ (∀ i j, G.Adj i j → A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, ¬ G.Adj i j → A i j = 0) ∧
      (trace (exp A) * trace (exp (-A))) /
        (trace (exp (A.map abs)) * trace (exp (-A.map abs))) = 1 ∧
      (¬ ∀ (v : V) (p : G.Walk v v), p.IsCycle → 0 < (p.darts.map fun d ↦ A d.fst d.snd).prod) ∧
      ¬ ∀ (v : V) (p : G.Walk v v), p.IsCycle →
        0 < (p.darts.map fun d ↦ (-A) d.fst d.snd).prod := by
  obtain ⟨V, hF, hD, G, A, hG, hA, h⟩ := MathFinLib.SignedGraph.exists_connected_not_isBalanced
  exact ⟨V, hF, hD, G, A, hG, hA.isSymm, hA.sign_of_adj, hA.eq_zero_of_not_adj, h⟩
