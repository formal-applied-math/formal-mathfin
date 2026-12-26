/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# MF-OP-119: the pinned statement

Bartesaghi, Diaz-Diaz, Grassi and Uberti (*Global balance and systemic risk in financial correlation
networks*, arXiv:2407.14272v2, after Proposition 1) conjecture that a signed graph with
`R(A) = 1` is balanced or antibalanced, where `A` is its adjacency matrix with entries `0, ±1` and

`R(A) = (tr e^A · tr e^{-A}) / (tr e^{|A|} · tr e^{-|A|})`.

The statement below is the negation: a connected signed graph with `R(A) = 1` that is neither. It is
closed by `sorry`. `Catedra/MF_OP_119/Solution.lean` restates it and proves it, and `lake comparator`
(`comparator/MF-OP-119.json`) checks that the two state the same theorem.

A signed graph is a simple graph `G` with a symmetric matrix `A` whose entries are `1` or `-1` on the
edges and `0` elsewhere. The sign of a cycle is the product of the entries of `A` along it. The graph
is balanced if every cycle has a positive sign, and antibalanced if every cycle has a positive sign
for `-A`. The statement uses no definition the reader has to trust.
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
  sorry
