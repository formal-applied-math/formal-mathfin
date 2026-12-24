/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.WeakSolution

/-!
# MF-OP-019: the pinned statement

The statement `MathFinLibFrontier.sdePathwiseUniqueOn_unitBall` as it was pinned in #972, before
the proof, closed by `sorry`. `Catedra/MF_OP_019/Solution.lean` restates it and proves it, and
`lake comparator` (`comparator/MF-OP-019.json`) checks that the two state the same theorem.

The equation is `dX = -c X dt + √(2 (1 - |X|²)) dB` in the closed unit ball of `ℝⁿ`. The question is
the first one of Section 5 of DeBlassie (*Uniqueness for diffusions degenerating at the boundary of
a smooth bounded set*, Ann. Probab. 32, 2004). The statement uses the library's notion of a
solution, `FilteredIto.SolvesSDE`: continuous adapted paths on any filtered probability space, with
an Itô integral that asks no moment.
-/

@[expose] public section

open MathFinLib.FilteredIto

/-- **MF-OP-019: pathwise uniqueness in the unit ball with weak mean reversion** (DeBlassie 2004,
Section 5, question 1). For `n ≥ 2` and `0 < c ≤ 2 (√2 - 1)`, two solutions of
`dX = -c X dt + √(2 (1 - |X|²)) dB` that stay in the closed unit ball, on one filtered space, for
one `n`-dimensional Brownian motion and from the same start, agree almost surely. -/
theorem MathFinLibFrontier.sdePathwiseUniqueOn_unitBall {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 2 * (√2 - 1)) :
    SDEPathwiseUniqueOn (fun _ (x : Fin n → ℝ) i ↦ -c * x i)
      (fun _ x i (j : Fin n) ↦ if i = j then √(2 * (1 - ∑ k, x k ^ 2)) else 0)
      {x | ∀ t, ∑ k, x t k ^ 2 ≤ 1} := by
  sorry
