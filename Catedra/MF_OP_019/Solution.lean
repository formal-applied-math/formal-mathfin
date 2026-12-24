/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.UnitBallUniqueness

/-!
# MF-OP-019, the comparator's solution

The statement of `Catedra/MF_OP_019/Challenge.lean`, repeated verbatim and proved from the library.
`MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall_neg_mul` is the same statement in every finite
dimension and for every real `c`, so the hypotheses on `n` and `c` are not used.
-/

@[expose] public section

open MathFinLib.FilteredIto

set_option linter.unusedVariables false in
/-- **MF-OP-019: pathwise uniqueness in the unit ball with weak mean reversion** (DeBlassie 2004,
Section 5, question 1). For `n ≥ 2` and `0 < c ≤ 2 (√2 - 1)`, two solutions of
`dX = -c X dt + √(2 (1 - |X|²)) dB` that stay in the closed unit ball, on one filtered space, for
one `n`-dimensional Brownian motion and from the same start, agree almost surely. -/
theorem MathFinLibFrontier.sdePathwiseUniqueOn_unitBall {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 2 * (√2 - 1)) :
    SDEPathwiseUniqueOn (fun _ (x : Fin n → ℝ) i ↦ -c * x i)
      (fun _ x i (j : Fin n) ↦ if i = j then √(2 * (1 - ∑ k, x k ^ 2)) else 0)
      {x | ∀ t, ∑ k, x t k ^ 2 ≤ 1} := by
  exact sdePathwiseUniqueOn_unitBall_neg_mul c
