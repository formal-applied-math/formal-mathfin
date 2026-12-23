/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Open problem MF-OP-019: a diffusion in the unit ball with weak mean reversion

Catalogue record `MF-OP-019` (`docs/research-problems/README.md`); frontier node
`thm:unit-ball-pathwise-uniqueness`.

Let `n ≥ 2` and let `B` be an `n`-dimensional Brownian motion. The equation

`dX = -c X dt + √(2 (1 - |X|²)) dB`

has solutions that stay in the closed unit ball. Every coordinate of the noise has the same size,
and it dies at the boundary like the square root of the distance to it. In dimension one the
theorem of Yamada and Watanabe covers such a coefficient. In higher dimension it does not.

Two solutions for the same Brownian motion and from the same start: are they the same path? This is
known for `c = 0` and for `c > 2 (√2 - 1)`, about `0.83`. The statement below asserts it for the
other values, `0 < c ≤ 2 (√2 - 1)`. Two different solutions for one of these values settle the
problem too, by proving the negation. The law of a solution is unique for every `c ≥ 0`, so two
solutions cannot be told apart by their laws.

The statement uses the library's notion of a solution, `FilteredIto.SolvesSDE`: continuous adapted
paths on any filtered probability space, with an Itô integral that asks no moment.

## References

* D. DeBlassie, *Uniqueness for diffusions degenerating at the boundary of a smooth bounded set*,
  Ann. Probab. 32 (2004), Theorem 1.1 and Section 5, question 1.
* J. M. Swart, *Pathwise uniqueness for a SDE with non-Lipschitz coefficients*, Stochastic Process.
  Appl. 98 (2002).
* M. Larsson and S. Pulido, *Polynomial diffusions on compact quadric sets*, Stochastic Process.
  Appl. 127 (2017), Theorem 4.6.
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
