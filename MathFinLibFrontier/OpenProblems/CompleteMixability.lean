/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Open problem MF-OP-016: complete mixability

Catalogue record `MF-OP-016` (`docs/research-problems/README.md`); frontier node
`thm:uniform-convex-complete-mixability`.

A law `F` is **`n`-completely mixable** if there are random variables `X₁, …, Xₙ`, each with law
`F`, whose sum is almost surely constant. This is the extreme negative dependence of risk
aggregation: sharp bounds on the `VaR` of a sum with given marginals are built from completely
mixable pieces. The question below is an open problem of Wang's survey (*Current open questions
in complete mixability*, Probability Surveys 12, 2015). The statement asserts the positive answer.
A counterexample settles the problem by proving the negation.

A coupling is a probability measure `π` on `Fin n → E` whose coordinate marginals are `F`, so
the statement uses no definition the reader has to trust.

* MF-OP-016 (Open Problem 5): the uniform law on a bounded convex body of `ℝᵈ` is `n`-completely
  mixable for every `n ≥ d + 1`. Known for `d ≤ 1`. The library proves four partial cases
  (`MathFinLib/Risk/CompleteMixability.lean` and `CompleteMixability/`): simplices for `n` a
  multiple of `d + 1` (`MathFinLib.completelyMixable_simplex`), centrally symmetric sets for even
  `n` (`MathFinLib.completelyMixable_of_symmetric`), parallelotopes for every `n ≥ 2`
  (`MathFinLib.completelyMixable_parallelotope`) and triangles for every `n ≥ 3`
  (`MathFinLib.completelyMixable_triangle`).

MF-OP-017 (Open Problem 7, bounded absolutely continuous laws) is solved: its pinned statement is
`Catedra/MF_OP_017/Challenge.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

/-- **MF-OP-016: the uniform law on a convex body is completely mixable** (Wang 2015, Open
Problem 5). For a bounded convex set `C ⊆ ℝᵈ` with nonempty interior and `n ≥ d + 1`, there is a
coupling of `n` copies of the uniform law on `C` whose sum is almost surely constant. -/
theorem MathFinLibFrontier.uniform_convex_completelyMixable {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) (hbdd : Bornology.IsBounded C)
    (hint : (interior C).Nonempty) {n : ℕ} (hn : d + 1 ≤ n) :
    ∃ π : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x ↦ x i) = volume[|C]) ∧ ∃ c, ∀ᵐ x ∂π, ∑ i, x i = c := by
  sorry
