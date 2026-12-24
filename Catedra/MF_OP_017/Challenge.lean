/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MF-OP-017: the pinned statement

The statement `MathFinLibFrontier.absolutelyContinuous_eventually_completelyMixable` as it was pinned
in #555, closed by `sorry`. `Catedra/MF_OP_017/Solution.lean` restates it and proves it, and
`lake comparator` (`comparator/MF-OP-017.json`) checks that the two state the same theorem.

A law `F` is `n`-completely mixable if there are random variables `X₁, …, Xₙ`, each with law `F`,
whose sum is almost surely constant. A coupling is a probability measure `π` on `Fin n → ℝ` whose
coordinate marginals are `F`, so the statement uses no definition the reader has to trust. This is
Open Problem 7 of Wang's survey (*Current open questions in complete mixability*, Probability
Surveys 12, 2015).
-/

@[expose] public section

open MeasureTheory Filter

/-- **MF-OP-017: bounded absolutely continuous laws are eventually completely mixable** (Wang
2015, Open Problem 7). If `F` is an absolutely continuous probability law carried by a bounded
interval `[a, b]`, then for all large `n` there is a coupling of `n` copies of `F` whose sum is
almost surely constant. -/
theorem MathFinLibFrontier.absolutelyContinuous_eventually_completelyMixable {F : Measure ℝ}
    [IsProbabilityMeasure F] (hac : F ≪ volume) {a b : ℝ} (hab : F (Set.Icc a b)ᶜ = 0) :
    ∀ᶠ n in atTop, ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x ↦ x i) = F) ∧ ∃ c, ∀ᵐ x ∂π, ∑ i, x i = c := by
  sorry
