/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# MF-OP-105: the pinned statement

Fissler, Hlavinová and Rudloff (*Elicitability and identifiability of set-valued measures of
systemic risk*, Finance and Stochastics 25, 2021, arXiv:1907.01306v2) measure the risk of a system
of `d` firms by the set of capital vectors that make it acceptable. For the vector `Y` of the gains,
a nondecreasing aggregation `Λ : ℝ^d → ℝ` and a scalar risk measure `ρ` it is
`R^ρ(Y) = {k | ρ(Λ(Y + k)) ≤ 0}` (their (2.1)). They conjecture that for `d ≥ 2` the pair
`(R^VaR_α, R^ES_α)` in general does not have the exhaustive convex level sets property: two laws with
the same pair need not have a mixture with that pair. This rules out a strictly consistent scoring
function for the pair.

The statement below is closed by `sorry`. `Catedra/MF_OP_105/Solution.lean` restates it and proves
it, and `lake comparator` (`comparator/MF-OP-105.json`) checks that the two state the same theorem.

As in the paper, for a law `μ` of gains `VaR_β(μ) = -inf {x | β ≤ μ(-∞, x]}` and
`ES_α(μ) = α⁻¹ ∫₀^α VaR_β(μ) dβ`. A law of `Y` is a probability measure on `ℝ^d`. The statement
gives, in every dimension `d ≥ 2`, one aggregation `Λ` such that at every level `α` there are two
laws with the same pair of sets, none of whose mixtures has that pair. All the sets that appear are
closed, as in the paper's space of values.
-/

@[expose] public section

open MeasureTheory Set

/-- **MF-OP-105: the pair of systemic value-at-risk and systemic expected shortfall does not in
general have convex level sets**, in any dimension `d ≥ 2`. -/
theorem MathFinLibFrontier.exists_systemicVaR_systemicES_not_convexLevelSets {d : ℕ} (hd : 2 ≤ d) :
    ∃ Λ : (Fin d → ℝ) → ℝ, Monotone Λ ∧ Measurable Λ ∧ ∀ α ∈ Ioo (0 : ℝ) 1,
      let VaR (β : ℝ) (μ : Measure ℝ) : ℝ := -sInf {x | β ≤ μ.real (Iic x)}
      let ES (μ : Measure ℝ) : ℝ := α⁻¹ * ∫ β in (0 : ℝ)..α, VaR β μ
      let R (ρ : Measure ℝ → ℝ) (F : Measure (Fin d → ℝ)) : Set (Fin d → ℝ) :=
        {k | ρ (F.map fun y ↦ Λ (y + k)) ≤ 0}
      let T (F : Measure (Fin d → ℝ)) : Set (Fin d → ℝ) × Set (Fin d → ℝ) := (R (VaR α) F, R ES F)
      ∃ F₀ F₁ : Measure (Fin d → ℝ), IsProbabilityMeasure F₀ ∧ IsProbabilityMeasure F₁ ∧
        T F₀ = T F₁ ∧ IsClosed (T F₀).1 ∧ IsClosed (T F₀).2 ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
          let F := ENNReal.ofReal (1 - t) • F₀ + ENNReal.ofReal t • F₁
          IsClosed (T F).1 ∧ IsClosed (T F).2 ∧ T F ≠ T F₀ := by
  sorry
