/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.UnitInterval

/-!
# MF-OP-011: the statement

The statement `MathFinLibFrontier.peacock_exists_rawMarkovMartingale`, closed by `sorry`.
`Catedra/MF_OP_011/Solution.lean` restates it and proves it, and `lake comparator`
(`comparator/MF-OP-011.json`) checks that the two state the same theorem.

A peacock is a family of laws with a first moment that increases in convex order. Pammer, Robinson
and Schachermayer (*A regularized Kellerer theorem in arbitrary dimension*, Section 4.1) ask
whether some weakly continuous peacock on `ℝᵈ` has no mimicking martingale that is Markov for its
raw filtration. The statement says that there is none. It imports only
Mathlib and is written on the path space with its coordinate process: the convex order and the
Markov property are spelled out, so it uses no definition of this library.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

/-- **MF-OP-011: every weakly continuous peacock on `ℝᵈ` is mimicked by a martingale that is Markov
for its raw filtration** (the question of Pammer, Robinson and Schachermayer, Section 4.1, answered
by Liu 2026). The filtration is the natural one of the coordinate process, neither completed nor
made right-continuous. -/
theorem MathFinLibFrontier.peacock_exists_rawMarkovMartingale {d : ℕ}
    {μ : I → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hint : ∀ t, Integrable id (μ t : Measure (EuclideanSpace ℝ (Fin d))))
    (hconv : ∀ s t, s ≤ t → ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ univ φ →
      Integrable φ (μ s : Measure (EuclideanSpace ℝ (Fin d))) →
      Integrable φ (μ t : Measure (EuclideanSpace ℝ (Fin d))) →
      ∫ x, φ x ∂(μ s : Measure (EuclideanSpace ℝ (Fin d))) ≤
        ∫ x, φ x ∂(μ t : Measure (EuclideanSpace ℝ (Fin d))))
    (hcont : Continuous μ) :
    ∃ P : Measure (I → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P ∧
      (∀ t, P.map (fun ω ↦ ω t) = μ t) ∧
      Martingale (fun t (ω : I → EuclideanSpace ℝ (Fin d)) ↦ ω t)
        (Filtration.natural (fun t (ω : I → EuclideanSpace ℝ (Fin d)) ↦ ω t)
          fun t ↦ (measurable_pi_apply t).stronglyMeasurable) P ∧
      ∀ s t, s ≤ t → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        P[fun ω ↦ f (ω t) |
            Filtration.natural (fun t (ω : I → EuclideanSpace ℝ (Fin d)) ↦ ω t)
              (fun t ↦ (measurable_pi_apply t).stronglyMeasurable) s] =ᵐ[P]
          P[fun ω ↦ f (ω t) | MeasurableSpace.comap (fun ω ↦ ω s) inferInstance] := by
  sorry
