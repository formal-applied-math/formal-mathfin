/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Kellerer.RawFiltration
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# MF-OP-011, the comparator's solution

The statement of `Catedra/MF_OP_011/Challenge.lean`, repeated verbatim and proved from the
library: `IsPeacock` and `IsMarkovMartingale` unfold to the hypotheses and the conclusion of the
challenge, and `MathFinLib.IsPeacock.exists_isMarkovMartingale` proves it in every
finite-dimensional space.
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
  obtain ⟨P, hP, hlaw, hM⟩ :=
    (MathFinLib.IsPeacock.mk hint fun s t hst φ hφ ↦ hconv s t hst φ hφ).exists_isMarkovMartingale
      hcont
  exact ⟨P, hP, hlaw, hM.martingale, fun s t hst f hf hb ↦ hM.isMarkovProcess hst hf hb⟩
