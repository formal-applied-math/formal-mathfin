/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How bad can the dependence between two desks be?

Two desks report centred normal losses with standard deviations 2 and 3, and nothing is known
about their dependence. The largest expected shortfall of the firm's loss, over all joint laws
with these margins, is `5 κ`, where `κ = ES_α(N(0, 1))`: the sum of the two desk figures. It is
attained by the comonotone coupling. If the desks were independent the figure would be `√13 κ`,
strictly smaller, so the diversification credit of an independence assumption is `(5 − √13) κ`,
and none of it is guaranteed by the margins.

The statement is about expected shortfall only. It does not bound value-at-risk, whose largest
value over couplings can exceed the comonotone one.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Ch 8

## Tags

comonotonicity, dependence uncertainty, expected shortfall, diversification, JEL G32, MSC 91G70
-/

@[expose] public section

namespace MathFinLib.Examples.TwoDeskWorstCase

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {α : ℝ}

/-- The expected shortfall of a centred normal loss with standard deviation `s`. -/
lemma expectedShortfall_centred {s : ℝ} (hs : 0 < s) (hα : α ∈ Ioo 0 1) :
    expectedShortfall id (gaussianReal 0 (s ^ 2).toNNReal) α =
      s * expectedShortfall id (gaussianReal 0 1) α := by
  rw [(riskReport_of_hasLaw_gaussianReal (P := gaussianReal 0 (s ^ 2).toNNReal) (m := 0) (s := s)
      HasLaw.id hs hα).2.1, expectedShortfall_id_gaussianReal hα, gaussianCVaR]
  ring

/-- **The worst case over all dependence**: the largest expected shortfall of the sum of two
centred normal losses with standard deviations 2 and 3 is `5 ES_α(N(0, 1))`. -/
theorem isGreatest_two_desks (hα : α ∈ Ioo 0 1) :
    IsGreatest {r | ∃ π : Measure (ℝ × ℝ), π.map Prod.fst = gaussianReal 0 4 ∧
        π.map Prod.snd = gaussianReal 0 9 ∧ expectedShortfall (fun p ↦ p.1 + p.2) π α = r}
      (5 * expectedShortfall id (gaussianReal 0 1) α) := by
  have h := isGreatest_expectedShortfall_add (gaussianReal 0 4) (gaussianReal 0 9)
    IsGaussian.integrable_id IsGaussian.integrable_id hα
  have h2 : expectedShortfall id (gaussianReal 0 4) α =
      2 * expectedShortfall id (gaussianReal 0 1) α := by
    rw [show (4 : ℝ≥0) = ((2 : ℝ) ^ 2).toNNReal by norm_num,
      expectedShortfall_centred two_pos hα]
  have h3 : expectedShortfall id (gaussianReal 0 9) α =
      3 * expectedShortfall id (gaussianReal 0 1) α := by
    rw [show (9 : ℝ≥0) = ((3 : ℝ) ^ 2).toNNReal by norm_num,
      expectedShortfall_centred three_pos hα]
  rwa [h2, h3, ← add_mul, show (2 : ℝ) + 3 = 5 by norm_num] at h

/-- **Independent desks are strictly less risky**: the independent coupling has expected shortfall
`√13 ES_α(N(0, 1))`, below the worst case. -/
theorem independent_desks_lt_worstCase (hα : α ∈ Ioo 0 1) :
    expectedShortfall (fun p ↦ p.1 + p.2) ((gaussianReal 0 4).prod (gaussianReal 0 9)) α =
        √13 * expectedShortfall id (gaussianReal 0 1) α ∧
      √13 * expectedShortfall id (gaussianReal 0 1) α <
        5 * expectedShortfall id (gaussianReal 0 1) α := by
  have hlaw : HasLaw (fun p : ℝ × ℝ ↦ p.1 + p.2) (gaussianReal 0 (√13 ^ 2).toNNReal)
      ((gaussianReal 0 4).prod (gaussianReal 0 9)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun p : ℝ × ℝ ↦ p.1 + p.2) = fun p ↦ p.1 + p.2 from rfl, ← Measure.conv,
      gaussianReal_conv_gaussianReal, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, mul_lt_mul_of_pos_right ?_ (zero_lt_expectedShortfall_id_gaussianReal hα)⟩
  · rw [(riskReport_of_hasLaw_gaussianReal (m := 0) (s := √13) hlaw (by positivity) hα).2.1,
      expectedShortfall_id_gaussianReal hα, gaussianCVaR]
    ring
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end MathFinLib.Examples.TwoDeskWorstCase
