/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.Provenance

/-!
# Two insurers on the dividend boundary: must one of them pay?

The question: a group owns two insurers and pays dividends from both until one of them is ruined.
The surplus is on the boundary of the region in which the second insurer pays a lump. Does one of
the insurers have to pay something now, at once or at a rate that keeps the surplus on the boundary?

The group expects one claim a year. It costs the first insurer 0.45 and the second an exponential
amount with mean 1 (say millions of euros). The premiums are 0.5 and 1.5 a year, so the loadings are
11% and 50%, and the group discounts at 10% a year. The figures are illustrative.

The answer is no. The library's `HasExponentialClaims.exists_isWaitingBoundaryPoint` gives a piece
of the boundary near the surpluses `(0.45, 2.10)` at which every optimal strategy pays nothing for a
positive time, unless a claim arrives. The first insurer needs a surplus of 0.45 to survive the next
claim. While it is a little short of this amount, both insurers keep their premiums.

The result says nothing about other parts of the boundary, and it does not say how long this piece
is. There are no costs, no transfers between the insurers, no penalty for ruin and no investment
income.

## References

* [P. Azcue and N. Muler, *A multidimensional problem of optimal dividends with irreversible
  switching: a convergent numerical scheme*][AzcueMuler2018], Section 2

## Tags

optimal dividends, insurance group, free boundary, ruin, JEL G22, MSC 91G05
-/

@[expose] public section

namespace MathFinLib.Examples.DividendWait

open MeasureTheory ProbabilityTheory Set

/-- The figures and what they leave out. -/
def sheet : Provenance String where
  sources := ["illustrative figures, not calibrated to a portfolio"]
  unmodelled := ["dividend taxes and costs", "transfers between the insurers",
    "a penalty for ruin", "investment income"]

/-- The two insurers. -/
noncomputable def group : DividendModel (Fin 2) where
  premium := ![1 / 2, 3 / 2]
  weight := 1
  discount := 1 / 10
  intensity := 1
  claimLaw := (expMeasure 1).map fun ξ ↦ ![9 / 20, ξ]
  premium_pos := by norm_num [Fin.forall_fin_two]
  weight_pos := by simp
  discount_pos := by norm_num
  intensity_pos := one_pos
  isProbabilityMeasure_claimLaw :=
    have := isProbabilityMeasure_expMeasure one_pos
    inferInstance
  claim_nonneg := by
    refine (ae_map_iff (by fun_prop : Measurable fun ξ : ℝ ↦ ![9 / 20, ξ]).aemeasurable
      measurableSet_Ici).2 ?_
    filter_upwards [ae_expMeasure_pos one_pos] with ξ hξ
    exact Pi.le_def.2 (Fin.forall_fin_two.2 ⟨show (0 : ℝ) ≤ 9 / 20 by norm_num, hξ.le⟩)

theorem hasExponentialClaims_group : group.HasExponentialClaims (9 / 20) 1 := rfl

theorem levelRatio_group : group.levelRatio 1 = 90 / 11 := by
  norm_num [DividendModel.levelRatio, DividendModel.premiumWorth, group, dotProduct,
    Fin.sum_univ_two]

/-- The best surplus of the second insurer is `log (90 / 11)`, about `2.10`. The gain there is about
`0.012`. So with a little less than this surplus it is better to keep it until the next claim. -/
theorem levelGain_group : group.levelGain (9 / 20) (Real.log (90 / 11))
    = (79 / 11 - Real.log (90 / 11)) / 11 - 9 / 20 := by
  have h := hasExponentialClaims_group.levelGain_best one_pos (by rw [levelRatio_group]; norm_num)
  rw [levelRatio_group, div_one] at h
  rw [h]
  norm_num [group]
  ring

/-- **On a piece of the boundary neither insurer pays.** For all small `T > 0` the point with
`t = waitTime T` is on the boundary of the region in which the second insurer pays a lump. Every
optimal strategy from there pays nothing before `t` and the first claim. It pays no lump at once and
does not keep the surplus in the closed payment regions, so not on their boundaries. -/
theorem exists_neither_pays : ∃ T₁ > 0, ∀ T, 0 < T → T < T₁ →
    let t := group.waitTime (group.exponentialSlope 1) T
    let P := group.approach (9 / 20) (Real.log (90 / 11)) t T
    0 < t ∧ P ∈ frontier (group.payRegion 1) ∧ (∃ L : group.Strategy P, L.IsOptimal) ∧
      ∀ L : group.Strategy P, L.IsOptimal → L.PaysNothingBefore t ∧ ¬ L.LumpAtStart ∧
        ¬ L.StaysIn (⋃ i, closure (group.payRegion i)) := by
  have hF := hasExponentialClaims_group
  have hκ := levelRatio_group
  have hγ := levelGain_group
  have h1 : 2.079 < Real.log (90 / 11) := by
    refine lt_of_lt_of_le ?_ (Real.log_le_log (by norm_num)
      (show (2 : ℝ) ^ 3 ≤ 90 / 11 by norm_num))
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have h2 : Real.log (90 / 11) < 2.198 := by
    refine (Real.log_le_log (by norm_num) (show (90 / 11 : ℝ) ≤ 3 ^ 2 by norm_num)).trans_lt ?_
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_three_lt_d9]
  have he := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 33 / 50 by norm_num)
  have hthr : group.IsThreshold (9 / 20)
      (group.levelGain (9 / 20) (Real.log (group.levelRatio 1) / 1)) := by
    rw [hκ, div_one]
    refine hF.isThreshold one_pos (by norm_num) (by rw [hκ]; norm_num) (h := 3 / 20)
      (by rw [hκ, div_one]) (by rw [hγ]; linarith) (by norm_num) (by norm_num) ?_ ?_
    · rw [hγ]
      norm_num [group]
      linarith
    · rw [hγ]
      norm_num [group] at he ⊢
      linarith
  obtain ⟨T₁, hT₁, h⟩ := hF.exists_isWaitingBoundaryPoint one_pos (by rw [hκ]; norm_num) hthr
    (by rw [hκ, div_one, hγ]; linarith)
  rw [hκ, div_one] at h
  exact ⟨T₁, hT₁, fun T hT hT1 ↦ ⟨(h T hT hT1).time_pos, (h T hT hT1).mem_frontier,
    (h T hT hT1).exists_isOptimal, fun L hL ↦ ⟨(h T hT hT1).paysNothingBefore L hL,
      (h T hT hT1).not_lump_not_slide L hL⟩⟩⟩

end MathFinLib.Examples.DividendWait
