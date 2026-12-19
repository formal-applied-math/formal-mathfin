/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.PickObstruction
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.PickRange
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.PickBoundary
public import MathFinLib.Probability.Analysis.CompleteMonotonicity.PickExtension
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice

/-!
# Failure of complete monotonicity at low rates

For normalized rates `0 < k ≤ 1/529` and `0 ≤ h ≤ k`, neither canonical boundary
gap above its perpetual value is completely monotone on a nonnegative tail.

## Main definitions

* `realStockGap`: the normalized stock exercise boundary minus its perpetual value.

## Main results

* `realBoundaryGaps_not_completelyMonotoneFrom_lowRate`
* `brownianUsualMarketExerciseBoundary_gaps_not_completelyMonotoneFrom`: the market statement.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickBoundary.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open MathFinLib.CompleteMonotonicity
open Stopping Filter
open scoped Topology ContDiff
noncomputable section

variable {k h T : ℝ}

/-- The stock price above its perpetual level, in normalized maturity. -/
def realStockGap (k h t : ℝ) := canonicalStockBoundary k h t - floorBoundary k h

theorem realBoundaryGaps_not_hasLowerPick_of_violation (hk : 0 < k) (hh : 0 ≤ h)
    (hphase : PickViolation k h) (hT : 0 ≤ T) :
    (¬ HasLowerPick (fun t ↦ realLogGap k h (T+t))) ∧
    (¬ HasLowerPick (fun t ↦ realStockGap k h (T+t))) := by
  have hs := floor_pos hk h
  have hm := (canonicalStockBoundary_antitone (h := h) hk.le).measurable
  constructor
  · apply no_lower_pick (f := realLogGap k h) hk hh hphase hT (hm.log.sub measurable_const) _
      zero_lt_one (H := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ rfl)
    · intro z _
      unfold logGap maturityLogBoundary
      simp [realLogGap]
    · refine ⟨-Real.log (floorBoundary k h),?_⟩
      intro t ht
      have hlo : Real.log (floorBoundary k h) ≤ canonicalLogBoundary k h t :=
        Real.log_le_log hs (stock_floor hk hh ht)
      unfold realLogGap
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith [weak_log_neg hk hh ht]
  · obtain ⟨H,hH,hreal,he⟩ := pick_stock_correction hk hh
    apply no_lower_pick (f := realStockGap k h) hk hh hphase hT
      (hm.sub measurable_const) _ hs hH hreal
    · intro z hz
      simp only [realStockGap,Complex.ofReal_sub]
      exact he z hz
    · refine ⟨1,?_⟩
      intro t ht
      unfold realStockGap
      rw [abs_of_nonneg (sub_nonneg.mpr (stock_floor hk hh ht))]
      linarith [canonicalStockBoundary_lt_one (h := h) hk.le ht]

theorem realBoundaryGaps_not_hasLowerPick (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorBoundary k h))) (hT : 0 ≤ T) :
    (¬ HasLowerPick (fun t ↦ realLogGap k h (T+t))) ∧
    (¬ HasLowerPick (fun t ↦ realStockGap k h (T+t))) :=
  realBoundaryGaps_not_hasLowerPick_of_violation hk hh (pick_below hk hh hhk hphase) hT

theorem realBoundaryGaps_not_completelyMonotoneFrom (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorBoundary k h))) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (realLogGap k h) T) ∧
    (¬ CompletelyMonotoneFrom (realStockGap k h) T) := by
  obtain ⟨hx,hy⟩ := realBoundaryGaps_not_hasLowerPick hk hh hhk hphase hT
  exact ⟨fun hf ↦ hx hf.lowerPick, fun hf ↦ hy hf.lowerPick⟩

/-- A sufficient uniform range using only a rational parameter bound. -/
theorem realBoundaryGaps_not_completelyMonotoneFrom_lowRate (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hsmall : k ≤ 1 / 529) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (realLogGap k h) T) ∧
    (¬ CompletelyMonotoneFrom (realStockGap k h) T) :=
  realBoundaryGaps_not_completelyMonotoneFrom hk hh hhk (pick_low_rate_uniform hk hh hsmall) hT

/-- The normalized market boundary gaps above their perpetual levels both fail complete
monotonicity on every nonnegative tail in the low-rate range. -/
theorem brownianUsualMarketExerciseBoundary_gaps_not_completelyMonotoneFrom
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) (hsmall : k ≤ 1 / 529) (hT : 0 ≤ T) :
    (¬ CompletelyMonotoneFrom (fun t : ℝ ↦
      Real.log (brownianUsualMarketExerciseBoundary 1 k h (Real.sqrt 2) t.toNNReal) -
        Real.log (floorBoundary k h)) T) ∧
    (¬ CompletelyMonotoneFrom (fun t : ℝ ↦
      brownianUsualMarketExerciseBoundary 1 k h (Real.sqrt 2) t.toNNReal -
        floorBoundary k h) T) := by
  have h := realBoundaryGaps_not_completelyMonotoneFrom_lowRate hk hh hhk hsmall hT
  unfold realLogGap realStockGap canonicalLogBoundary canonicalStockBoundary at h
  simpa only [brownianUsualMarketExerciseBoundary_eq] using h

end

end MathFinLib.BlackScholes.AmericanPut.Hyper
