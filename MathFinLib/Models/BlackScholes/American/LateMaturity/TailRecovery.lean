/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailContract
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailIntervals
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailExcess
public import MathFinLib.Probability.Analysis.Parabolic.LineIntervalConvexity
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.StrictFloor
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Put
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.StockConvexity

/-!
# A single-observation convexity deadline for the canonical log exercise boundary

The log exercise boundary is antitone. With dividends above the interest rate, comparison
with lines of low intercept gives convexity after a sufficient deadline determined by one
observation below the cap and the perpetual floor.

## Main definitions

* `chordDeadline`: the sufficient convexity deadline from one price below the intercept cap.

## Main results

* `canonicalLogBoundary_antitoneOn_pos`: the canonical log-boundary is antitone on `(0, ∞)`.
* `canonicalLogBoundary_convexOn_after_chordDeadline`: the convexity criterion from one observation.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, convexity, recovery time, dividend yield, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open Hyper
variable {k h c d T : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

/-- Below strike the initial put cannot create a second positive island. -/
theorem tail_bottom_nonpos (hp : TailSolution k h p b) (hc : 0 ≤ c)
    (hd : d ≤ chordCap k h) {x : ℝ} (hx : x ∈ Icc (expiryWall k h) 0) :
    straightDifference p k h c d x 0 ≤ 0 := by
  let f := profile (k-h-1-c) k
  let g := profile (k-h-1+2-c) h
  have hf : ProfileData (k-h-1-c) k f := profile_data hp.rate_pos.le
  have hg : ProfileData (k-h-1+2-c) h g := profile_data hp.dividend_nonneg
  have hxd : d ≤ x := hd.trans ((cap_le_wall k h).trans hx.1)
  have he := cap_excess_nonneg hp.rate_pos hp.dividend_gt_rate hc hd hf hg
    (sub_nonneg.mpr hxd) (by linarith [hx.2])
  have hp0 : p x 0 = 1 - Real.exp x := by
    rw [hp.initial,putPayoff,max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx.2))]
  change (p x 0 - price f g c d x 0) / f (x+c*0-d) ≤ 0
  apply div_nonpos_of_nonpos_of_nonneg _ (hf.pos _).le
  rw [hp0,price,mul_zero,add_zero]
  rw [excess, add_sub_cancel] at he
  linarith

/-- The interval theorem survives the dividend jump for every line of low intercept. -/
theorem canonicalLogBoundary_below_capped_line_ordConnected (hk : 0 < k) (hkh : k < h)
    (hc : 0 < c) (hd : d ≤ chordCap k h) :
    OrdConnected {t | 0 < t ∧ canonicalLogBoundary k h t < d-c*t} := by
  have hp := canonicalPrice_tailSolution hk hkh
  have ht := tail_below_line_interval hp hc (hd.trans (cap_le_wall k h))
    (fun _ hx ↦ tail_bottom_nonpos hp hc.le hd hx)
  convert ht using 1
  ext t
  by_cases hpos : 0 < t
  · simp only [Set.mem_ofPred_eq, rightBoundary_eq hpos]
  · simp [hpos]

theorem canonicalLogBoundary_antitoneOn_pos (hk : 0 < k) (hh : 0 ≤ h) :
    AntitoneOn (canonicalLogBoundary k h) (Ioi 0) := by
  intro s hs t ht hst
  exact Real.log_le_log ((floor_pos hk h).trans_le (stock_floor hk hh ht))
    (canonicalStockBoundary_antitone hk.le hst)

/-- A single observation with log price below the cap suffices. -/
def chordDeadline (k h T : ℝ) :=
  T * (chordCap k h - Real.log (floorBoundary k h)) / (chordCap k h - canonicalLogBoundary k h T)

theorem chordDeadline_gt_zero (hk : 0 < k) (hkh : k < h) (hT : 0 < T)
    (hB : canonicalLogBoundary k h T < chordCap k h) : 0 < chordDeadline k h T :=
  hT.trans_le (deadline_ge_start hT (log_floor_strict hk (hk.trans hkh).le hT).le hB)

theorem canonicalLogBoundary_convexOn_after_chordDeadline (hk : 0 < k) (hkh : k < h) (hT : 0 < T)
    (hB : canonicalLogBoundary k h T < chordCap k h) :
    ConvexOn ℝ (Ioi (chordDeadline k h T)) (canonicalLogBoundary k h) :=
  convexOn_of_low_intercepts (canonicalLogBoundary_antitoneOn_pos hk (hk.trans hkh).le)
    (fun _ ht ↦ (log_floor_strict hk (hk.trans hkh).le ht).le)
    (fun _ _ hc hd ↦ canonicalLogBoundary_below_capped_line_ordConnected hk hkh hc hd) hT hB

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
