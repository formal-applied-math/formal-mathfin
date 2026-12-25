/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.TimeIncrement


/-!
# Spatial monotonicity of the actual stopping price

For the normalized American put with `0 ≤ k`, the price at a fixed time is antitone in the
log-spot.

## Main results

* `canonicalPrice_antitone_spatial`: for `k ≥ 0` the price is antitone in log-spot.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, modulus of continuity, time regularity, at-the-money, MSC 35R35, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped Topology NNReal

theorem canonicalPrice_antitone_spatial {k h : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    Antitone (fun x => canonicalPrice k h x t.toNNReal) := by
  let μ := completedMeasure gaussianLimit
  letI : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  intro x y hxy
  simp only [canonicalPrice_eq_brownianUsualAmericanPut]
  exact value_antitone_spot (P := μ) (𝓕 := brownianUsualFiltration) (q := h) (σ := Real.sqrt 2)
    (T := t.toNNReal) brownian_completed_measurable (by norm_num : (0 : ℝ) ≤ 1) hk
    (Real.exp_pos x).le (Real.exp_pos y).le (Real.exp_le_exp.mpr hxy)

end MathFinLib.BlackScholes.AmericanPut.Stopping
