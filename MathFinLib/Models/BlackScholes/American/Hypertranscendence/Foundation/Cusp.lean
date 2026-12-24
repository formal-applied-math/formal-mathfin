/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.SharpEdge
public import MathFinLib.Models.BlackScholes.American.LateMaturity.UniformGrid

/-!
# Integrability of the critically weighted gap

For the canonical put with parameters `k > 0`, `h ≥ 0`, write `R = speed k h ^ 2`, let
`M z = ∫ t in (0, ∞), exp (z t) (log B t - log (floor boundary))` be the transform of the log
boundary gap, and let `criticalWeight k h t = exp (R t) (log B t - log (floor boundary))`. The
weighted gap is integrable on `(0, ∞)`.

## Main definitions

* `criticalWeight k h t`: the log boundary gap of the canonical put weighted by `exp (R t)`.

## Main results

* `integrableOn_criticalWeight`: `criticalWeight k h` is integrable on `(0, ∞)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, Laplace transform, square-root singularity, MSC 35R35,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Geometry Stopping MeasureTheory Set
noncomputable section
variable {k h t w : ℝ}

/-- The log boundary gap of the canonical put, `log B(t) - log (floor boundary)`, weighted by
`exp (speed k h ^ 2 * t)`. -/
def criticalWeight (k h t : ℝ) := Real.exp (speed k h ^ 2 * t) *
    (canonicalLogBoundary k h t - Real.log (floorBoundary k h))

private theorem critical_bounds (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    0 < criticalWeight k h t ∧ criticalWeight k h t ≤ gapUpperConst k h ∧
      criticalWeight k h t ≤ gapUpperConst k h * t ^ (-(3/2:ℝ)) := by
  have hc := gapUpperConst_pos k h
  refine ⟨mul_pos (Real.exp_pos _) (sub_pos.mpr (log_floor_strict hk hh ht)),?_⟩
  have hm := mul_le_mul_of_nonneg_left (canonicalLogBoundary_gap_bounds hk hh ht).2
    (Real.exp_pos (speed k h ^ 2 * t)).le
  have hb : criticalWeight k h t ≤ gapUpperConst k h * (1+t)^(-(3/2:ℝ)) := by
    apply hm.trans_eq
    rw [tailScale,mul_left_comm,← Real.exp_add, Real.rpow_def_of_pos (by positivity)]
    ring_nf
  refine ⟨hb.trans ?_,hb.trans ?_⟩
  · exact mul_le_of_le_one_right hc.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)) hc.le

theorem integrableOn_criticalWeight (hk : 0 < k) (hh : 0 ≤ h) :
    IntegrableOn (criticalWeight k h) (Ioi 0) := by
  have hb : Measurable (canonicalLogBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable.log
  have hm : Measurable (criticalWeight k h) := by unfold criticalWeight; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · refine Integrable.mono' (integrableOn_const (C := gapUpperConst k h) (by simp))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (critical_bounds hk hh ht.1).1.le]
    exact (critical_bounds hk hh ht.1).2.1
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
      (by norm_num : -(3/2:ℝ) < -1) zero_lt_one).const_mul (gapUpperConst k h))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := zero_lt_one.trans (show 1 < t from ht)
    rw [Real.norm_of_nonneg (critical_bounds hk hh hp).1.le]
    exact (critical_bounds hk hh hp).2.2

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
