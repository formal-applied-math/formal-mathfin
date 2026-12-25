/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivatives of convex and concave functions on the line

A convex function on an open set of the line has one-sided derivatives, and they increase. The right
derivative is right-continuous, the left derivative is left-continuous, and the function is the
integral of its left derivative.

A differentiable concave function is continuously differentiable: its derivative decreases, and as a
derivative it has the intermediate value property (Darboux). A decreasing function with this
property has no jumps.

## Main definitions

* `ConvexOn.secondDerivMeasure`: the second derivative of a convex function on `ℝ`, as a measure.

## Main results

* `ConvexOn.continuousWithinAt_Ici_rightDeriv`, `ConvexOn.continuousWithinAt_Iic_leftDeriv`: the
  one-sided derivatives of a convex function are continuous from their side.
* `ConvexOn.sub_eq_integral_leftDeriv`: a convex function is the integral of its left derivative.
* `ConcaveOn.continuousOn_deriv`: the derivative is continuous.
* `ConcaveOn.contDiffOn_one`: the function is `C¹`.

## References

* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], Theorem 25.5

## Tags

convex function, concave function, one-sided derivative, continuous derivative, Darboux theorem,
MSC 26A51
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ConvexOn

variable {S : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}

/-- **The right derivative of a convex function on an open set is right-continuous.** Fix `b`
above `f'₊ x`: some slope `slope f x z` is below `b`, and `f'₊ y ≤ slope f y z`, which tends to
`slope f x z` as `y ↓ x`; the other bound is the monotonicity of `f'₊`. -/
theorem continuousWithinAt_Ici_rightDeriv (hfc : ConvexOn ℝ S f) (hS : IsOpen S)
    (hx : x ∈ S) : ContinuousWithinAt (fun y ↦ derivWithin f (Ioi y) y) (Ici x) x := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hxi : x ∈ interior S := hS.interior_eq.ge hx
  have hS' : ∀ᶠ y in 𝓝[>] x, y ∈ S := nhdsWithin_le_nhds (hS.mem_nhds hx)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hS'] with y hy hyS
    exact ha.trans_le (hfc.monotoneOn_rightDeriv hxi (hS.interior_eq.ge hyS) hy.le)
  · obtain ⟨z₀, hz₀S, hz₀⟩ := (hS'.and self_mem_nhdsWithin).exists
    replace hb : derivWithin f (Ioi x) x < b := hb
    rw [hfc.rightDeriv_eq_sInf_slope_of_mem_interior hxi] at hb
    obtain ⟨_, ⟨z, ⟨hzS, hxz⟩, rfl⟩, hzb⟩ :=
      exists_lt_of_csInf_lt (s := slope f x '' {y | y ∈ S ∧ x < y})
        ⟨_, z₀, ⟨hz₀S, hz₀⟩, rfl⟩ hb
    have hlim : Tendsto (fun y ↦ slope f y z) (𝓝 x) (𝓝 (slope f x z)) := by
      simp only [slope_def_field]
      exact ((continuousAt_const.sub ((hfc.continuousOn hS).continuousAt (hS.mem_nhds hx))).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hxz.ne')).tendsto
    filter_upwards [hlim.mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hzb), hS',
      nhdsWithin_le_nhds (eventually_lt_nhds hxz)] with y hy hyS hyz
    exact (hfc.rightDeriv_le_slope_of_mem_interior (hS.interior_eq.ge hyS) hzS hyz).trans_lt hy

/-- **The left derivative of a convex function on an open set is left-continuous.** -/
theorem continuousWithinAt_Iic_leftDeriv (hfc : ConvexOn ℝ S f) (hS : IsOpen S) (hx : x ∈ S) :
    ContinuousWithinAt (fun y ↦ derivWithin f (Iio y) y) (Iic x) x := by
  rw [← continuousWithinAt_Iio_iff_Iic]
  have hxi : x ∈ interior S := hS.interior_eq.ge hx
  have hS' : ∀ᶠ y in 𝓝[<] x, y ∈ S := nhdsWithin_le_nhds (hS.mem_nhds hx)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨z₀, hz₀S, hz₀⟩ := (hS'.and self_mem_nhdsWithin).exists
    replace ha : a < derivWithin f (Iio x) x := ha
    rw [hfc.leftDeriv_eq_sSup_slope_of_mem_interior hxi] at ha
    obtain ⟨_, ⟨z, ⟨hzS, hzx⟩, rfl⟩, haz⟩ :=
      exists_lt_of_lt_csSup (s := slope f x '' {y | y ∈ S ∧ y < x}) ⟨_, z₀, ⟨hz₀S, hz₀⟩, rfl⟩ ha
    have hlim : Tendsto (fun y ↦ slope f y z) (𝓝 x) (𝓝 (slope f x z)) := by
      simp only [slope_def_field]
      exact ((continuousAt_const.sub ((hfc.continuousOn hS).continuousAt (hS.mem_nhds hx))).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hzx.ne)).tendsto
    filter_upwards [hlim.mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds haz), hS',
      nhdsWithin_le_nhds (eventually_gt_nhds hzx)] with y hy hyS hzy
    rw [slope_comm] at hy
    exact hy.trans_le (hfc.slope_le_leftDeriv_of_mem_interior hzS (hS.interior_eq.ge hyS) hzy)
  · filter_upwards [self_mem_nhdsWithin, hS'] with y hy hyS
    exact (hfc.monotoneOn_leftDeriv (hS.interior_eq.ge hyS) hxi hy.le).trans_lt hb

/-- The left derivative of a convex function on `ℝ` is increasing. -/
theorem monotone_leftDeriv (hf : ConvexOn ℝ univ f) : Monotone fun x ↦ derivWithin f (Iio x) x := by
  simpa only [interior_univ, monotoneOn_univ] using hf.monotoneOn_leftDeriv

/-- **A convex function on an open set is the integral of its left derivative.** -/
theorem sub_eq_integral_leftDeriv (hfc : ConvexOn ℝ S f) (hS : IsOpen S) (hx : x ∈ S)
    (hy : y ∈ S) : f y - f x = ∫ u in x..y, derivWithin f (Iio u) u := by
  have hsub : uIcc x y ⊆ S := hfc.1.ordConnected.uIcc_subset hx hy
  have hi {u : ℝ} (hu : u ∈ S) : u ∈ interior S := hS.interior_eq.ge hu
  have hl : MonotoneOn (fun x ↦ derivWithin f (Iio x) x) S := by
    simpa only [hS.interior_eq] using hfc.monotoneOn_leftDeriv
  have hr : MonotoneOn (fun x ↦ derivWithin f (Ioi x) x) S := by
    simpa only [hS.interior_eq] using hfc.monotoneOn_rightDeriv
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right (f' := fun x ↦ derivWithin f (Ioi x) x)
    ((hfc.continuousOn hS).mono hsub) (fun u hu ↦ hfc.hasDerivWithinAt_rightDeriv_of_mem_interior
      (hi (hsub (Ioo_subset_Icc_self hu)))) (hr.mono hsub).intervalIntegrable]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hl.countable_not_continuousWithinAt.ae_notMem MeasureTheory.volume] with u hu hu'
  have huS : u ∈ S := hsub (uIoc_subset_uIcc hu')
  have hc : ContinuousAt (fun x ↦ derivWithin f (Iio x) x) u :=
    (not_not.1 fun h ↦ hu ⟨huS, h⟩).continuousAt (hS.mem_nhds huS)
  refine le_antisymm (ge_of_tendsto (hc.continuousWithinAt (s := Ioi u)) ?_)
    (hfc.leftDeriv_le_rightDeriv_of_mem_interior (hi huS))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hS.mem_nhds huS)] with v hv hvS
  exact (hfc.rightDeriv_le_slope_of_mem_interior (hi huS) hvS hv).trans
    (hfc.slope_le_leftDeriv_of_mem_interior huS (hi hvS) hv)

/-- **The second derivative of a convex function**, as a measure: the mass of `[x, y)` is the
increment `f'_- y - f'_- x` of the left derivative. -/
noncomputable def secondDerivMeasure (hf : ConvexOn ℝ univ f) : Measure ℝ :=
  hf.monotone_leftDeriv.stieltjesFunction.measure

instance isLocallyFiniteMeasure_secondDerivMeasure (hf : ConvexOn ℝ univ f) :
    IsLocallyFiniteMeasure hf.secondDerivMeasure :=
  inferInstanceAs (IsLocallyFiniteMeasure hf.monotone_leftDeriv.stieltjesFunction.measure)

/-- The mass which the second derivative of a convex function gives to `[x, y)`. -/
theorem secondDerivMeasure_Ico (hf : ConvexOn ℝ univ f) (x y : ℝ) :
    hf.secondDerivMeasure (Ico x y)
      = ENNReal.ofReal (derivWithin f (Iio y) y - derivWithin f (Iio x) x) := by
  have h (z : ℝ) : Function.leftLim hf.monotone_leftDeriv.stieltjesFunction z
      = derivWithin f (Iio z) z :=
    (leftLim_rightLim (hf.monotone_leftDeriv.tendsto_leftLim z)).trans
      (leftLim_eq_of_tendsto
        ((hf.continuousWithinAt_Iic_leftDeriv isOpen_univ (mem_univ z)).mono Iio_subset_Iic_self))
  rw [secondDerivMeasure, StieltjesFunction.measure_Ico, h, h]

end ConvexOn

/-- The derivative of a differentiable concave function on an open set of the line is continuous. -/
theorem ConcaveOn.continuousOn_deriv {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    (hs : IsOpen s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) : ContinuousOn (deriv f) s := by
  intro x hx
  have hanti := hf.antitoneOn_deriv hd
  have hsub {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : Icc a b ⊆ s := hf.1.ordConnected.out ha hb
  refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩)
  · obtain ⟨z, hz, hxz⟩ := (((hs.eventually_mem hx).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi x))).exists
    have hex : ∃ w ∈ s, x < w ∧ a < deriv f w := by
      by_cases h : a < deriv f z
      · exact ⟨z, hz, hxz, h⟩
      obtain ⟨m, ham, hmx⟩ := exists_between ha
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (f := f) (f' := deriv f)
        (le_of_lt hxz) (fun w hw ↦ (hd w (hsub hx hz hw)).hasDerivAt.hasDerivWithinAt) hmx
        ((not_lt.1 h).trans_lt ham)
      exact ⟨c, hsub hx hz (Ioo_subset_Icc_self hc), hc.1, hcm ▸ ham⟩
    obtain ⟨w, hw, hxw, haw⟩ := hex
    filter_upwards [hs.mem_nhds hx, gt_mem_nhds hxw] with v hv hvw
    exact haw.trans_le (hanti hv hw hvw.le)
  · obtain ⟨z, hz, hzx⟩ := (((hs.eventually_mem hx).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio x))).exists
    have hex : ∃ w ∈ s, w < x ∧ deriv f w < b := by
      by_cases h : deriv f z < b
      · exact ⟨z, hz, hzx, h⟩
      obtain ⟨m, hmx, hmb⟩ := exists_between hb
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (f := f) (f' := deriv f)
        (le_of_lt hzx) (fun w hw ↦ (hd w (hsub hz hx hw)).hasDerivAt.hasDerivWithinAt)
        (hmb.trans_le (not_lt.1 h)) hmx
      exact ⟨c, hsub hz hx (Ioo_subset_Icc_self hc), hc.2, hcm ▸ hmb⟩
    obtain ⟨w, hw, hwx, hwb⟩ := hex
    filter_upwards [hs.mem_nhds hx, lt_mem_nhds hwx] with v hv hwv
    exact (hanti hw hv hwv.le).trans_lt hwb

/-- A differentiable concave function on an open set of the line is continuously differentiable. -/
theorem ConcaveOn.contDiffOn_one {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    (hs : IsOpen s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) : ContDiffOn ℝ 1 f s := by
  rw [← zero_add 1, contDiffOn_succ_iff_deriv_of_isOpen hs, contDiffOn_zero]
  exact ⟨fun x hx ↦ (hd x hx).differentiableWithinAt, by simp, hf.continuousOn_deriv hs hd⟩
