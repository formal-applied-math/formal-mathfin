/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Darboux

/-!
# A differentiable concave function is continuously differentiable

The derivative of a concave function on an open set of the line decreases, and as a derivative it
has the intermediate value property (Darboux). A decreasing function with this property has no
jumps.

## Main results

* `ConcaveOn.continuousOn_deriv`: the derivative is continuous.
* `ConcaveOn.contDiffOn_one`: the function is `C¹`.

## References

* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], Theorem 25.5

## Tags

concave function, continuous derivative, Darboux theorem, MSC 26A51
-/

@[expose] public section

open Filter Set
open scoped Topology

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
