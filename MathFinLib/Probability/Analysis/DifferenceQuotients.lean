/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.LHopital

/-!
# Central difference quotients

The first and second central difference quotients of a real function tend to its first and second
derivatives as the step tends to zero.

## Main results

* `tendsto_central_difference`: where `w` has derivative `w'`, the quotient
  `(w (x + h) - w (x - h)) / (2 h)` tends to `w'`.
* `tendsto_second_central_difference`: where `u` is differentiable near `x` with derivative `u'`,
  and `u'` has derivative `u''` at `x`, the quotient
  `(u (x + h) - 2 u x + u (x - h)) / h²` tends to `u''`.

## Tags

central difference, difference quotient, second derivative, finite difference, MSC 26A24,
MSC 65D25
-/

@[expose] public section

namespace MathFinLib

open Filter
open scoped Topology

/-- **The central difference quotient tends to the derivative.** -/
theorem tendsto_central_difference {w : ℝ → ℝ} {w' x : ℝ} (hw : HasDerivAt w w' x) :
    Tendsto (fun h ↦ (w (x + h) - w (x - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 w') := by
  have hplus : HasDerivAt (fun h ↦ w (x + h)) w' 0 :=
    HasDerivAt.comp_const_add x 0 (by simpa using hw)
  have hminus : HasDerivAt (fun h ↦ w (x - h)) (-w') 0 :=
    HasDerivAt.comp_const_sub x 0 (by simpa using hw)
  have h := (hplus.sub hminus).tendsto_slope
  refine ((h.div_const 2).congr' ?_).trans_eq (by ring_nf)
  filter_upwards with h
  simp [slope_def_field, div_div, mul_comm]

/-- **The second central difference quotient tends to the second derivative**: for `u`
differentiable near `x` with derivative `u'`, and `u'` with derivative `u''` at `x`. -/
theorem tendsto_second_central_difference {u u' : ℝ → ℝ} {x u'' : ℝ}
    (hu : ∀ᶠ y in 𝓝 x, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    Tendsto (fun h ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2) (𝓝[≠] 0) (𝓝 u'') := by
  have hp : Tendsto (fun h ↦ x + h) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto 0
  have hm : Tendsto (fun h ↦ x - h) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_sub_left x).tendsto 0
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun h ↦ u' (x + h) - u' (x - h))
    (g' := fun h ↦ 2 * h) ?_ ?_ ?_ ?_ ?_ (tendsto_central_difference hu')
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hp.eventually hu, hm.eventually hu] with h h₁ h₂
    have hplus : HasDerivAt (fun h ↦ u (x + h)) (u' (x + h)) h := h₁.comp_const_add x h
    have hminus : HasDerivAt (fun h ↦ u (x - h)) (-u' (x - h)) h := h₂.comp_const_sub x h
    exact (hplus.sub_const _).add hminus
  · filter_upwards with h
    simpa using hasDerivAt_pow 2 h
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_ne_zero two_ne_zero hh
  · have hc := hu.self_of_nhds.continuousAt.tendsto
    refine (((hc.comp hp).sub_const (2 * u x)).add (hc.comp hm)).mono_left
      nhdsWithin_le_nhds |>.trans_eq ?_
    ring_nf
  · exact ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

end MathFinLib
