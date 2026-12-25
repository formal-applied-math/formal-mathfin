/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.GradientTrace
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ConvexSliceGradient

/-! # Spatial differentiability across the canonical exercise boundary

The exercise-side derivative joins the proved right smooth fit. This proves
spatial differentiability of the canonical price at every positive maturity.
Convex stock slices then give joint continuity of the spatial gradient, without
differentiability of the free boundary.

## Main results

* `canonicalPrice_exercise_value`: for `0 < k`, `0 ≤ h ≤ k` and `0 < t`, at or below the log
  boundary the canonical price is `1 - exp x`.
* `canonicalPrice_hasDerivAt_boundary`, `canonicalPrice_hasDerivAt_exercise`: under the same
  hypotheses, the price has spatial derivative `-exp x` at the log boundary and at every point of
  the exercise side.
* `canonicalPrice_differentiableAt_spatial`, `canonicalStockPrice_differentiableAt_spatial`: for
  `0 < k`, `0 ≤ h ≤ k` and a horizon `T > 0`, the price is spatially differentiable at every `x`
  (every `S > 0`).
* `canonicalStockPrice_continuousAt`: for `0 ≤ k` and `S > 0`, the stock price is jointly
  continuous at `(S, t)`.
* `canonicalPrice_spatial_deriv_eq_stock`: the log derivative is the stock derivative at `exp x`
  times `exp x`, for all `k`, `h`, `x` and `T`.
* `canonicalStockPrice_gradient_continuousAt`, `canonicalPrice_gradient_continuousAt`: for `0 < t`
  the spatial gradient is jointly continuous in `(x, t)` and `(S, t)`, for `0 < k` with
  `0 ≤ h ≤ k`.

## Tags

spatial differentiability, smooth fit, convex slices, exercise boundary, American put, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped NNReal Topology

theorem canonicalPrice_exercise_value {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t)
    (hx : x ≤ canonicalLogBoundary k h t) :
    canonicalPrice k h x t.toNNReal = 1-Real.exp x := by
  rw [(canonicalPrice_contact_iff_logBoundary hk hh hhk ht).mpr hx]
  exact putPayoff_of_nonpos (hx.trans (canonicalLogBoundary_neg hk hh hhk ht).le)

theorem canonicalPrice_hasDerivAt_boundary {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    HasDerivAt (fun x => canonicalPrice k h x t.toNNReal)
      (-Real.exp (canonicalLogBoundary k h t)) (canonicalLogBoundary k h t) := by
  let b := canonicalLogBoundary k h t
  have he : HasDerivAt (fun x : ℝ => 1-Real.exp x) (-Real.exp b) b := by
    exact (Real.hasDerivAt_exp b).const_sub 1
  have hl : HasDerivWithinAt (fun x => canonicalPrice k h x t.toNNReal) (-Real.exp b) (Iic b) b :=
    he.hasDerivWithinAt.congr_of_mem
      (fun x hx => canonicalPrice_exercise_value hk hh hhk ht hx) (by simp)
  have hu := hl.union (canonicalPrice_smooth_fit hk hh hhk ht)
  rw [Iic_union_Ici] at hu
  exact hu.hasDerivAt (by simp)

theorem canonicalPrice_hasDerivAt_exercise {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t)
    (hx : x ≤ canonicalLogBoundary k h t) :
    HasDerivAt (fun y => canonicalPrice k h y t.toNNReal) (-Real.exp x) x := by
  rcases hx.eq_or_lt with he | hx
  · rw [he]
    exact canonicalPrice_hasDerivAt_boundary hk hh hhk ht
  · have he : HasDerivAt (fun y : ℝ => 1-Real.exp y) (-Real.exp x) x := by
      exact (Real.hasDerivAt_exp x).const_sub 1
    apply he.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact canonicalPrice_exercise_value hk hh hhk ht (le_of_lt hy)

theorem canonicalPrice_differentiableAt_spatial {k h : ℝ} {T : ℝ≥0} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (hT : 0 < T) (x : ℝ) :
    DifferentiableAt ℝ (fun y => canonicalPrice k h y T) x := by
  have ht : (0 : ℝ) < T := hT
  rw [← Real.toNNReal_coe (r := T)]
  rcases le_or_gt x (canonicalLogBoundary k h T) with hx | hx
  · exact (canonicalPrice_hasDerivAt_exercise hk hh hhk ht hx).differentiableAt
  · apply canonicalPrice_differentiableAt_continuation hk.le ht
    rw [← exp_canonicalLogBoundary hk hh hhk ht.le]
    exact Real.exp_lt_exp.mpr hx

theorem canonicalStockPrice_differentiableAt_spatial {k h S : ℝ} {T : ℝ≥0} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (hT : 0 < T) (hS : 0 < S) :
    DifferentiableAt ℝ (fun R => canonicalStockPrice k h R T) S := by
  have hc := (canonicalPrice_differentiableAt_spatial hk hh hhk hT (Real.log S)).hasDerivAt.comp S
    (Real.hasDerivAt_log hS.ne')
  apply (hc.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioi_mem_nhds hS] with R hR
  exact canonicalStockPrice_eq_log k h _ hR

theorem canonicalStockPrice_continuousAt {k h S t : ℝ} (hk : 0 ≤ k) (hS : 0 < S) :
    ContinuousAt (fun z : ℝ × ℝ => canonicalStockPrice k h z.1 z.2.toNNReal) (S,t) := by
  have hm : ContinuousAt (fun z : ℝ × ℝ => (Real.log z.1,z.2)) (S,t) := by
    fun_prop (disch := exact hS.ne')
  have hc := (canonicalPrice_clamped_continuous (h := h) hk).continuousAt.comp
    (f := fun z : ℝ × ℝ => (Real.log z.1,z.2)) hm
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds hS)] with z hz
  exact canonicalStockPrice_eq_log k h _ hz

theorem canonicalStockPrice_gradient_continuousAt {k h S t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) (hS : 0 < S) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun R => canonicalStockPrice k h R z.2.toNNReal) z.1)
      (S,t) :=
  continuousAt_deriv_convex_slices
    (fun t _ => canonicalStockPrice_convexOn hk.le t.toNNReal)
    (fun _ _ hS ht =>
      canonicalStockPrice_differentiableAt_spatial hk hh hhk (Real.toNNReal_pos.mpr ht) hS)
    (fun _ _ hS _ => canonicalStockPrice_continuousAt hk.le hS) hS ht

/-- The chain rule in the log-spot. It holds at every point: where the stock price has no
derivative, neither has the log price, and both `deriv`s are `0`. -/
theorem canonicalPrice_spatial_deriv_eq_stock (k h x : ℝ) (T : ℝ≥0) :
    deriv (fun y => canonicalPrice k h y T) x =
      deriv (fun S => canonicalStockPrice k h S T) (Real.exp x)*Real.exp x := by
  by_cases hd : DifferentiableAt ℝ (fun S => canonicalStockPrice k h S T) (Real.exp x)
  · exact (hd.hasDerivAt.comp x (Real.hasDerivAt_exp x)).deriv
  · rw [deriv_zero_of_not_differentiableAt hd, zero_mul]
    refine deriv_zero_of_not_differentiableAt fun hp => hd ?_
    rw [← Real.log_exp x] at hp
    have hc := hp.comp (Real.exp x) (Real.differentiableAt_log (Real.exp_pos x).ne')
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (Real.exp_pos x)] with R hR
    exact canonicalStockPrice_eq_log k h _ hR

/-- Joint continuity holds across the free boundary, not just along a fixed
maturity slice or from within continuation. -/
theorem canonicalPrice_gradient_continuousAt {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun y => canonicalPrice k h y z.2.toNNReal) z.1)
      (x,t) := by
  have hm : ContinuousAt (fun z : ℝ × ℝ => (Real.exp z.1,z.2)) (x,t) := by fun_prop
  have hg := (canonicalStockPrice_gradient_continuousAt hk hh hhk ht (Real.exp_pos x)).comp
    (f := fun z : ℝ × ℝ => (Real.exp z.1,z.2)) hm
  have he : ContinuousAt (fun z : ℝ × ℝ => Real.exp z.1) (x,t) := by fun_prop
  apply (hg.mul he).congr_of_eventuallyEq
  exact .of_forall fun z => canonicalPrice_spatial_deriv_eq_stock k h z.1 z.2.toNNReal

end MathFinLib.BlackScholes.AmericanPut.Stopping
