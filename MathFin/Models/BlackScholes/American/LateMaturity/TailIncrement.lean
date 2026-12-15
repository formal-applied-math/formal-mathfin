/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.LateMaturity.TailContract
public import MathFin.Models.BlackScholes.American.Stopping.Smoothness.IncrementPositivity

/-!
# Strict positivity of time increments on high-yield continuation slices

For the canonical American put with normalized rate `k` and dividend yield `h`, `0 < k < h`,
`canonicalIncrementGauge k h δ x t` is the time increment
`canonicalPrice k h x (t + δ) - canonicalPrice k h x t` divided by a positive profile in `x`.
This file shows that the gauge solves a parabolic equation in the continuation region and
proves its strict positivity above the strike and on slices where the boundary is constant
in time.

## Main results

* `canonicalIncrementGauge_equation`: the gauge solves a drift-diffusion equation with no
  zeroth-order term in the continuation region.
* `canonicalIncrementGauge_pos_above_strike`: for `δ > 0`, `x > 0` and `t > 0` the gauge is
  positive.
* `canonicalIncrementGauge_pos_on_flat_slice`: if the boundary is constant on `[A, U]`, the
  gauge is positive above the boundary at times `t` with `A < t` and `t + δ ≤ U`.
* `canonicalIncrementGauge_fit_of_same_boundary`: if the boundary takes the same value at `t`
  and `t + δ`, the gauge and its `x`-derivative vanish at that boundary point.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, time increment, strong maximum principle, dividend yield,
MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff

/-- The continuation point remains in continuation after a nonnegative time shift. -/
private theorem tail_increment_region {k h δ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 ≤ δ) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t < x) :
    (x,t) ∈ canonicalContinuationRegion k h ∧
    (x,t+δ) ∈ canonicalContinuationRegion k h := by
  have htδ := add_pos_of_pos_of_nonneg ht hδ
  have hb := rightBoundary_antitoneOn hk hhk ht.le htδ.le (le_add_of_nonneg_right hδ)
  rw [rightBoundary_eq ht, rightBoundary_eq htδ] at hb
  have hc {s : ℝ} (hs : 0 < s) (hz : canonicalLogBoundary k h s < x) :
      (x,s) ∈ canonicalContinuationRegion k h := by
    have hiff := canonicalPrice_strict_continuation_iff (k := k) (h := h) hk.le x
      (T := s.toNNReal) (Real.toNNReal_pos.mpr hs)
    rw [Real.coe_toNNReal s hs.le] at hiff
    exact ⟨hs, hiff.mpr
      (by rw [← Hyper.weak_exp_boundary hk hh hs, Real.exp_lt_exp]; exact hz)⟩
  exact ⟨hc ht hx, hc htδ (hb.trans_lt hx)⟩

private theorem tailTimeIncrement_contDiffAt {k h δ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 ≤ δ) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t < x) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => canonicalTimeIncrement k h δ z.1 z.2) (x,t) := by
  obtain ⟨hz0, hz1⟩ := tail_increment_region hk hh hhk hδ ht hx
  have hp0 : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ => canonicalPrice k h z.1 z.2.toNNReal) (x,t) :=
    (canonicalPrice_contDiffAt hk.le hz0).of_le (WithTop.coe_le_coe.mpr le_top)
  have hp1 : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ => canonicalPrice k h z.1 z.2.toNNReal) (x,t+δ) :=
    (canonicalPrice_contDiffAt hk.le hz1).of_le (WithTop.coe_le_coe.mpr le_top)
  have hshift : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ => canonicalPrice k h z.1 (z.2+δ).toNNReal) (x,t) :=
    hp1.comp (f := fun z : ℝ × ℝ => (z.1,z.2+δ)) (x,t) (by fun_prop)
  exact hshift.sub hp0

private theorem tailTimeIncrement_equation {k h δ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 ≤ δ) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t < x) :
    deriv (canonicalTimeIncrement k h δ x) t =
      deriv (deriv (fun y => canonicalTimeIncrement k h δ y t)) x +
        (k-h-1)*deriv (fun y => canonicalTimeIncrement k h δ y t) x -
        k*canonicalTimeIncrement k h δ x t := by
  obtain ⟨hz0, hz1⟩ := tail_increment_region hk hh hhk hδ ht hx
  have hs0 : ContDiffAt ℝ 2 (fun y => canonicalPrice k h y t.toNNReal) x :=
    ((canonicalPrice_contDiffAt hk.le hz0).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (f := fun y : ℝ => (y,t)) x (by fun_prop)
  have hs1 : ContDiffAt ℝ 2 (fun y => canonicalPrice k h y (t+δ).toNNReal) x :=
    ((canonicalPrice_contDiffAt hk.le hz1).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (f := fun y : ℝ => (y,t+δ)) x (by fun_prop)
  have hd0 : DifferentiableAt ℝ (fun s => canonicalPrice k h x s.toNNReal) t :=
    ((canonicalPrice_contDiffAt hk.le hz0).comp (f := fun s : ℝ => (x,s)) t
      (by fun_prop)).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun s => canonicalPrice k h x s.toNNReal) (t+δ) :=
    ((canonicalPrice_contDiffAt hk.le hz1).comp (f := fun s : ℝ => (x,s)) (t+δ)
      (by fun_prop)).differentiableAt (by simp)
  have hsecond : deriv (deriv (fun y => canonicalTimeIncrement k h δ y t)) x =
      deriv (deriv (fun y => canonicalPrice k h y (t+δ).toNNReal)) x-
        deriv (deriv (fun y => canonicalPrice k h y t.toNNReal)) x := by
    simpa only [canonicalTimeIncrement,iteratedDeriv_succ,iteratedDeriv_zero] using
      iteratedDeriv_fun_sub (n := 2) hs1 hs0
  have hdt : DifferentiableAt ℝ (fun s => canonicalPrice k h x (s+δ).toNNReal) t := by
    simpa only [Function.comp_def,id_eq] using hd1.comp t (differentiableAt_id.add_const δ)
  rw [hsecond]
  unfold canonicalTimeIncrement
  rw [deriv_fun_sub (Hyper.weak_differentiable hk hh
    (add_pos_of_pos_of_nonneg ht hδ) x) (Hyper.weak_differentiable hk hh ht x)]
  rw [deriv_fun_sub hdt hd0]
  have hshift : deriv (fun s => canonicalPrice k h x (s+δ).toNNReal) t =
      deriv (fun s => canonicalPrice k h x s.toNNReal) (t+δ) :=
    deriv_comp_add_const (fun s => canonicalPrice k h x s.toNNReal) δ t
  rw [hshift,canonicalPrice_continuation_pde hk.le hz1,
    canonicalPrice_continuation_pde hk.le hz0]
  ring

theorem canonicalIncrementGauge_contDiffAt {k h δ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 ≤ δ) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t < x) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => canonicalIncrementGauge k h δ z.1 z.2) (x,t) := by
  have hf := profile_data (β := k-h-1) hk.le
  exact (tailTimeIncrement_contDiffAt hk hh hhk hδ ht hx).div
    ((hf.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp (x,t) contDiffAt_fst)
    (hf.pos x).ne'

theorem canonicalIncrementGauge_equation {k h δ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 ≤ δ) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t < x) :
    deriv (canonicalIncrementGauge k h δ x) t =
      deriv (deriv (fun y => canonicalIncrementGauge k h δ y t)) x +
        incrementDrift k h x*deriv (fun y => canonicalIncrementGauge k h δ y t) x := by
  have hs := tailTimeIncrement_contDiffAt hk hh hhk hδ ht hx
  have hsx : ContDiffAt ℝ 2 (fun y => canonicalTimeIncrement k h δ y t) x := by
    simpa only [Function.comp_def] using hs.comp x
      (show ContDiffAt ℝ 2 (fun y : ℝ => (y,t)) x by fun_prop)
  have hst : DifferentiableAt ℝ (canonicalTimeIncrement k h δ x) t :=
    (hs.comp t (show ContDiffAt ℝ 2 (fun s : ℝ => (x,s)) t by fun_prop)).differentiableAt
      (by norm_num)
  have hf : ProfileData ((k-h-1)-0) k (profile (k-h-1) k) := by
    simpa only [sub_zero] using profile_data (β := k-h-1) hk.le
  have he := gauge_equation (c := 0) (d := 0) hf hsx hst
    (tailTimeIncrement_equation hk hh hhk hδ ht hx)
  have hfun : Comparison.gauge (canonicalTimeIncrement k h δ) (profile (k-h-1) k) 0 0 =
      canonicalIncrementGauge k h δ := by
    funext y s
    simp [Comparison.gauge,canonicalIncrementGauge]
  rw [hfun] at he
  simpa only [zero_mul,add_zero,sub_zero,incrementDrift,logSlope,mul_div_assoc] using he

private theorem tailIncrementGauge_initial_pos {k h δ x : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 < δ) (hx : 0 < x) :
    0 < canonicalIncrementGauge k h δ x 0 := by
  have hp := canonical_tail_solution hk hhk
  apply div_pos _ ((profile_data hk.le).pos x)
  unfold canonicalTimeIncrement
  rw [zero_add,hp.initial]
  apply sub_pos.mpr
  apply hp.continuation x δ hδ
  rw [rightBoundary_eq hδ]
  exact (Hyper.weak_log_neg hk hh hδ).trans hx

theorem canonicalIncrementGauge_pos_above_strike {k h δ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 < δ) (hx : 0 < x) (ht : 0 < t) :
    0 < canonicalIncrementGauge k h δ x t := by
  obtain ⟨M,hM⟩ := incrementDrift_bounded (h := h) hk
  apply positive_later_of_positive_point (U := canonicalIncrementGauge k h δ)
    (D := fun x _ => incrementDrift k h x) (β := 0) (a := 0) (x := x) (M := M) ht hx hx
    (canonicalIncrementGauge_continuous hk δ).continuousOn
  · intro z s hz hs _
    exact canonicalIncrementGauge_contDiffAt hk hh hhk hδ.le hs
      ((Hyper.weak_log_neg hk hh hs).trans hz)
  · intro z s hz hs _
    exact canonicalIncrementGauge_equation hk hh hhk hδ.le hs
      ((Hyper.weak_log_neg hk hh hs).trans hz)
  · intro z _ _ _ _
    exact hM z
  · intro z s _ _ _
    exact canonicalIncrementGauge_nonneg hk hδ.le z s
  · exact tailIncrementGauge_initial_pos hk hh hhk hδ hx

theorem canonicalIncrementGauge_pos_on_flat_slice {k h δ A x t U : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 < δ) (hA : 0 < A)
    (hflat : ∀ s ∈ Icc A U, canonicalLogBoundary k h s = canonicalLogBoundary k h A)
    (hx : canonicalLogBoundary k h A < x) (ht : A < t) (htU : t + δ ≤ U) :
    0 < canonicalIncrementGauge k h δ x t := by
  obtain ⟨M,hM⟩ := incrementDrift_bounded (h := h) hk
  apply positive_later_of_positive_point (U := canonicalIncrementGauge k h δ)
    (D := fun x _ => incrementDrift k h x) (β := canonicalLogBoundary k h A)
    (a := A) (x := 1) (M := M) ht
    (by linarith [Hyper.weak_log_neg hk hh hA]) hx
    (canonicalIncrementGauge_continuous hk δ).continuousOn
  · intro z s hz hs hst
    exact canonicalIncrementGauge_contDiffAt hk hh hhk hδ.le (hA.trans hs)
      (by rwa [hflat s ⟨hs.le, by linarith⟩])
  · intro z s hz hs hst
    exact canonicalIncrementGauge_equation hk hh hhk hδ.le (hA.trans hs)
      (by rwa [hflat s ⟨hs.le, by linarith⟩])
  · intro z _ _ _ _
    exact hM z
  · intro z s _ _ _
    exact canonicalIncrementGauge_nonneg hk hδ.le z s
  · exact canonicalIncrementGauge_pos_above_strike hk hh hhk hδ (by norm_num) hA

theorem canonicalIncrementGauge_fit_of_same_boundary {k h δ t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hδ : 0 ≤ δ) (ht : 0 < t)
    (heq : canonicalLogBoundary k h (t+δ) = canonicalLogBoundary k h t) :
    canonicalIncrementGauge k h δ (canonicalLogBoundary k h t) t = 0 ∧
      HasDerivAt (fun x => canonicalIncrementGauge k h δ x t) 0
        (canonicalLogBoundary k h t) := by
  have hp := canonical_tail_solution hk hhk
  have htδ := add_pos_of_pos_of_nonneg ht hδ
  have hval : canonicalTimeIncrement k h δ (canonicalLogBoundary k h t) t = 0 := by
    unfold canonicalTimeIncrement
    rw [hp.exercise _ (t+δ) htδ (by rw [rightBoundary_eq htδ, heq]),
      hp.exercise _ t ht (by rw [rightBoundary_eq ht]), sub_self]
  have hd₀ := Hyper.weak_smooth_fit hk hh ht
  have hd₁ := Hyper.weak_smooth_fit hk hh htδ
  rw [heq] at hd₁
  have hf := profile_data (β := k-h-1) hk.le
  refine ⟨by simp [canonicalIncrementGauge,hval],?_⟩
  have hnum : HasDerivAt (canonicalTimeIncrement k h δ · t) 0
      (canonicalLogBoundary k h t) := by
    convert! hd₁.sub hd₀ using 1
    simp
  convert! hnum.div (hf.hasDeriv (canonicalLogBoundary k h t))
    (hf.pos (canonicalLogBoundary k h t)).ne' using 1
  rw [hval]
  simp

end MathFin.BlackScholes.AmericanPut.Geometry
