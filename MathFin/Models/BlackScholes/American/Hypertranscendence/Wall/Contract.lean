/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Control
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Smooth

/-! # A contraction on each radial subdomain

Fix a `Regime` for the wall data and a start time `T ≥ a`, and let `E` be a radial subset of
the zone at `T`. On candidates `U` (continuous, with continuous radial travel, and bounded by
`M shape ‖w‖`), the fixed-point operator `phi Q T` maps into functions bounded by
`M shape ‖w‖`, and halves the weighted distance between two candidates. On an open radial set
it maps holomorphic bounded functions to holomorphic functions.

## Main results

* `Wall.Data.Regime.numerator`: the numerator of `phi` is at most `(C + 1) shape ‖w‖`.
* `Wall.Data.Regime.self_map`: `Bounded E M (phi Q T U)` for a candidate `U`.
* `Wall.Data.Regime.contract`: `Bounded E r (U - W)` implies
  `Bounded E (r / 2) (phi Q T U - phi Q T W)`.
* `Wall.Data.Regime.smooth_phi`: on an open radial `E`, `phi Q T U` is holomorphic when `U` is
  holomorphic and bounded.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, free boundary, integral equation, contraction mapping, holomorphy,
MSC 35R35, MSC 35K10, MSC 91G20
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

namespace Data.Regime
variable {D : Data} {Q U W : ℂ → ℂ} {E : Set ℂ} {a b B C H M δ T r : ℝ}
    (R : Regime D Q a b B C H M δ)

include R

theorem flux_cont (ht : a ≤ T) (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) : ContinuousOn (D.costAt Q T U * U) E := by
  refine ContinuousOn.mul ?_ hu.cont
  exact fun w hw =>
    ((R.chart _ ht).regular (R.near he hz hu hw)).continuousAt.comp_continuousWithinAt
      (f := fun u => (D.F T:ℂ) - travel D.ρ T U u) (x := w) (s := E)
      (continuousWithinAt_const.sub (hu.path w hw))

theorem numerator (ht : a ≤ T) (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) {w : ℂ} (hw : w ∈ E) :
    ‖D.old T w (travel D.ρ T U w) -
      Wall.recent (travel D.ρ T U) (D.costAt Q T U * U) w‖ ≤ (C+1)*shape ‖w‖ := by
  have hn := R.new.size he (mul_pos R.pos R.ball).le
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) R.ball).le (R.speed ht) hu.path
    (R.flux_cont ht he hz hu) (hu.motion D.ρpos R.ball.le he) (R.control ht he hz hu) hw
  apply (norm_sub_le _ _).trans
  rw [add_mul]
  refine add_le_add (R.old.size ht (he.pos hw) (R.move he hz hu hw)) (hn.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (shape_pos (norm_nonneg _)).le
  have hle := mul_le_mul_of_nonneg_left (hz hw).2.le (show 0 ≤ 2*H*B*M^2 from
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) R.future.le) R.pos.le) (sq_nonneg _))
  linarith [R.recent]

theorem self_map (ht : a ≤ T) (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) : Bounded E M (D.phi Q T U) := by
  intro w hw
  rw [Data.phi,norm_mul]
  have h := (R.chart _ ht).inv (R.near he hz hu hw)
  have hh := R.numerator ht he hz hu hw
  refine (mul_le_mul hh h (norm_nonneg _) ((norm_nonneg _).trans hh)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right R.radius (shape_pos (norm_nonneg _)).le

theorem recent_diff (ht : a ≤ T) (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) (hv : Candidate E D.ρ T M W)
    (hr : 0 ≤ r) (hd : Bounded E r (U-W)) {w : ℂ} (hw : w ∈ E) :
    ‖Wall.recent (travel D.ρ T U) (D.costAt Q T U * U) w -
      Wall.recent (travel D.ρ T W) (D.costAt Q T W * W) w‖ ≤
        6*H*B*M * δ*r * shape ‖w‖ := by
  have hm := R.ball
  have hb := R.pos
  have hf := R.future
  have hn := R.new.diff he (mul_pos R.pos R.ball).le
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) R.ball).le (R.speed ht)
    (show 0 ≤ 2*B*r by positivity) (show 0 ≤ 2*Real.exp (-D.ρ*T)*r by positivity)
    hu.path hv.path (R.flux_cont ht he hz hu) (R.flux_cont ht he hz hv)
    (hu.motion D.ρpos hm.le he) (hv.motion D.ρpos hm.le he)
    (R.control ht he hz hu) (R.control ht he hz hv)
    (hu.sub_motion hv D.ρpos he hr hd) (R.control_diff ht he hz hu hv hr hd) hw
  apply hn.trans
  apply mul_le_mul_of_nonneg_right _ (shape_pos (norm_nonneg _)).le
  linarith [mul_le_mul_of_nonneg_left (hz hw).2.le (show 0 ≤ 6*H*B*M*r by positivity)]

theorem contract (ht : a ≤ T) (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) (hv : Candidate E D.ρ T M W)
    (hr : 0 ≤ r) (hd : Bounded E r (U-W)) :
    Bounded E (r/2) (D.phi Q T U - D.phi Q T W) := by
  intro w hw
  have hq := R.chart _ ht
  have h₀ := R.near he hz hu hw
  have h₁ := R.near he hz hv hw
  have hcost := (hq.ilip h₀ h₁).trans (mul_le_mul_of_nonneg_left
    (R.control_shift he hz hu hv hr hd hw) R.pos.le)
  have hrecent := R.recent_diff ht he hz hu hv hr hd hw
  have hpast := R.old.diff ht (he.pos hw) (R.move he hz hu hw) (R.move he hz hv hw)
    (mul_nonneg (mul_nonneg (by norm_num) R.width.le) hr)
    (hu.sub_small hv D.ρpos he hz hr hd hw)
  have hnum :
      ‖(D.old T w (travel D.ρ T U w) -
          Wall.recent (travel D.ρ T U) (D.costAt Q T U * U) w) -
        (D.old T w (travel D.ρ T W w) -
          Wall.recent (travel D.ρ T W) (D.costAt Q T W * W) w)‖ ≤
      C*(2*δ*r)*shape ‖w‖ + 6*H*B*M*δ*r*shape ‖w‖ := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hpast hrecent)
  apply (norm_product (R.numerator ht he hz hu hw) (hq.inv h₁) hnum hcost).trans
  linarith only [mul_le_mul_of_nonneg_right R.half
    (mul_nonneg hr (shape_pos (norm_nonneg w)).le)]

theorem smooth_phi (ht : a ≤ T) (ho : IsOpen E) (he : Radial E)
    (hz : E ⊆ zone D.ρ T δ) (hu : Smooth E U) (hb : Bounded E M U) :
    Smooth E (D.phi Q T U) := by
  have hc := Candidate.of_hol (ρ := D.ρ) (T := T) ho he hu hb
  have hx : Smooth E (travel D.ρ T U) := travel_smooth ho he hu hb
  have hq : Smooth E (D.costAt Q T U) := by
    intro w hw
    exact ((R.chart _ ht).regular (R.near he hz hc hw)).comp w
      (f := fun u => (D.F T:ℂ) - travel D.ρ T U u)
      (differentiableAt_const (D.F T:ℂ) |>.sub (hx hw))
  have hprod : Smooth E (D.costAt Q T U * U) := fun _ hw => (hq hw).mul (hu hw)
  have hnew := recent_smooth ho he hx hprod (mul_pos R.pos R.ball)
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) R.ball)
    (hc.motion D.ρpos R.ball.le he) (R.control ht he hz hc)
  have hzero (w : ℂ) (hw : w ∈ E) : D.costAt Q T U w ≠ 0 :=
    (R.chart _ ht).nz (R.near he hz hc hw)
  intro w hw
  exact (((D.old_smooth (R.range ht) ho he hx) hw).sub (hnew hw)).mul
    ((hq hw).inv (hzero _ hw))

end Data.Regime
end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
