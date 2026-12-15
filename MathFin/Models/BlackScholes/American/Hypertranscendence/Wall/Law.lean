/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Put
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Exterior
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Lip
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Velocity

/-! # The heat law from the Brownian stopping identity

For `k > 0` and `h ≥ 0`, layer data `D` built from the American put (`Market D k h`) satisfy the
Laplace identity `D.Lap`. Hence they satisfy the exterior heat identity `D.Exterior` and, with
the square-root modulus of the log exercise gap, the Lipschitz modulus `D.Lip`.

## Main results

* `Market.twoSidedLaplace`: `Market D k h → D.Lap` for `k > 0`, `h ≥ 0`.
* `Market.exterior`: `Market D k h → D.Exterior` for `k > 0`, `h ≥ 0`.
* `Market.lip`: `Market D k h → D.Lip` for `k > 0`, `h ≥ 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, heat identity, Laplace transform, stopping identity, MSC 35R35,
MSC 60G40, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFin.BlackScholes.AmericanPut.Stopping

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

open Stopping Geometry
variable {D : Data} {k h z l : ℝ}

private theorem layer_sum (hk : 0 < k) (hd : Market D k h)
    (h₁ : 1 < l) (hl : l = z - drift k h) {u : ℝ} (hu : 0 ≤ u) :
    (∫ y in Ioo 0 u, Real.exp (-z*y) * D.q y) =
      (Real.exp (l*Real.log (floorBoundary k h)) / perpetualExponent k h) *
        (balanceSource k h l (Real.log (floorBoundary k h)) -
          balanceSource k h l (Real.log (floorBoundary k h) + u)) := by
  let d := Real.log (floorBoundary k h)
  let S := balanceSource k h l
  let A := Real.exp (l*d) / perpetualExponent k h
  have hh (y : ℝ) : HasDerivAt (fun x => -A * S (d+x))
      (Real.exp (-z*y) * D.q y) y := by
    have hb := (balanceSource_deriv h₁ k h (d+y)).comp y
      ((hasDerivAt_id' y).const_add d)
    apply (hb.const_mul (-A)).congr_deriv
    have hq : Real.exp (l*d) * Real.exp (-l*(d+y)) =
        Real.exp (-z*y) * Real.exp (drift k h * y) := by
      rw [← Real.exp_add, ← Real.exp_add,hl]
      congr 1
      ring
    rw [Real.exp_add d y,show Real.exp d = floorBoundary k h from Real.exp_log (floor_pos hk h),
      hd.cost]
    unfold carry A
    linear_combination -((-k + h*floorBoundary k h * Real.exp y) / perpetualExponent k h) * hq
  have hc : Continuous (fun y => Real.exp (-z*y) * D.q y) :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-z*y))).mul D.qc
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hh y) (hc.intervalIntegrable _ _),
    add_zero]
  dsimp [A,d,S]
  ring

private theorem layer_time (hk : 0 < k) (hh : 0 ≤ h) (hd : Market D k h)
    (h₁ : 1 < l) (hl : l = z - drift k h) (hs : 0 < balanceRate k h l) :
    (∫ t in Ioi 0, Real.exp (-balanceRate k h l*t) *
      ∫ y in Ioo 0 (D.F t), Real.exp (-z*y) * D.q y) =
        Real.exp (l*Real.log (floorBoundary k h)) / perpetualExponent k h *
          (1/balanceRate k h l * balanceSource k h l (Real.log (floorBoundary k h)) -
            1/(l*(l-1))) := by
  let d := Real.log (floorBoundary k h)
  let A := Real.exp (l*d) / perpetualExponent k h
  let S := balanceSource k h l
  let s := balanceRate k h l
  have hn : -s < 0 := neg_lt_zero.mpr hs
  have ht (t : ℝ) (ht0 : 0 < t) :
      Real.exp (-s*t) * (∫ y in Ioo 0 (D.F t), Real.exp (-z*y) * D.q y) =
        A * (Real.exp (-s*t) * S d - Real.exp (-s*t) * S (canonicalLogBoundary k h t)) := by
    rw [layer_sum hk hd h₁ hl (D.pos ht0).le,hd.gap, realLogGap,add_sub_cancel]
    dsimp [A,d,S]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi ht, integral_const_mul,
    integral_sub ((integrableOn_exp_mul_Ioi hn 0).mul_const _)
      (balance_source_integrable hk hh l hs),
    integral_mul_const, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero]
  dsimp only [A,d,S,s]
  rw [canonicalPrice_spatialBalance hk hh l h₁ hs]
  ring

private theorem balance_cancel {s : ℝ} (h₁ : 1 < l) (hs : 0 < s)
    (he : s = balanceRate k h l) (A B : ℝ) :
    A * (B - balanceSource k h l 0) - s * (A * (1/s * B - 1/(l*(l-1)))) = A := by
  have h₀ : 0 < l := zero_lt_one.trans h₁
  have hm : 0 < l-1 := sub_pos.mpr h₁
  have hid : 1 + balanceSource k h l 0 = s / (l*(l-1)) := by
    simp only [he,balanceRate,balanceSource,mul_zero,Real.exp_zero,mul_one]
    field_simp
    ring
  rw [show balanceSource k h l 0 = s/(l*(l-1))-1 by linarith]
  field_simp
  ring

theorem Market.twoSidedLaplace (hd : Market D k h) (hk : 0 < k) (hh : 0 ≤ h) : D.Lap := by
  filter_upwards [eventually_gt_atTop (speed k h),eventually_gt_atTop (1+drift k h)] with z hz hz'
  let l := z-drift k h
  have h₁ : 1 < l := by dsimp [l]; linarith
  have he : balanceRate k h l = z^2 - D.ρ := by
    rw [hd.rate,speed_sq hk h,balanceRate]
    unfold l drift
    ring
  have hs : 0 < balanceRate k h l := by
    rw [he,hd.rate]
    exact sub_pos.mpr (pow_lt_pow_left₀ hz (speed_pos hk h).le (by decide))
  have hv : Continuous (fun y => Real.exp (-z*y) * D.q y) :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-z*y))).mul D.qc
  have H (y : ℝ) : Real.exp (-z*y - z^2*D.τ y) * D.mass y =
      Real.exp (-balanceRate k h l*D.τ y) * (Real.exp (-z*y) * D.q y) := by
    unfold Data.mass
    rw [mul_comm (D.q y), ← mul_assoc, ← mul_assoc, ← Real.exp_add,← Real.exp_add, he]
    ring_nf
  simp_rw [H]
  rw [D.layer hs hv, layer_time hk hh hd h₁ rfl hs, layer_sum hk hd h₁ rfl D.Lpos.le,
    hd.cap, add_neg_cancel, balance_cancel h₁ hs rfl,hd.atom,hd.cap]
  rw [div_mul_eq_mul_div,← Real.exp_add]
  unfold l
  ring_nf

theorem Market.exterior (hd : Market D k h) (hk : 0 < k) (hh : 0 ≤ h) : D.Exterior :=
  D.exterior (hd.twoSidedLaplace hk hh)

theorem Market.lip (hd : Market D k h) (hk : 0 < k) (hh : 0 ≤ h) : D.Lip := by
  apply D.lip (hd.exterior hk hh)
  unfold Data.Holder
  rw [hd.gap]
  exact gap_holder hk hh

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
