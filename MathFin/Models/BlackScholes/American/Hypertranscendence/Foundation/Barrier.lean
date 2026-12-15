/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Mode
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Lower
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Maturity

/-!
# A time-dependent lower barrier at the heat threshold

The canonical price is bounded below by the stationary put tail minus a decaying mode. The
correction is the first spatial moment of the heat equation after drift and discount are
removed, and it vanishes at the perpetual wall. This saves one factor of the displacement in
the quadratic contact estimate, which gives exponential decay of the gap between the log
exercise boundary and the perpetual level.

## Main results

* `intrinsic_gap`: the stationary put tail exceeds the payoff by at most `x - d`.
* `mode_lower`: the lower barrier for the canonical price.
* `speed_sq`: `speed k h ^ 2 = k + ((k - h - 1) / 2) ^ 2`.
* `log_gap_bound`: an explicit bound `‖logGap k h t‖ ≤ C exp (-(speed k h ^ 2) t)` for
  `t > 0`.
* `log_gap_decay`: `logGap k h = O(exp (-(speed k h ^ 2) t))` as `t → ∞`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, perpetual boundary, barrier, exponential decay, MSC 35R35,
MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFin.BlackScholes.AmericanPut.Stopping

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Filter Stopping Boundary Set Asymptotics
open scoped ContDiff Topology

variable {k h m d x a R t : ℝ}

theorem intrinsic_gap (hm : 0 < m) (hd : d ≤ 0) (hx : d ≤ x) :
    stationaryPutTail m d x - putPayoff x ≤ x - d := by
  have hp : stationaryPutTail m d x ≤ 1 - Real.exp d :=
    mul_le_of_le_one_right (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hd))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx)))
  rw [putPayoff]
  by_cases hx0 : x ≤ 0
  · have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,add_sub_cancel] at hs
    have ht := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hx0) (sub_nonneg.mpr hx)
    nlinarith [le_max_left (1 - Real.exp x) 0]
  · linarith [Real.add_one_le_exp d, le_max_right (1 - Real.exp x) 0]

private theorem mode_far (hma : a ≤ m) (hx : Real.exp (R*t) ≤ x-d) :
    stationaryPutTail m d x ≤ mode a R d (Real.exp |a|) (x,t) := by
  have hy := (Real.exp_pos _).le.trans hx
  calc
    _ ≤ Real.exp (-a*(x-d)) :=
      (mul_le_of_le_one_left (Real.exp_pos _).le
        (show 1 - Real.exp d ≤ 1 by linarith [Real.exp_pos d])).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hma) hy))
    _ = Real.exp (R*t) * Real.exp (-a*(x-d) - R*t) := by
      rw [← Real.exp_add,add_sub_cancel]
    _ ≤ mode a R d (Real.exp |a|) (x,t) :=
      mul_le_mul_of_nonneg_right (hx.trans (le_mul_of_one_le_left hy
        (Real.one_le_exp_iff.mpr (abs_nonneg a)))) (Real.exp_pos _).le

theorem mode_lower (hk : 0 < k) (hm : 0 < m) (hd : d ≤ 0) (hma : a ≤ m)
    (he : k+(k-h-1)*m-m^2=0) (ha : k-h-1=2*a) (hr : R=k+a^2)
    (hx : d ≤ x) (ht : 0 < t) :
    stationaryPutTail m d x - mode a R d (Real.exp |a|) (x,t) ≤
      canonicalPrice k h x t.toNNReal := by
  let L := max x (d + Real.exp (R*t))
  let F : ℝ × ℝ → ℝ := fun z => stationaryPutTail m d z.1 - mode a R d (Real.exp |a|) z
  have hs : ContDiff ℝ 3 F := by unfold F stationaryPutTail mode; fun_prop
  have h0 (y : ℝ) (hy : y ∈ Icc d L) :
      F (y,0) ≤ canonicalPrice k h y (Real.toNNReal 0) := by
    apply le_trans _ (canonicalPrice_bounds hk.le _ (Real.toNNReal 0)).1
    unfold F
    by_cases hb : 1 ≤ y-d
    · exact (sub_nonpos.mpr (mode_far hma (by simpa using hb))).trans (le_max_right _ _)
    have hpos := sub_nonneg.mpr hy.1
    have hc : a*(y-d) ≤ |a| :=
      (mul_le_mul_of_nonneg_right (le_abs_self a) hpos).trans
        (mul_le_of_le_one_right (abs_nonneg a) (le_of_not_ge hb))
    have he' : y-d ≤ mode a R d (Real.exp |a|) (y,0) := by
      simp only [mode, mul_zero, sub_zero, mul_right_comm (Real.exp |a|) (y-d), ← Real.exp_add]
      exact le_mul_of_one_le_left hpos (Real.one_le_exp_iff.mpr (by linarith))
    linarith only [he',intrinsic_gap hm hd hy.1]
  have hleft (s : ℝ) (_ : s ∈ Icc 0 t) : F (d,s) ≤ canonicalPrice k h d s.toNNReal := by
    apply le_trans _ (canonicalPrice_bounds hk.le _ s.toNNReal).1
    simp only [F,mode,sub_self,mul_zero,zero_mul,sub_zero,stationaryPutTail_at_join]
    exact le_max_left _ _
  have hright (s : ℝ) (hs : s ∈ Icc 0 t) : F (L,s) ≤ canonicalPrice k h L s.toNNReal := by
    have hR : 0 ≤ R := by rw [hr]; positivity
    have hL : Real.exp (R*s) ≤ L-d :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hR)).trans
        (le_sub_iff_add_le'.mpr (le_max_right _ _))
    exact (sub_nonpos.mpr (mode_far hma hL)).trans
      ((le_max_right _ _).trans (canonicalPrice_bounds hk.le _ s.toNNReal).1)
  exact smooth_lower_on_cylinder hk.le ht le_rfl hs.continuous.continuousOn hs.contDiffOn
    (fun z _ => (mode_pricing he ha hr d (Real.exp |a|) z).le) h0 hleft hright (x,t)
      ⟨⟨hx,le_max_left _ _⟩,ht.le,le_rfl⟩

theorem speed_sq (hk : 0 < k) (h : ℝ) :
    speed k h ^ 2 = k + ((k-h-1)/2)^2 := by
  rw [speed_eq_sqrt, div_pow,Real.sq_sqrt (by positivity)]
  ring

/-- For `0 < k`, `0 ≤ h` and `t > 0`, the gap between the canonical log-boundary and the
perpetual log level is at most an explicit constant times `exp (-(speed k h ^ 2) t)`. -/
theorem log_gap_bound (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    let a := (k-h-1)/2
    let s := floorBoundary k h
    ‖logGap k h t‖ ≤ (4 * (Real.exp |a| * Real.exp (|a| * (-Real.log s))) / s) *
      Real.exp (-(speed k h ^ 2)*t) := by
  have remove_gap {s C y : ℝ} (hs : 0 < s) (hC : 0 < C) (hy : 0 ≤ y)
      (he : s*y^2 / 4 ≤ C*y) : y ≤ 4*C/s := by
    rw [le_div_iff₀ hs]
    rcases hy.eq_or_lt with hy|hy
    · rw [← hy, zero_mul]; positivity
    apply le_of_mul_le_mul_right _ hy
    nlinarith only [he]
  intro a s
  let d := Real.log s
  let x := canonicalLogBoundary k h t
  let R := speed k h ^ 2
  have hs : 0 < s := floor_pos hk h
  have hd : Real.exp d = s := Real.exp_log hs
  have hf := stock_floor hk hh ht
  have hex : Real.exp x = canonicalStockBoundary k h t := Real.exp_log (hs.trans_le hf)
  have hx : d ≤ x := Real.log_le_log hs hf
  have hx' : x ≤ 0 := by
    have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
      (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal t ht.le] at hlt
    exact Real.exp_le_one_iff.mp (hex.le.trans hlt.le)
  have ha : a ≤ perpetualExponent k h := by
    rw [perpetualExponent_eq_speed_add]
    exact le_add_of_nonneg_left (speed_pos hk h).le
  have hl := mode_lower hk (perpetualExponent_pos (h := h) hk) (hx.trans hx') ha
    (perpetualExponent_quadratic (h := h) hk.le)
    (by unfold a; ring) (speed_sq hk h) hx ht
  have hiff := canonicalPrice_contact_iff (h := h) hk.le x (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hiff
  have hc := hiff.mpr hex.le
  rw [putPayoff, max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx'))] at hc
  have hquad := tail_gap (d := d) ((perpetualExponent_pos (h := h) hk)) hd hx
  rw [hd] at hquad
  have hi : s*(x-d)^2 / 4 ≤ mode a R d (Real.exp |a|) (x,t) := by
    unfold R
    linarith only [hquad,hl,hc]
  have hmul : -a*(x-d) ≤ |a| * (-d) :=
    mul_le_mul (neg_le_abs a) (by linarith) (sub_nonneg.mpr hx) (abs_nonneg a)
  let C := Real.exp |a| * Real.exp (|a| * (-d)) * Real.exp (-R*t)
  have hmo : mode a R d (Real.exp |a|) (x,t) ≤ C * (x-d) := by
    unfold mode C
    dsimp only
    rw [mul_right_comm (Real.exp |a|) (x-d),
      mul_assoc (Real.exp |a|) (Real.exp (|a| * (-d))) (Real.exp (-R*t)),
      ← Real.exp_add (|a| * (-d)) (-R*t)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le)
      (sub_nonneg.mpr hx)
  have hfin := remove_gap hs (show 0 < C by unfold C; positivity) (sub_nonneg.mpr hx)
    (hi.trans hmo)
  change ‖(x : ℂ) - (d : ℂ)‖ ≤
    4 * (Real.exp |a| * Real.exp (|a| * (-d))) / s * Real.exp (-R*t)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)]
  exact hfin.trans_eq (by unfold C; ring)

theorem log_gap_decay (hk : 0 < k) (hh : 0 ≤ h) :
    logGap k h =O[atTop] (fun t : ℝ => Real.exp (-(speed k h ^ 2)*t)) := by
  refine Asymptotics.IsBigO.of_bound (4 * (Real.exp |(k-h-1)/2| *
    Real.exp (|(k-h-1)/2| * (-Real.log (floorBoundary k h)))) / floorBoundary k h) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact log_gap_bound hk hh ht

end MathFin.BlackScholes.AmericanPut.Hyper
