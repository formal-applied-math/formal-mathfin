/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.LateMaturity.HeatEnvelope

/-! # A global upper estimate at the sharp heat scale

For `k > 0`, `h ≥ 0` and every `t > 0`, the gap between the canonical log boundary and
`d = log (floorBoundary k h)` is at most an explicit constant times
`tailScale v t = exp (-v² t) (1 + t) ^ (-3/2)`, with `v = speed k h`. The proof bounds the
canonical price from below by the stationary put tail minus the envelope of `HeatEnvelope`.

## Main definitions

* `envelopeCoeff`: the amplitude `exp (m + 4 / (2 v²))` of the envelope.
* `upperCoeff`: the explicit constant of the upper bound.

## Main results

* `envelope_smooth`: the envelope is `C³` at every point with nonnegative time.
* `envelope_below`: for `m = v + a`, `t ≥ 0` and `x ≥ d`, the envelope dominates
  `(x - d) exp (m - m (x - d) - v² t - (3/2) log (1 + t))`.
* `price_envelope`: under the perpetual-put relations, the stationary put tail minus the envelope
  is at most the canonical price for `t > 0` and `x ≥ d`.
* `canonical_sharp_upper`: `canonicalLogBoundary k h t - d ≤ upperCoeff v a m d * tailScale v t`
  with `m = perpetualExponent k h` and `a = (k - h - 1) / 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, perpetual put, upper bound, supersolution, MSC 35K10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

open MathFin.BlackScholes.AmericanPut.Stopping

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Stopping Boundary Hyper Set
noncomputable section

/-- The envelope amplitude `exp (m + 4 / (v (2 v)))`. -/
def envelopeCoeff (v m : ℝ) := Real.exp (m + 4/(v*(2*v)))
/-- The explicit constant `4 envelopeCoeff v m e^{|a| (-d)} / e^d` in the upper bound for the
log-boundary gap. -/
def upperCoeff (v a m d : ℝ) :=
  4 * (envelopeCoeff v m * Real.exp (|a| * (-d))) / Real.exp d

variable {v a m d t x k h : ℝ}

theorem envelope_smooth (hv : 0 < v) {z : ℝ × ℝ} (hz : 0 ≤ z.2) (a d C : ℝ) :
    ContDiffAt ℝ 3 (envelope v a d C) z := by
  have ht := heatTime_pos hv hz
  have hn : heatTime v z.2 ^ 2 + (z.1-d)^2 ≠ 0 := by positivity
  have h1 : 1+z.2 ≠ 0 := by positivity
  have h2 : v*heatTime v z.2 ≠ 0 := by positivity
  have hc : ContDiff ℝ 3 (heatTime v) := by unfold heatTime; fun_prop
  unfold envelope envelopePhase heatRadius
  fun_prop (disch := first | exact hn | exact h1 | exact h2 | positivity)

theorem envelope_below (hv : 0 < v) (hm : m=v+a) (ht : 0 ≤ t) (hx : d ≤ x) :
    (x-d)*Real.exp (m - m*(x-d) - v^2*t - 3/2*Real.log (1+t)) ≤
      envelope v a d (envelopeCoeff v m) (x,t) := by
  let u := heatTime v t
  have hu : 0 < u := heatTime_pos hv ht
  have h2 : 2*v ≤ u := by unfold u heatTime; nlinarith
  have hr : heatRadius u (x-d) ≤ u+(x-d) := by
    have hq := heatRadius_sq u (x-d)
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hx)]
  have h3 : 4/(v*u) ≤ 4/(v*(2*v)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  unfold envelope envelopeCoeff
  dsimp only
  rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sub_nonneg.mpr hx)
  change _ ≤ m + 4/(v*(2*v)) + (-a*(x-d) - v^2*t - 3/2*Real.log (1+t) -
    4/(v*u) - v*(heatRadius u (x-d) - u))
  rw [hm]
  linarith [mul_le_mul_of_nonneg_left hr hv.le]

private theorem far_price (hv : 0 < v) (hm : m=v+a) (hp : 0 < m)
    (ht : 0 ≤ t) (hx : Real.exp (v^2*t + 3/2*Real.log (1+t)) ≤ x-d) :
    stationaryPutTail m d x ≤ envelope v a d (envelopeCoeff v m) (x,t) := by
  have hy := (Real.exp_pos _).le.trans hx
  refine le_trans ?_ (envelope_below hv hm ht (sub_nonneg.mp hy))
  calc
    _ ≤ Real.exp (-m*(x-d)) :=
      mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [Real.exp_pos d])
    _ ≤ Real.exp (v^2*t+3/2*Real.log (1+t)) *
          Real.exp (m-m*(x-d)-v^2*t-3/2*Real.log (1+t)) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

theorem price_envelope (hk : 0 < k) (hv : 0 < v) (hp : 0 < m)
    (hm : m=v+a) (hd : d < 0) (hb : k+(k-h-1)*m-m^2=0)
    (ha : k-h-1=2*a) (he : v^2=k+a^2) (ht : 0 < t) (hx : d ≤ x) :
    stationaryPutTail m d x - envelope v a d (envelopeCoeff v m) (x,t) ≤
      canonicalPrice k h x t.toNNReal := by
  let C := envelopeCoeff v m
  let E := envelope v a d C
  let P := fun z : ℝ × ℝ => stationaryPutTail m d z.1
  let R := max x (d+Real.exp (v^2*t + 3/2*Real.log (1+t)))
  let F := fun z => P z + (-E z)
  have hP : ContDiff ℝ 3 P := by unfold P stationaryPutTail; fun_prop
  have hE (z : ℝ × ℝ) (hz : 0 ≤ z.2) : ContDiffAt ℝ 3 E z := envelope_smooth hv hz _ _ _
  have hF (z : ℝ × ℝ) (hz : 0 ≤ z.2) : ContDiffAt ℝ 3 F z :=
    hP.contDiffAt.add (hE z hz).neg
  have ho (z : ℝ × ℝ) (hz : z ∈ Ioo d R ×ˢ Ioo 0 t) : pricingOperator k h F z ≤ 0 := by
    have h1 : ContDiffAt ℝ 2 P z := hP.contDiffAt.of_le (by norm_num)
    have h2 : ContDiffAt ℝ 2 (fun w => -E w) z := (hE z hz.2.1.le).neg.of_le (by norm_num)
    unfold F
    rw [pricingOperator_add h1 h2,pricingOperator_neg]
    unfold P
    rw [stationaryPutTail_pricingOperator,hb,zero_mul,zero_add]
    exact neg_nonpos.mpr (envelope_pricing hv hz.2.1.le (Real.exp_pos _) ha he hz.1.1.le)
  have h0 (y : ℝ) (hy : y ∈ Icc d R) : F (y,0) ≤ canonicalPrice k h y (Real.toNNReal 0) := by
    change stationaryPutTail m d y + -E (y,0) ≤ _
    rw [← sub_eq_add_neg]
    refine le_trans ?_ (canonicalPrice_bounds hk.le y (Real.toNNReal 0)).1
    by_cases hfar : 1 ≤ y-d
    · exact (sub_nonpos.mpr (far_price hv hm hp le_rfl (by simpa using hfar))).trans
        (le_max_right _ _)
    have hl : y-d ≤ E (y,0) := by
      apply le_trans _ (envelope_below hv hm le_rfl hy.1)
      apply le_mul_of_one_le_right (sub_nonneg.mpr hy.1)
      rw [Real.one_le_exp_iff]
      simp only [add_zero,Real.log_one,mul_zero,sub_zero]
      nlinarith
    linarith [intrinsic_gap hp hd.le hy.1]
  have hleft (s : ℝ) (_ : s ∈ Icc 0 t) : F (d,s) ≤ canonicalPrice k h d s.toNNReal := by
    refine le_trans ?_ (canonicalPrice_bounds hk.le d s.toNNReal).1
    simp only [F,P,E,envelope, sub_self,mul_zero,zero_mul,neg_zero,add_zero,
      stationaryPutTail_at_join]
    exact le_max_left _ _
  have hright (s : ℝ) (hs : s ∈ Icc 0 t) : F (R,s) ≤ canonicalPrice k h R s.toNNReal := by
    have hr : Real.exp (v^2*s+3/2*Real.log (1+s)) ≤ R-d := by
      apply le_trans _ (le_sub_iff_add_le'.mpr (le_max_right _ _))
      apply Real.exp_le_exp.mpr
      have hlog := Real.log_le_log (show 0 < 1+s by linarith [hs.1])
        (show 1+s ≤ 1+t by linarith [hs.2])
      linarith [mul_le_mul_of_nonneg_left hs.2 (sq_nonneg v)]
    change stationaryPutTail m d R + -E (R,s) ≤ _
    rw [← sub_eq_add_neg]
    exact (sub_nonpos.mpr (far_price hv hm hp hs.1 hr)).trans
      ((le_max_right _ _).trans (canonicalPrice_bounds hk.le R s.toNNReal).1)
  exact smooth_lower_on_cylinder hk.le ht le_rfl
    (fun z hz => (hF z hz.2.1).continuousAt.continuousWithinAt)
    (fun z hz => (hF z hz.2.1.le).contDiffWithinAt) ho h0 hleft hright (x,t)
    ⟨⟨hx,le_max_left _ _⟩,ht.le,le_rfl⟩

/-- The actual exercise gap is bounded above at the heat scale, uniformly
in positive time, with no differentiated free boundary assumptions. -/
theorem canonical_sharp_upper (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    let v := speed k h
    let m := perpetualExponent k h
    let a := (k-h-1)/2
    let d := Real.log (floorBoundary k h)
    canonicalLogBoundary k h t - d ≤ upperCoeff v a m d * tailScale v t := by
  intro v m a d
  let x := canonicalLogBoundary k h t
  have hv : 0 < v := speed_pos hk h
  have hm : 0 < m := (perpetualExponent_pos (h := h) hk)
  have hd : d < 0 := floor_log_neg hk h
  have he : Real.exp d = m/(1+m) := Real.exp_log (floor_pos hk h)
  have hx : d < x := log_floor_strict hk hh ht
  have hex : Real.exp x = canonicalStockBoundary k h t :=
    Real.exp_log ((floor_pos hk h).trans (stock_floor_strict hk hh ht))
  have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
    (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hlt
  have hx0 := Real.exp_lt_one_iff.mp (hex.trans_lt hlt)
  have hiff := canonicalPrice_contact_iff (k := k) (h := h) hk.le x
    (T := t.toNNReal) (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hiff
  have hc := hiff.mpr hex.le
  rw [putPayoff,max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx0.le))] at hc
  have hlo := price_envelope hk hv hm (by simpa [m, v, a] using perpetualExponent_eq_speed_add k h)
    hd (perpetualExponent_quadratic (h := h) hk.le)
    (show k-h-1 = 2*a by unfold a; ring) (speed_sq hk h) ht hx.le
  have hq := tail_gap hm he hx.le
  have hest : Real.exp d * (x-d)^2 / 4 ≤ envelope v a d (envelopeCoeff v m) (x,t) := by
    linarith only [hq,hlo,hc]
  have hu := heatTime_pos hv ht.le
  have hu' := heatRadius_ge (heatTime v t) (x-d)
  have ha : -a*(x-d) ≤ |a| * (-d) :=
    mul_le_mul (neg_le_abs a) (by linarith) (sub_nonneg.mpr hx.le) (abs_nonneg a)
  have hphi : envelopePhase v a (x-d) t ≤ |a| * (-d) + (-(v^2)*t-3/2*Real.log (1+t)) := by
    unfold envelopePhase
    dsimp only
    linarith [mul_le_mul_of_nonneg_left hu' hv.le,show 0 < 4/(v*heatTime v t) by positivity]
  have hupp : envelope v a d (envelopeCoeff v m) (x,t) ≤
      envelopeCoeff v m * (x-d) * (Real.exp (|a| * (-d)) * tailScale v t) := by
    unfold tailScale
    rw [← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphi)
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hx.le))
  have h := hest.trans hupp
  change x - d ≤ _
  unfold upperCoeff
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos d)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  linarith only [h]

end
end MathFin.BlackScholes.AmericanPut.Geometry
