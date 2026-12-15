/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Maturity
public import MathFin.Models.BlackScholes.American.Stopping.Smoothness.TemporalModulus
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.ContinuationSlice

/-!
# Spatial smooth fit for every nonnegative dividend

The perpetual lower bound makes the log exercise level finite at every
positive maturity. Time monotonicity of the price transfers contact to
shorter horizons. These two facts suffice to run the stopped-slope
argument without any ordering of the two rates.

All statements assume `k > 0`, `h ≥ 0` and a positive maturity `t`.

## Main results

* `weak_exp_boundary`, `weak_log_neg`: `exp (canonicalLogBoundary k h t)` is the stock boundary,
  and the log boundary is negative.
* `weak_contact`: `canonicalPrice k h x t = putPayoff x` iff `x ≤ canonicalLogBoundary k h t`.
* `weak_exercise_value`, `weak_premium_zero`: on the exercise region the price is `1 - exp x`,
  and the intrinsic premium vanishes at the boundary.
* `weak_smooth_fit`: `x ↦ canonicalPrice k h x t` has derivative
  `-exp (canonicalLogBoundary k h t)` at the log boundary.
* `weak_deriv_exercise`, `weak_differentiable`: the price has derivative `-exp x` at each `x` in
  the exercise region, and is differentiable in `x` everywhere.
* `weak_premium_deriv`, `weak_gradient_zero`: the `x`-derivative of the intrinsic premium is the
  price derivative plus `exp x`, and it vanishes at the boundary.
* `weak_continuation_slope`: for `x` above the log boundary, the `x`-derivative of the price is
  strictly greater than `-exp x`.
* `weak_gradient_joint`, `weak_gradient_cont`: the `x`-derivative of the intrinsic premium is
  jointly continuous in `(x, t)` and continuous in `x`.
* `weak_gradient_bounds`: that derivative lies in `[0, exp x]`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, smooth fit, exercise boundary, intrinsic premium, stopped slope, MSC 60G40,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Stopping Boundary MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

variable {k h t x : ℝ}

theorem weak_exp_boundary (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    Real.exp (canonicalLogBoundary k h t) = canonicalStockBoundary k h t :=
  Real.exp_log ((floor_pos hk h).trans_le (stock_floor hk hh ht))

theorem weak_log_neg (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    canonicalLogBoundary k h t < 0 := by
  have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
    (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hlt
  exact Real.log_neg ((floor_pos hk h).trans_le (stock_floor hk hh ht)) hlt

theorem weak_contact (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    canonicalPrice k h x t.toNNReal = putPayoff x ↔ x ≤ canonicalLogBoundary k h t := by
  have hiff := canonicalPrice_contact_iff (k := k) (h := h) hk.le x
    (T := t.toNNReal) (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hiff
  rw [hiff, ← weak_exp_boundary hk hh ht, Real.exp_le_exp]

theorem weak_exercise_value (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    (hx : x ≤ canonicalLogBoundary k h t) :
    canonicalPrice k h x t.toNNReal = 1 - Real.exp x :=
  ((weak_contact hk hh ht).mpr hx).trans
    (putPayoff_of_nonpos (hx.trans (weak_log_neg hk hh ht).le))

theorem weak_premium_zero (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    canonicalIntrinsicPremium k h (canonicalLogBoundary k h t) t = 0 := by
  rw [canonicalIntrinsicPremium,weak_exercise_value hk hh ht le_rfl,sub_self]

private theorem weak_downcrossing (hk : 0 < k) (hh : 0 ≤ h)
    (y : ℝ) {T s : ℝ≥0} (hs : s < T) (w : ℝ≥0 → ℝ)
    (hcross : y+(k-h-1)*(s : ℝ)+Real.sqrt 2*brownian s w ≤ canonicalLogBoundary k h T) :
    brownianUsualCanonicalContactTime (h := h) hk.le y T w ≤ s := by
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  by_contra! hτ
  have hcont := canonicalContactRule_continuation_before (h := h) hk.le
    brownianUsual_adapted continuous_brownian y T w
    (show s < (canonicalContactRule (h := h) hk.le brownianUsual_adapted
      continuous_brownian y T).time w from hτ)
  have hsR : (s : ℝ) < T := hs
  have ht : 0 < (T : ℝ) := s.coe_nonneg.trans_lt hsR
  have he := (weak_contact hk hh ht).mpr hcross
  exact hcont.2.not_ge
    ((canonicalPrice_monotone_time hk.le _
      (Real.toNNReal_mono (sub_le_self _ s.coe_nonneg))).trans_eq he)

private theorem weak_germ_limit {k h : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) {T : ℝ≥0} (hT : 0 < T)
    {ω : ℝ≥0 → ℝ} (hω : ω ∈ brownianNegativeGerm) :
    Tendsto (fun x => brownianUsualCanonicalContactTime (h := h) hk.le x T ω)
      (𝓝 (canonicalLogBoundary k h (T : ℝ))) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_of_ge (bot_le : (0 : ℝ≥0) ≤ a) ha).elim
  · intro δ hδ
    obtain ⟨s,_hs0,hs,hneg⟩ := brownian_downward_excursion_of_germ hω (k-h-1) (Real.sqrt 2)
      (Real.sqrt_pos.mpr (by norm_num)) (lt_min hδ hT)
    have hsδ : s < δ := hs.trans_le (min_le_left _ _)
    have hsT : s < T := hs.trans_le (min_le_right _ _)
    have hnear : canonicalLogBoundary k h (T : ℝ) <
        canonicalLogBoundary k h (T : ℝ)-((k-h-1)*(s : ℝ)+Real.sqrt 2*brownian s ω) := by
      linarith
    filter_upwards [Iio_mem_nhds hnear] with x hx
    change x < canonicalLogBoundary k h (T : ℝ)-
      ((k-h-1)*(s : ℝ)+Real.sqrt 2*brownian s ω) at hx
    exact (weak_downcrossing hk hh x hsT ω (by linarith)).trans_lt hsδ

private theorem weak_rule_limit {k h : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ ω ∂completedMeasure gaussianLimit,
      Tendsto (fun x => brownianUsualCanonicalContactTime (h := h) hk.le x T ω)
        (𝓝 (canonicalLogBoundary k h (T : ℝ))) (𝓝 0) := by
  have hg : ∀ᵐ ω ∂completedMeasure gaussianLimit, ω ∈ brownianNegativeGerm :=
    brownianNegativeGerm_ae
  filter_upwards [hg] with ω hω
  exact weak_germ_limit hk hh hT hω

private theorem weak_stopped_slope_limit {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ ω ∂completedMeasure gaussianLimit,
      Tendsto (fun x => canonicalContactSlope (h := h) hk.le
          (canonicalLogBoundary k h (T : ℝ)) x T ω)
        (𝓝[>] (canonicalLogBoundary k h (T : ℝ)))
        (𝓝 (-Real.exp (canonicalLogBoundary k h (T : ℝ)))) := by
  have hz : ∀ᵐ ω ∂completedMeasure gaussianLimit, brownian 0 ω = 0 :=
    isBrownianReal_brownian.eval_zero_ae_eq_zero
  filter_upwards [weak_rule_limit hk hh hT,hz] with ω hτ hω
  have ht : Tendsto (fun x => (brownianUsualCanonicalContactTime (h := h) hk.le x T ω : ℝ))
      (𝓝 (canonicalLogBoundary k h (T : ℝ))) (𝓝 0) := by
    simpa only [Function.comp_def,NNReal.coe_zero] using (NNReal.continuous_coe.tendsto 0).comp hτ
  have hw : Tendsto (fun x => brownian (brownianUsualCanonicalContactTime (h := h) hk.le x T ω) ω)
      (𝓝 (canonicalLogBoundary k h (T : ℝ))) (𝓝 0) := by
    simpa only [Function.comp_def,hω] using ((continuous_brownian ω).tendsto 0).comp hτ
  have hD := (ht.const_mul (k-h-1)).add (hw.const_mul (Real.sqrt 2))
  simp only [mul_zero,add_zero] at hD
  exact discountedPutSlope_tendsto (weak_log_neg hk hh (by exact_mod_cast hT)) ht hD

private theorem weak_stopped_integral_limit {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun x => ∫ ω, canonicalContactSlope (h := h) hk.le
      (canonicalLogBoundary k h (T : ℝ)) x T ω ∂completedMeasure gaussianLimit)
      (𝓝[>] (canonicalLogBoundary k h (T : ℝ)))
      (𝓝 (-Real.exp (canonicalLogBoundary k h (T : ℝ)))) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ : (ℝ≥0 → ℝ) => (1 : ℝ))
    (Eventually.of_forall (fun x => (canonicalContactSlope_measurable (h := h) hk.le
      (canonicalLogBoundary k h (T : ℝ)) x T).aestronglyMeasurable))
    (Eventually.of_forall (fun x => Eventually.of_forall
      (canonicalContactSlope_bound (h := h) hk.le (canonicalLogBoundary k h (T : ℝ)) x T)))
    (integrable_const 1) (weak_stopped_slope_limit hk hh hT)
  simpa only [integral_const,probReal_univ,one_smul] using hi

private theorem weak_payoff_slope {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    {t x : ℝ} (ht : 0 < t) (hx : canonicalLogBoundary k h t < x) :
    slope putPayoff (canonicalLogBoundary k h t) x ≤
      slope (fun y => canonicalPrice k h y t.toNNReal) (canonicalLogBoundary k h t) x := by
  have he := (weak_contact hk hh ht).mpr
    (le_rfl : canonicalLogBoundary k h t ≤ canonicalLogBoundary k h t)
  simp only [slope,vsub_eq_sub,smul_eq_mul,← div_eq_inv_mul,he]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (canonicalPrice_bounds hk.le x t.toNNReal).1 _) (sub_pos.mpr hx).le

private theorem weak_right_slope {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (slope (fun y => canonicalPrice k h y T) (canonicalLogBoundary k h (T : ℝ)))
      (𝓝[>] (canonicalLogBoundary k h (T : ℝ)))
      (𝓝 (-Real.exp (canonicalLogBoundary k h (T : ℝ)))) := by
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hlo := (putPayoff_hasDerivAt_neg (weak_log_neg hk hh hTR)).tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE (canonicalLogBoundary k h (T : ℝ)))
  have hhi := weak_stopped_integral_limit hk hh hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hpay := weak_payoff_slope hk hh hTR hx
    rwa [Real.toNNReal_coe (r := T)] at hpay
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact canonicalPrice_slope_le_contactSlope hk.le
      (show canonicalLogBoundary k h (T : ℝ) < x from hx) T

private theorem weak_right_fit {k h t : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (ht : 0 < t) :
    HasDerivWithinAt (fun x => canonicalPrice k h x t.toNNReal)
      (-Real.exp (canonicalLogBoundary k h t))
      (Ici (canonicalLogBoundary k h t)) (canonicalLogBoundary k h t) := by
  have hs := weak_right_slope hk hh (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hs
  exact ((hasDerivWithinAt_iff_tendsto_slope' (by simp : canonicalLogBoundary k h t ∉
    Ioi (canonicalLogBoundary k h t))).mpr hs).Ici_of_Ioi

/-- Both one-sided derivatives exist and agree with the intrinsic derivative. -/
theorem weak_smooth_fit {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) :
    HasDerivAt (fun x => canonicalPrice k h x t.toNNReal)
      (-Real.exp (canonicalLogBoundary k h t)) (canonicalLogBoundary k h t) := by
  let b := canonicalLogBoundary k h t
  have he : HasDerivAt (fun x : ℝ => 1-Real.exp x) (-Real.exp b) b := by
    exact (Real.hasDerivAt_exp b).const_sub 1
  have hl : HasDerivWithinAt (fun x => canonicalPrice k h x t.toNNReal) (-Real.exp b) (Iic b) b :=
    he.hasDerivWithinAt.congr_of_mem
      (fun x hx => weak_exercise_value hk hh ht hx) (by simp)
  have hu := hl.union (weak_right_fit hk hh ht)
  rw [Iic_union_Ici] at hu
  exact hu.hasDerivAt (by simp)

theorem weak_deriv_exercise {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t)
    (hx : x ≤ canonicalLogBoundary k h t) :
    HasDerivAt (fun y => canonicalPrice k h y t.toNNReal) (-Real.exp x) x := by
  rcases hx.eq_or_lt with he | hx
  · rw [he]
    exact weak_smooth_fit hk hh ht
  · have he : HasDerivAt (fun y : ℝ => 1-Real.exp y) (-Real.exp x) x := by
      exact (Real.hasDerivAt_exp x).const_sub 1
    apply he.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact weak_exercise_value hk hh ht (le_of_lt hy)

theorem weak_differentiable {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (fun y => canonicalPrice k h y t.toNNReal) x := by
  rcases le_or_gt x (canonicalLogBoundary k h t) with hx | hx
  · exact (weak_deriv_exercise hk hh ht hx).differentiableAt
  · apply canonicalPrice_differentiableAt_continuation hk.le ht
    rw [← weak_exp_boundary hk hh ht]
    exact Real.exp_lt_exp.mpr hx

private theorem weak_stock_differentiable {k h S t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) (hS : 0 < S) :
    DifferentiableAt ℝ (fun R => canonicalStockPrice k h R t) S := by
  have hc := (weak_differentiable hk hh ht (Real.log S)).hasDerivAt.comp S
    (Real.hasDerivAt_log hS.ne')
  apply (hc.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioi_mem_nhds hS] with R hR
  exact canonicalStockPrice_eq_log k h t hR

private theorem weak_stock_gradient {k h S t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) (hS : 0 < S) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun R => canonicalStockPrice k h R z.2) z.1) (S,t) :=
  continuousAt_deriv_convex_slices
    (fun t _ => canonicalStockPrice_convexOn hk.le t)
    (fun _ _ hS ht => weak_stock_differentiable hk hh ht hS)
    (fun _ _ hS _ => canonicalStockPrice_continuousAt hk.le hS) hS ht

private theorem weak_stock_chain {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) :
    deriv (fun y => canonicalPrice k h y t.toNNReal) x =
      deriv (fun S => canonicalStockPrice k h S t) (Real.exp x)*Real.exp x :=
  ((weak_stock_differentiable hk hh ht (Real.exp_pos x)).hasDerivAt.comp x
    (Real.hasDerivAt_exp x)).deriv

private theorem weak_price_gradient {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun y => canonicalPrice k h y z.2.toNNReal) z.1) (x,t)
    := by
  have hm : ContinuousAt (fun z : ℝ × ℝ => (Real.exp z.1,z.2)) (x,t) := by fun_prop
  have hg := (weak_stock_gradient hk hh ht (Real.exp_pos x)).comp
    (f := fun z : ℝ × ℝ => (Real.exp z.1,z.2)) hm
  have he : ContinuousAt (fun z : ℝ × ℝ => Real.exp z.1) (x,t) := by fun_prop
  apply (hg.mul he).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
  exact weak_stock_chain hk hh hz

theorem weak_premium_deriv {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) :
    deriv (fun y => canonicalIntrinsicPremium k h y t) x =
      deriv (fun y => canonicalPrice k h y t.toNNReal) x + Real.exp x := by
  unfold canonicalIntrinsicPremium
  rw [deriv_fun_sub (weak_differentiable hk hh ht x)
    ((Real.hasDerivAt_exp x).const_sub 1).differentiableAt]
  simp only [deriv_const_sub',Real.deriv_exp,sub_neg_eq_add]

/-- Convexity in stock gives joint continuity across contact. -/
theorem weak_gradient_joint {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun y => canonicalIntrinsicPremium k h y z.2) z.1)
      (x,t) := by
  have he : ContinuousAt (fun z : ℝ × ℝ => Real.exp z.1) (x,t) := by fun_prop
  apply ((weak_price_gradient hk hh ht).add he).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
  exact weak_premium_deriv hk hh hz

theorem weak_gradient_zero {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t) :
    deriv (fun y => canonicalIntrinsicPremium k h y t) (canonicalLogBoundary k h t) = 0 := by
  rw [weak_premium_deriv hk hh ht,
    (weak_smooth_fit hk hh ht).deriv,neg_add_cancel]

theorem weak_continuation_slope {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t < x) :
    -Real.exp x < deriv (fun y => canonicalPrice k h y t.toNNReal) x := by
  let B := canonicalStockBoundary k h t
  have hB : 0 < B := (floor_pos hk h).trans_le (stock_floor hk hh ht)
  have hBS : B < Real.exp x := by
    dsimp only [B]
    rw [← weak_exp_boundary hk hh ht]
    exact Real.exp_lt_exp.mpr hx
  have hcontact : canonicalStockPrice k h B t = 1-B := by
    dsimp only [B]
    rw [← weak_exp_boundary hk hh ht,canonicalStockPrice_exp,
      weak_exercise_value hk hh ht le_rfl]
  have hstrict : 1-Real.exp x < canonicalStockPrice k h (Real.exp x) t := by
    have hiff := canonicalPrice_strict_continuation_iff (k := k) (h := h) hk.le x
      (T := t.toNNReal) (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal t ht.le] at hiff
    exact (le_max_left _ _).trans_lt (hiff.mpr hBS)
  have hsec := (canonicalStockPrice_convexOn (h := h) hk.le t).slope_le_deriv hB.le
    (Real.exp_pos x).le hBS (weak_stock_differentiable hk hh ht (Real.exp_pos x))
  have hsecpos : -1 < slope (fun S => canonicalStockPrice k h S t) B (Real.exp x) := by
    simp only [slope,vsub_eq_sub,smul_eq_mul,← div_eq_inv_mul,hcontact]
    apply (lt_div_iff₀ (sub_pos.mpr hBS)).mpr
    linarith
  rw [weak_stock_chain hk hh ht]
  have he := mul_lt_mul_of_pos_right (hsecpos.trans_le hsec) (Real.exp_pos x)
  simpa only [neg_one_mul] using he

theorem weak_gradient_cont (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    Continuous (deriv (fun y => canonicalIntrinsicPremium k h y t)) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  exact (weak_gradient_joint (x := y) hk hh ht).comp
    (f := fun z => (z,t)) (continuousAt_id.prodMk_nhds continuousAt_const)

theorem weak_gradient_bounds (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    0 ≤ deriv (fun y => canonicalIntrinsicPremium k h y t) x ∧
      deriv (fun y => canonicalIntrinsicPremium k h y t) x ≤ Real.exp x := by
  rw [weak_premium_deriv hk hh ht]
  refine ⟨?_,add_le_of_nonpos_left (canonicalPrice_antitone_spatial hk.le t).deriv_nonpos⟩
  rcases le_or_gt x (canonicalLogBoundary k h t) with hx | hx
  · rw [(weak_deriv_exercise hk hh ht hx).deriv,neg_add_cancel]
  · linarith only [weak_continuation_slope hk hh ht hx]

end MathFin.BlackScholes.AmericanPut.Hyper
