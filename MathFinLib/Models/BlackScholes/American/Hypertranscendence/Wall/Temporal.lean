/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.TemporalLipschitz
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakContact

/-! # Price increments with unrestricted nonnegative dividends

The dilation argument from `Stopping.ActualPremiumDilation` through
`Stopping.ActualTemporalTraceBound` only uses the rate ordering through
spatial properties at contact. Here we use the unrestricted smooth fit
and strict continuation slope of `Hyper.WeakContact` in those steps.

## Main results

* `price_temporal`: for `k > 0`, `h ≥ 0`, `a > 0` and `X ≤ R`, there is `M > 0` with
  `|canonicalPrice k h x v.toNNReal - canonicalPrice k h x s.toNNReal| ≤ M |v - s|`
  for `x ∈ [X, R]` and `s, v ∈ [a, U]`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, Lipschitz in maturity, dilation argument, smooth fit, MSC 35R35, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall

open Set Filter Stopping Boundary
open scoped Topology ContDiff

private theorem in_continuation {k h x t : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (ht : 0 < t) (hx : canonicalLogBoundary k h t < x) :
    (x,t) ∈ canonicalContinuationRegion k h := by
  refine ⟨ht, (canonicalPrice_strict_continuation_iff hk.le x ht).mpr ?_⟩
  rw [← weak_exp_boundary hk hh ht]
  exact Real.exp_lt_exp.mpr hx

private theorem premium_zero {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t)
    (hx : x ≤ canonicalLogBoundary k h t) : canonicalIntrinsicPremium k h x t = 0 := by
  simp only [canonicalIntrinsicPremium, weak_exercise_value hk hh ht hx, sub_self]

private theorem premium_grad_zero {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t)
    (hx : x ≤ canonicalLogBoundary k h t) :
    deriv (fun y => canonicalIntrinsicPremium k h y t) x = 0 := by
  rw [weak_premium_deriv hk hh ht,
    (weak_deriv_exercise hk hh ht hx).deriv]
  ring

private theorem premium_grad_pos {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t < x) :
    0 < deriv (fun y => canonicalIntrinsicPremium k h y t) x := by
  rw [weak_premium_deriv hk hh ht]
  linarith [weak_continuation_slope hk hh ht hx]

private theorem dilation_deriv {k h ρ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hρ : 0 < ρ) (ht : 0 < t) :
    deriv (fun y => canonicalPremiumDilation k h ρ y t) x =
      ρ*deriv (fun y => canonicalIntrinsicPremium k h y (ρ^2*t)) (ρ*x)-
        deriv (fun y => canonicalIntrinsicPremium k h y t) x := by
  have hd (y s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ
      (fun z => canonicalIntrinsicPremium k h z s) y :=
    (weak_differentiable hk hh (Real.toNNReal_pos.mpr hs) y).sub
      ((Real.hasDerivAt_exp y).const_sub 1).differentiableAt
  have hscaled := (hd (ρ*x) (ρ^2*t) (by positivity)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul ρ)
  dsimp only [Function.comp_def,id_eq] at hscaled
  unfold canonicalPremiumDilation
  rw [deriv_fun_sub hscaled.differentiableAt (hd x t ht),hscaled.deriv]
  ring

/-- If a nonnegative correction has nonpositive spatial derivative below
strike, a positive maximum of dilation minus correction is in continuation
at both of its price evaluation points. -/
private theorem dilation_max_continuation {k h ρ x t : ℝ}
    {E : ℝ → ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hρ : 0 < ρ) (ht : 0 < t) (hE : 0 ≤ E x) (hdE : DifferentiableAt ℝ E x)
    (hslope : x < 0 → deriv E x ≤ 0)
    (hm : IsLocalMax (fun y => canonicalPremiumDilation k h ρ y t-E y) x)
    (hpos : 0 < canonicalPremiumDilation k h ρ x t-E x) :
    canonicalLogBoundary k h t < x ∧ canonicalLogBoundary k h (ρ^2*t) < ρ*x := by
  have htρ : 0 < ρ^2*t := by positivity
  have hscaled : canonicalLogBoundary k h (ρ^2*t) < ρ*x := by
    by_contra! he
    have hz := premium_zero hk hh htρ he
    have hn := canonicalIntrinsicPremium_nonneg (h := h) hk.le x t
    unfold canonicalPremiumDilation at hpos
    rw [hz] at hpos
    linarith
  refine ⟨?_,hscaled⟩
  by_contra! he
  have hx : x < 0 := he.trans_lt (weak_log_neg hk hh ht)
  have hd (s : ℝ) (hs : 0 < s) (y : ℝ) : DifferentiableAt ℝ
      (fun z => canonicalIntrinsicPremium k h z s) y :=
    (weak_differentiable hk hh (Real.toNNReal_pos.mpr hs) y).sub
      ((Real.hasDerivAt_exp y).const_sub 1).differentiableAt
  have hW : DifferentiableAt ℝ (fun y => canonicalPremiumDilation k h ρ y t) x :=
    ((hd (ρ^2*t) htρ (ρ*x)).comp x (differentiableAt_id.const_mul ρ)).sub (hd t ht x)
  have hzero := hm.deriv_eq_zero
  rw [deriv_fun_sub hW hdE,dilation_deriv hk hh hρ ht,
    premium_grad_zero hk hh ht he] at hzero
  have hp := mul_pos hρ (premium_grad_pos hk hh htρ hscaled)
  linarith [hslope hx]

/-- Exact dilation source. The two terms with a minus sign and a factor `k`
are nonpositive for `ρ ≥ 1`; the remaining source is first order in `ρ-1`. -/
private theorem dilation_equation {k h ρ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hρ : 0 < ρ) (ht : 0 < t)
    (hz : (x,t) ∈ canonicalContinuationRegion k h)
    (hzρ : (ρ*x,ρ^2*t) ∈ canonicalContinuationRegion k h) :
    pricingOperator k h (fun z => canonicalPremiumDilation k h ρ z.1 z.2) (x,t) =
      (k-h-1)*ρ*(ρ-1)*deriv (fun y => canonicalIntrinsicPremium k h y (ρ^2*t)) (ρ*x) -
        k*(ρ^2-1)*canonicalIntrinsicPremium k h (ρ*x) (ρ^2*t) +
        k*(1-ρ^2) + h*(ρ^2*Real.exp (ρ*x)-Real.exp x) := by
  have hc := canonicalIntrinsicPremium_joint_contDiffAt hk.le hz
  have hcρ := canonicalIntrinsicPremium_joint_contDiffAt hk.le hzρ
  have hs : ContDiffAt ℝ 2 (fun y => canonicalIntrinsicPremium k h y t) x :=
    hc.comp (f := fun y : ℝ => (y,t)) x (by fun_prop)
  have hsρ : ContDiffAt ℝ 2 (fun y => canonicalIntrinsicPremium k h y (ρ^2*t)) (ρ*x) :=
    hcρ.comp (f := fun y : ℝ => (y,ρ^2*t)) (ρ*x) (by fun_prop)
  have hsc : ContDiffAt ℝ 2 (fun y => canonicalIntrinsicPremium k h (ρ*y) (ρ^2*t)) x :=
    hsρ.comp (f := fun y : ℝ => ρ*y) x (by fun_prop)
  have hsecondScaled : deriv (deriv (fun y => canonicalIntrinsicPremium k h (ρ*y) (ρ^2*t))) x =
      ρ^2*deriv (deriv (fun y => canonicalIntrinsicPremium k h y (ρ^2*t))) (ρ*x) := by
    have he := iteratedDeriv_comp_two hsρ
      (show ContDiffAt ℝ 2 (fun y : ℝ => ρ*y) x by fun_prop)
    have hlin : deriv (HMul.hMul ρ : ℝ → ℝ) = fun _ => ρ := by
      funext y
      exact (by simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul ρ).deriv)
    simpa only [Function.comp_def,iteratedDeriv_succ,iteratedDeriv_zero,
      hlin,deriv_const',zero_mul,add_zero,mul_comm] using he
  have hsecond : deriv (deriv (fun y => canonicalPremiumDilation k h ρ y t)) x =
      ρ^2*deriv (deriv (fun y => canonicalIntrinsicPremium k h y (ρ^2*t))) (ρ*x)-
        deriv (deriv (fun y => canonicalIntrinsicPremium k h y t)) x := by
    simpa only [canonicalPremiumDilation,iteratedDeriv_succ,iteratedDeriv_zero,hsecondScaled] using
      iteratedDeriv_fun_sub (n := 2) hsc hs
  have hd : DifferentiableAt ℝ (canonicalIntrinsicPremium k h x) t :=
    (hc.comp (f := fun s : ℝ => (x,s)) t (by fun_prop)).differentiableAt (by norm_num)
  have hdρ : DifferentiableAt ℝ (canonicalIntrinsicPremium k h (ρ*x)) (ρ^2*t) :=
    (hcρ.comp (f := fun s : ℝ => (ρ*x,s)) (ρ^2*t) (by fun_prop)).differentiableAt (by norm_num)
  have hdsc := hdρ.hasDerivAt.comp t ((hasDerivAt_id t).const_mul (ρ^2))
  dsimp only [Function.comp_def,id_eq] at hdsc
  have htime : deriv (canonicalPremiumDilation k h ρ x) t =
      ρ^2*deriv (canonicalIntrinsicPremium k h (ρ*x)) (ρ^2*t)-
        deriv (canonicalIntrinsicPremium k h x) t := by
    unfold canonicalPremiumDilation
    rw [deriv_fun_sub hdsc.differentiableAt hd,hdsc.deriv]
    ring
  unfold pricingOperator
  dsimp only
  rw [htime,hsecond,dilation_deriv hk hh hρ ht,
    canonicalIntrinsicPremium_equation hk.le hzρ,canonicalIntrinsicPremium_equation hk.le hz]
  unfold canonicalPremiumDilation
  ring

private theorem dilation_source_bound {k h ρ x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hρ : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (ht : 0 < t)
    (hz : (x,t) ∈ canonicalContinuationRegion k h)
    (hzρ : (ρ*x,ρ^2*t) ∈ canonicalContinuationRegion k h) :
    pricingOperator k h (fun z => canonicalPremiumDilation k h ρ z.1 z.2) (x,t) ≤
      dilationErrorCoefficient k h ρ*dilationWeight x := by
  have hρ0 : 0 < ρ := by linarith
  have hδ : 0 ≤ ρ-1 := sub_nonneg.mpr hρ
  have htρ : 0 < ρ^2*t := by positivity
  have hd := weak_gradient_bounds (x := ρ*x) hk hh htρ
  have hu := canonicalIntrinsicPremium_nonneg (h := h) hk.le (ρ*x) (ρ^2*t)
  have hdu := hd.2.trans (dilation_exp_le_weight hρ0.le hρ2)
  have hρdu : ρ*deriv (fun y => canonicalIntrinsicPremium k h y (ρ^2*t)) (ρ*x) ≤
      2*dilationWeight x := (mul_le_mul_of_nonneg_left hdu hρ0.le).trans
        (mul_le_mul_of_nonneg_right hρ2 (dilationWeight_pos x).le)
  have ha := mul_le_mul_of_nonneg_right (le_abs_self (k-h-1))
    (mul_nonneg (mul_nonneg hρ0.le hδ) hd.1)
  have hb := mul_le_mul_of_nonneg_left hρdu (mul_nonneg (abs_nonneg (k-h-1)) hδ)
  have hc := mul_le_mul_of_nonneg_left (dilation_exp_source_le_weight hρ hρ2 (x := x)) hh
  have hs : 0 ≤ ρ^2-1 := by nlinarith
  have hkill := mul_nonneg (mul_nonneg hk.le hs) hu
  have hkill0 := mul_nonneg hk.le hs
  have hn := mul_nonneg hδ (dilationWeight_pos x).le
  rw [dilation_equation hk hh hρ0 ht hz hzρ]
  unfold dilationErrorCoefficient
  nlinarith

private theorem dilation_max {k h ρ x t : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hρ : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (ht : 0 < t)
    (hm : IsLocalMax (fun y => canonicalPremiumDilation k h ρ y t-
      dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) y t) x)
    (htm : ∀ᶠ s in 𝓝[<] t,
      canonicalPremiumDilation k h ρ x s-
          dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) x s ≤
        canonicalPremiumDilation k h ρ x t-
          dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) x t)
    (hpos : 0 < canonicalPremiumDilation k h ρ x t-
      dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) x t) : False := by
  let D := dilationErrorCoefficient k h ρ
  let E : ℝ × ℝ → ℝ := fun z => dilationBarrier (k-h-1) D z.1 z.2
  let W : ℝ × ℝ → ℝ := fun z => canonicalPremiumDilation k h ρ z.1 z.2
  have hD : 0 ≤ D := dilationErrorCoefficient_nonneg hh hρ
  have hE : ContDiffAt ℝ 2 E (x,t) := (dilationBarrier_contDiff (k-h-1) D).contDiffAt
  have hρ0 : 0 < ρ := by linarith
  have hx := dilation_max_continuation
    (E := fun y => dilationBarrier (k-h-1) D y t) hk hh hρ0 ht
    (dilationBarrier_nonneg hD) (dilationBarrier_hasDeriv_x (k-h-1) D x t).differentiableAt
    (dilationBarrier_deriv_x_nonpos hD) hm hpos
  have hz : (x,t) ∈ canonicalContinuationRegion k h :=
    in_continuation hk hh ht hx.1
  have hzρ : (ρ*x,ρ^2*t) ∈ canonicalContinuationRegion k h :=
    in_continuation hk hh (by positivity) hx.2
  have hW : ContDiffAt ℝ 2 W (x,t) := canonicalPremiumDilation_contDiffAt hk.le hz hzρ
  have hdiff : ContDiffAt ℝ 2 (fun z => W z-E z) (x,t) := hW.sub hE
  have hd : DifferentiableAt ℝ (fun s => W (x,s)-E (x,s)) t :=
    (hdiff.comp (f := fun s : ℝ => (x,s)) t (by fun_prop)).differentiableAt (by norm_num)
  have htime := deriv_nonneg_at_left_max hd htm
  have hspace := IsLocalMax.deriv_deriv_nonpos hm
    (hdiff.continuousAt.comp (f := fun y : ℝ => (y,t)) (by fun_prop))
  have hsum := pricingOperator_add hdiff hE k h
  simp only [sub_add_cancel] at hsum
  have hsource := dilation_source_bound hk hh hρ hρ2 ht hz hzρ
  have hsuper := dilationBarrier_supersolution (h := h) (x := x) hk.le hD ht.le
  have hle : pricingOperator k h (fun z => W z-E z) (x,t) ≤ 0 := by
    change pricingOperator k h W (x,t) ≤ D*dilationWeight x at hsource
    change D*dilationWeight x ≤ pricingOperator k h E (x,t) at hsuper
    linarith
  unfold pricingOperator at hle
  dsimp only at hle
  have hzero : deriv (fun y => W (y,t)-E (y,t)) x = 0 := hm.deriv_eq_zero
  rw [hzero,mul_zero,sub_zero] at hle
  have hp : 0 < k*(W (x,t)-E (x,t)) := mul_pos hk hpos
  change deriv (deriv (fun y => W (y,t)-E (y,t))) x ≤ 0 at hspace
  linarith

private theorem dilation_rectangle {k h ρ L R T : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hρ : 1 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hleft : ∀ t ∈ Icc 0 T, canonicalPremiumDilation k h ρ L t ≤
      dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) L t)
    (hright : ∀ t ∈ Icc 0 T, canonicalPremiumDilation k h ρ R t ≤
      dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) R t) :
    ∀ z ∈ Icc L R ×ˢ Icc 0 T, canonicalPremiumDilation k h ρ z.1 z.2 ≤
      dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) z.1 z.2 := by
  intro z hz
  by_contra! hpos
  let D := dilationErrorCoefficient k h ρ
  let F : ℝ × ℝ → ℝ := fun w => canonicalPremiumDilation k h ρ w.1 w.2-
    dilationBarrier (k-h-1) D w.1 w.2
  have hc : Continuous F := (canonicalPremiumDilation_continuous hk.le ρ).sub
    (dilationBarrier_contDiff (k-h-1) D).continuous
  obtain ⟨w,hw,hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨z,hz⟩ hc.continuousOn
  have hF : 0 < F w := (sub_pos.mpr hpos).trans_le (hmax hz)
  have hwL : L < w.1 := by
    by_contra! hn
    have he : w.1 = L := le_antisymm hn hw.1.1
    have hb := hleft w.2 hw.2
    dsimp only [F] at hF
    rw [he] at hF
    linarith
  have hwR : w.1 < R := by
    by_contra! hn
    have he : w.1 = R := le_antisymm hw.1.2 hn
    have hb := hright w.2 hw.2
    dsimp only [F] at hF
    rw [he] at hF
    linarith
  have hwt : 0 < w.2 := by
    by_contra! hn
    have he : w.2 = 0 := le_antisymm hn hw.2.1
    have hb := (canonicalPremiumDilation_initial_bound hk.le hh hρ hρ2 w.1).trans
      (dilationBarrier_le_of_nonneg_time (α := k-h-1) (dilationErrorCoefficient_nonneg hh hρ)
        (le_refl (0 : ℝ)))
    dsimp only [F] at hF
    rw [he] at hF
    linarith
  have hspace : IsLocalMax (fun x => F (x,w.2)) w.1 := by
    filter_upwards [Ioo_mem_nhds hwL hwR] with x hx
    exact hmax (show (x,w.2) ∈ Icc L R ×ˢ Icc 0 T from ⟨⟨hx.1.le,hx.2.le⟩,hw.2⟩)
  have htime : ∀ᶠ t in 𝓝[<] w.2, F (w.1,t) ≤ F w := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hwt),self_mem_nhdsWithin] with t ht htw
    exact hmax (show (w.1,t) ∈ Icc L R ×ˢ Icc 0 T from
      ⟨hw.1,ht.le,(show t < w.2 from htw).le.trans hw.2.2⟩)
  exact dilation_max hk hh hρ hρ2 hwt hspace htime hF

/-- Actual-price parabolic dilation estimate, with an explicit error linear
in `ρ-1`. It holds from expiry onward, without any free-boundary derivative. -/
private theorem dilation_barrier {k h ρ t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hρ : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (ht : 0 ≤ t) (x : ℝ) :
    canonicalPremiumDilation k h ρ x t ≤
      dilationBarrier (k-h-1) (dilationErrorCoefficient k h ρ) x t := by
  rcases hρ.eq_or_lt with he | hρ1
  · subst ρ
    simp only [canonicalPremiumDilation,one_pow,one_mul,sub_self,
      dilationBarrier,dilationErrorCoefficient,mul_zero,zero_mul,le_refl]
  let D := dilationErrorCoefficient k h ρ
  have hD : 0 < D := (sub_pos.mpr hρ1).trans_le (dilationErrorCoefficient_ge_increment hh hρ)
  let L := min x (min 0 (Real.log D))
  let R := max x (max 0 (-Real.log D))
  have hcrude (y s : ℝ) : canonicalPremiumDilation k h ρ y s ≤ Real.exp (ρ*y) := by
    have hu := canonicalIntrinsicPremium_le_exp (h := h) hk.le (ρ*y) (ρ^2*s)
    have hn := canonicalIntrinsicPremium_nonneg (h := h) hk.le y s
    unfold canonicalPremiumDilation
    linarith
  apply dilation_rectangle hk hh hρ hρ2
    (L := L) (R := R) (T := t) ?_ ?_ (x,t) ⟨⟨min_le_left _ _,le_max_left _ _⟩,ht,le_rfl⟩
  · intro s hs
    exact (hcrude L s).trans ((dilation_exp_le_weight_far_left hρ hD
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))).trans
        (dilationBarrier_le_of_nonneg_time hD.le hs.1))
  · intro s hs
    exact (hcrude R s).trans ((dilation_exp_le_weight_far_right hρ2 hD
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))).trans
        (dilationBarrier_le_of_nonneg_time hD.le hs.1))

private theorem dilation_diff_bound {k h x t : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    x*deriv (fun y => canonicalIntrinsicPremium k h y t) x +
      2*t*deriv (canonicalIntrinsicPremium k h x) t ≤
        (2*|k-h-1|+4*h+1)*Real.exp ((10+3*|k-h-1|)*t)*dilationWeight x := by
  have ht : 0 < t := hz.1
  have hd := parabolicDilation_hasDeriv_scale_one
    ((canonicalIntrinsicPremium_joint_contDiffAt hk.le hz).differentiableAt (by norm_num))
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (1 : ℝ)))
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    self_mem_nhdsWithin] with ρ hρ2 (hρ : 1 < ρ)
  have he := dilation_barrier hk hh hρ.le hρ2.le ht.le x
  have hδ : 0 < ρ-1 := sub_pos.mpr hρ
  have hs : (canonicalIntrinsicPremium k h (ρ*x) (ρ^2*t)-
      canonicalIntrinsicPremium k h x t)/(ρ-1) ≤
      (2*|k-h-1|+4*h+1)*Real.exp ((10+3*|k-h-1|)*t)*dilationWeight x := by
    apply (div_le_iff₀ hδ).mpr
    convert! he using 1
    unfold dilationBarrier dilationErrorCoefficient
    ring
  simpa only [slope,vsub_eq_sub,smul_eq_mul,one_mul,one_pow,sub_self,sub_zero,
    div_eq_inv_mul] using hs

/-- A bound on the time derivative in continuation on a positive-time interval. -/
theorem canonicalPrice_time_deriv_le_dilationBound {k h x t a T : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (ha : 0 < a) (hat : a ≤ t) (htT : t ≤ T)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    deriv (fun t : ℝ => canonicalPrice k h x t.toNNReal) t ≤
      actualTemporalDerivativeBound k h x a T := by
  have ht : 0 < t := ha.trans_le hat
  have he := dilation_diff_bound hk hh hz
  have hd := weak_gradient_bounds (x := x) hk hh ht
  have hs1 := mul_le_mul_of_nonneg_right (neg_le_abs x) hd.1
  have hs2 := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg x)
  have htime : deriv (canonicalIntrinsicPremium k h x) t =
    deriv (fun t : ℝ => canonicalPrice k h x t.toNNReal) t :=
    deriv_sub_const (1-Real.exp x)
  rw [htime] at he
  have htn := canonicalPrice_time_deriv_nonneg (h := h) hk.le x t
  have ham := mul_le_mul_of_nonneg_right hat htn
  have hex : Real.exp ((10+3*|k-h-1|)*t) ≤ Real.exp ((10+3*|k-h-1|)*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT (by positivity))
  have hC : 0 ≤ 2*|k-h-1|+4*h+1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex hC)
    (dilationWeight_pos x).le
  unfold actualTemporalDerivativeBound
  apply (le_div_iff₀ (show 0 < 2*a by positivity)).mpr
  nlinarith only [he,hs1,hs2,ham,hmul]

/-- On every positive-time compact interval, actual-price increments are
Lipschitz at each fixed log spot, with an explicit constant. -/
private theorem price_temporal_interval {k h x a T s t : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (ha : 0 < a)
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T) :
    |canonicalPrice k h x t.toNNReal-canonicalPrice k h x s.toNNReal| ≤
      actualTemporalDerivativeBound k h x a T*|t-s| := by
  have hordered (v w : ℝ) (hv : v ∈ Icc a T) (hw : w ∈ Icc a T) (hvw : v ≤ w) :
      canonicalPrice k h x w.toNNReal-canonicalPrice k h x v.toNNReal ≤
        actualTemporalDerivativeBound k h x a T*(w-v) := by
    have hf : ContinuousOn (canonicalIntrinsicPremium k h x) (Icc v w) :=
      ((canonicalIntrinsicPremium_continuous hk.le).comp
        (show Continuous (fun z : ℝ => (x,z)) by fun_prop)).continuousOn
    have he := increment_le_of_deriv_bound_on_positive hvw
      (actualTemporalDerivativeBound_nonneg (k := k) (x := x) (T := T) hh ha) hf
      (canonicalIntrinsicPremium_nonneg hk.le x v) ?_
    · simpa only [canonicalIntrinsicPremium,sub_sub_sub_cancel_right] using he
    intro y hy hpos
    have hay : a ≤ y := hv.1.trans hy.1.le
    have hyt : y ≤ T := hy.2.trans hw.2
    have hpy : 0 < y := ha.trans_le hay
    have hx : canonicalLogBoundary k h y < x := by
      by_contra! hn
      rw [premium_zero hk hh hpy hn] at hpos
      exact lt_irrefl _ hpos
    have hz : (x,y) ∈ canonicalContinuationRegion k h :=
      in_continuation hk hh hpy hx
    refine ⟨((canonicalIntrinsicPremium_joint_contDiffAt hk.le hz).comp
      (f := fun z : ℝ => (x,z)) y (by fun_prop)).differentiableAt (by norm_num), ?_⟩
    change deriv (fun z => canonicalPrice k h x z.toNNReal-(1-Real.exp x)) y ≤ _
    rw [deriv_sub_const]
    exact canonicalPrice_time_deriv_le_dilationBound hk hh ha hay hyt hz
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (canonicalPrice_clamped_monotone_time hk.le x hst)),
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hordered s t hs ht hst
  · rw [abs_of_nonpos (sub_nonpos.mpr (canonicalPrice_clamped_monotone_time hk.le x hts)),
      abs_of_nonpos (sub_nonpos.mpr hts),neg_sub,neg_sub]
    exact hordered t s ht hs hts

/-- The normalized stopping price is uniformly Lipschitz in maturity
on every compact rectangle of log spots and strictly positive times. -/
theorem price_temporal {k h a U X R : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (ha : 0 < a) (hXR : X ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc X R, ∀ s ∈ Icc a U, ∀ v ∈ Icc a U,
      |canonicalPrice k h x v.toNNReal-canonicalPrice k h x s.toNNReal| ≤ M*|v-s| := by
  have hcont : Continuous (fun x => actualTemporalDerivativeBound k h x a U) := by
    unfold actualTemporalDerivativeBound dilationWeight
    fun_prop
  obtain ⟨y,_,hymax⟩ := isCompact_Icc.exists_isMaxOn ⟨X,le_rfl,hXR⟩ hcont.continuousOn
  let M := max (actualTemporalDerivativeBound k h y a U) 0+1
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro x hx s hs v hv
  apply (price_temporal_interval hk hh ha hs hv).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (hymax hx).trans (by
    dsimp [M]; linarith [le_max_left (actualTemporalDerivativeBound k h y a U) 0])

end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
