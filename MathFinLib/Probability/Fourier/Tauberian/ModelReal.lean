/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.Tauberian.Data
public import MathFinLib.Probability.Analysis.AnalyticParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The first two edge models on the positive real Laplace axis

The tail with exponent `-1/2` is a complete Gamma integral less an entire contribution on
`(0, 1]`. Integrating the derivative of `t^c exp (-x t)` on `(1, ∞)` gives the next two tails
recursively. On the positive real axis the Laplace transforms of the model tails `t^(-3/2)` and
`t^(-5/2)` on `[1, ∞)` are entire functions plus `-2 √π √x` and `(4/3) √π (√x)³`.

## Main results

* `edge_models_real`: there are entire `A` and `B` with, for every real `x > 0`,
  `L[edgeModel] x = A x - 2 √π √x` and `L[edgeModel₂] x = B x + (4/3) √π (√x)³`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Laplace transform, Gamma function, square-root singularity, American put, MSC 44A10, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

private def modelTail (c x : ℝ) : ℝ :=
  ∫ t in Ioi (1:ℝ), t^c * Real.exp (-x*t)

/-- A negative power times a decaying exponential is integrable above `1`. -/
theorem integrableOn_rpow_mul_exp_neg_Ioi_one {x c : ℝ} (hx : 0 < x) (hc : c < 0) :
    IntegrableOn (fun t : ℝ => t^c * Real.exp (-x*t)) (Ioi 1) := by
  apply Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 1)
    (show Measurable (fun t : ℝ => t^c * Real.exp (-x*t)) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg
    (zero_lt_one.trans ht').le _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos ht'.le hc.le)

/-- The boundary contribution at infinity vanishes, while t = 1
contributes the same exponential for each exponent. -/
private theorem modelTail_recurrence {x c : ℝ} (hx : 0 < x) (hc : c < 0) :
    c * modelTail (c-1) x - x * modelTail c x = -Real.exp (-x) := by
  let f := fun t : ℝ => t^c * Real.exp (-x*t)
  let g := fun t : ℝ => c * (t^(c-1) * Real.exp (-x*t)) - x * (t^c * Real.exp (-x*t))
  have hd (t : ℝ) (ht : t ∈ Ici 1) : HasDerivAt f (g t) t := by
    have ht' : 0 < t := zero_lt_one.trans_le ht
    have hpow := Real.hasDerivAt_rpow_const (p := c) (Or.inl ht'.ne')
    convert! hpow.mul (((hasDerivAt_id' t).const_mul (-x)).exp) using 1
    unfold g
    ring
  have hl : Tendsto f atTop (𝓝 0) := by
    have hl₁ := tendsto_rpow_neg_atTop (neg_pos.mpr hc)
    rw [neg_neg] at hl₁
    have hl₂ : Tendsto (fun t => Real.exp (-x*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hx))
    simpa only [mul_zero] using hl₁.mul hl₂
  have h₁ := Integrable.const_mul
    (integrableOn_rpow_mul_exp_neg_Ioi_one hx (show c-1 < 0 by linarith)) c
  have h₂ := Integrable.const_mul (integrableOn_rpow_mul_exp_neg_Ioi_one hx hc) x
  have hi : IntegrableOn g (Ioi 1) := h₁.sub h₂
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl
  unfold g f at h
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul, Real.one_rpow, one_mul,
    mul_one, zero_sub] at h
  exact h

/-- The part of the Gamma integral from zero to one. -/
private def modelCompact (z : ℂ) : ℂ :=
  ∫ t in Ioc (0:ℝ) 1, ((t^(-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (-z*t)

private theorem modelCompact_analytic : AnalyticOnNhd ℂ modelCompact univ := by
  intro z _
  let F := fun w : ℂ => (Iic (1:ℝ)).indicator
    (fun t => ((t^(-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (-w*t))
  have he : modelCompact = fun w => ∫ t in Ioi (0:ℝ), F w t := by
    funext w
    unfold F modelCompact
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  let R := ‖z‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hu : {w : ℂ | ‖w‖ < R} ∈ 𝓝 z := continuous_norm.continuousAt.eventually
    (gt_mem_nhds (lt_add_one ‖z‖))
  have hE : IntegrableOn (fun t : ℝ => t ^ (-(1/2:ℝ)) * Real.exp (-1 * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < -(1/2:ℝ)) one_pos zero_lt_one
  have hi := Integrable.const_mul hE (Real.exp (R+1))
  rw [he]
  apply analytic_integral_local (F := F) hu _ _ hi
  · intro w hw t ht
    change ‖(Iic (1:ℝ)).indicator _ t‖ ≤ _
    by_cases ht1 : t ∈ Iic (1:ℝ)
    · rw [indicator_of_mem ht1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_exp, Complex.mul_re,
        Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        mul_left_comm (Real.exp _), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
      apply Real.exp_le_exp.mpr
      have hw' : -w.re ≤ R :=
        (neg_le_abs _).trans ((Complex.abs_re_le_norm w).trans (le_of_lt hw))
      linarith [mul_le_mul_of_nonneg_right hw' ht.le, mul_le_of_le_one_right hR.le
        (show t ≤ 1 from ht1), (show t ≤ 1 from ht1)]
    · rw [indicator_of_notMem ht1, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
  · intro t _ w _
    by_cases ht1 : t ∈ Iic (1:ℝ)
    · simp only [F, indicator_of_mem ht1]
      exact analyticAt_const.mul ((analyticAt_id.neg.mul analyticAt_const).cexp)
    · simp only [F, indicator_of_notMem ht1]
      exact analyticAt_const
  · intro w _
    exact Measurable.indicator (by fun_prop) measurableSet_Iic

private theorem half_tail {x : ℝ} (hx : 0 < x) :
    modelTail (-(1/2)) x = Real.sqrt Real.pi / Real.sqrt x -
      ∫ t in Ioc (0:ℝ) 1, t^(-(1/2:ℝ)) * Real.exp (-x*t) := by
  have half_integral {x : ℝ} (hx : 0 < x) :
      (∫ t in Ioi (0:ℝ), t^(-(1/2:ℝ)) * Real.exp (-x*t)) =
        Real.sqrt Real.pi / Real.sqrt x := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 1/2) hx
    simp only [show (1/2:ℝ)-1 = -(1/2) by norm_num, ← neg_mul, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow, one_div x, Real.sqrt_inv] at h
    rw [h, div_eq_inv_mul]
  have h : IntegrableOn (fun t : ℝ => t ^ (-(1/2:ℝ)) * Real.exp (-x * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < -(1/2:ℝ)) one_pos hx
  have ha := h.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ ht => ht.1)
  have hb := h.mono_set (Ioi_subset_Ioi zero_le_one)
  have hh := setIntegral_union (Ioc_disjoint_Ioi (le_refl (1:ℝ))) measurableSet_Ioi ha hb
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, half_integral hx] at hh
  unfold modelTail
  rw [hh, add_sub_cancel_left]

private theorem modelCompact_real (x : ℝ) :
    modelCompact x = ((∫ t in Ioc (0:ℝ) 1, t^(-(1/2:ℝ)) * Real.exp (-x*t) : ℝ) : ℂ) := by
  rw [modelCompact, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

private theorem model_tail_laplace {f : ℝ → ℂ} {c : ℝ}
    (hf : ∀ t, f t = if 1 ≤ t then ((t ^ c : ℝ) : ℂ) else 0) (x : ℝ) :
    twoSidedLaplace f x = (modelTail c x : ℂ) := by
  have he : (fun t : ℝ => Complex.exp (-(x : ℂ) * t) * f t) =
      (Ici (1:ℝ)).indicator (fun t => ((t^c * Real.exp (-x*t) : ℝ) : ℂ)) := by
    funext t
    by_cases ht : 1 ≤ t
    · rw [indicator_of_mem (show t ∈ Ici 1 from ht), hf, ite_eq_left ht, Complex.ofReal_mul,
        Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, mul_comm]
    · rw [indicator_of_notMem (show t ∉ Ici 1 from ht), hf, ite_eq_right ht, mul_zero]
  rw [twoSidedLaplace, he, integral_indicator measurableSet_Ici, modelTail, ←
    integral_complex_ofReal,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm]

private theorem model_one_rpow (t : ℝ) :
    edgeModel t = if 1 ≤ t then ((t ^ (-(1/2:ℝ)-1) : ℝ) : ℂ) else 0 := by
  unfold edgeModel
  split_ifs with ht
  · have htp := zero_lt_one.trans_le ht
    rw [Real.rpow_sub_one htp.ne', Real.rpow_neg htp.le, ← Real.sqrt_eq_rpow,
      mul_inv, div_eq_mul_inv, mul_comm]
  · rfl

private theorem model_two_rpow (t : ℝ) :
    edgeModel₂ t = if 1 ≤ t then ((t ^ (-(1/2:ℝ)-1-1) : ℝ) : ℂ) else 0 := by
  rw [edgeModel₂, model_one_rpow]
  split_ifs with ht
  · rw [Real.rpow_sub_one (zero_lt_one.trans_le ht).ne' (-(1/2:ℝ)-1), Complex.ofReal_div]
  · rw [zero_div]

private theorem model_one_formula {x : ℝ} (hx : 0 < x) :
    modelTail (-(1/2)-1) x =
      2 * Real.exp (-x) + 2 * x * (∫ t in Ioc (0:ℝ) 1, t^(-(1/2:ℝ)) * Real.exp (-x*t)) -
        2 * Real.sqrt Real.pi * Real.sqrt x := by
  have h := modelTail_recurrence hx (by norm_num : -(1/2:ℝ) < 0)
  rw [half_tail hx] at h
  have he : x * (Real.sqrt Real.pi / Real.sqrt x) = Real.sqrt Real.pi * Real.sqrt x := by
    rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr hx).ne', mul_assoc, ← sq,
      Real.sq_sqrt hx.le, mul_comm]
  rw [mul_sub, he] at h
  linarith only [h]

private theorem model_two_formula {x : ℝ} (hx : 0 < x) :
    modelTail (-(1/2)-1-1) x = 2/3 * (Real.exp (-x) - x * modelTail (-(1/2)-1) x) := by
  linarith only [modelTail_recurrence hx (by norm_num : -(1/2:ℝ)-1 < 0)]

/-- There are functions `A`, `B` analytic on all of `ℂ` such that for real `x > 0` the Laplace
transforms of the two model tails are `A x - 2 √π √x` and `B x + (4/3) √π (√x)³`. -/
theorem edge_models_real :
    ∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A Set.univ ∧ AnalyticOnNhd ℂ B Set.univ ∧
      ∀ x : ℝ, 0 < x →
        twoSidedLaplace edgeModel x = A x - 2 * Real.sqrt Real.pi * (Real.sqrt x : ℂ) ∧
        twoSidedLaplace edgeModel₂ x =
          B x + (4:ℂ)/3 * Real.sqrt Real.pi * (Real.sqrt x : ℂ)^3 := by
  let A := fun z : ℂ => 2 * Complex.exp (-z) + 2 * z * modelCompact z
  let B := fun z : ℂ => (2:ℂ)/3 * (Complex.exp (-z) - z * A z)
  have hex : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (-z)) univ :=
    analyticOnNhd_id.neg.cexp
  have ha : AnalyticOnNhd ℂ A univ := (analyticOnNhd_const.mul hex).add
    ((analyticOnNhd_const.mul analyticOnNhd_id).mul modelCompact_analytic)
  have hb : AnalyticOnNhd ℂ B univ :=
    analyticOnNhd_const.mul (hex.sub (analyticOnNhd_id.mul ha))
  refine ⟨A, B, ha, hb, ?_⟩
  intro x hx
  have h1 : (modelTail (-(1/2)-1) x : ℂ) = A x - 2 * Real.sqrt Real.pi * (Real.sqrt x : ℂ) := by
    unfold A
    rw [model_one_formula hx, modelCompact_real]
    push_cast
    rfl
  refine ⟨(model_tail_laplace model_one_rpow x).trans h1, ?_⟩
  have hsq : (Real.sqrt x : ℂ)^2 = (x:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  rw [model_tail_laplace model_two_rpow, model_two_formula hx]
  push_cast
  rw [h1, pow_succ, hsq]
  unfold B
  ring

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
