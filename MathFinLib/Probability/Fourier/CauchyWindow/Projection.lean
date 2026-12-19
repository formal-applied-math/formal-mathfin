/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.CauchyWindow.Basic

/-!
# The lower Cauchy test as a one-sided Fourier integral

For an integrable source `g` against a measure `μ`, the Cauchy transform at regularization
`e > 0` tested against a Schwartz function `χ` at frequency `y` equals a damped one-sided
Fourier integral of the amplitude of `g`. As `e → 0⁺` it converges to `projection`, which
differs from the principal term by an integral over `s ≤ -y` that decays faster than any
power of `y`.

## Main definitions

* `CauchyWindow.amp`: the Fourier amplitude of the source.
* `CauchyWindow.tested`: the tested Cauchy transform.
* `CauchyWindow.projection`: its limit as `e → 0⁺`.
* `CauchyWindow.principal`: the principal term.

## Main results

* `CauchyWindow.tested_eq`: the one-sided Fourier representation at `e > 0`.
* `CauchyWindow.lower_limit`: `tested μ g χ y e → projection μ g χ y` as `e → 0⁺`.
* `CauchyWindow.error_eq`: `projection - principal` as an integral over `s ≤ -y`.
* `CauchyWindow.error_rapid`: `y ^ n (projection - principal) → 0` as `y → ∞`, for every `n`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Cauchy transform, Fourier transform, Schwartz function, boundary value, MSC 44A10, MSC 35R35
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.CauchyWindow
open Filter Set MeasureTheory Complex
open scoped FourierTransform Topology
noncomputable section

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ}

/-- The Fourier amplitude `∫ a, exp (2 π i u a) g a ∂μ` of the source. -/
def amp (μ : Measure ℝ) (g : ℝ → ℂ) (u : ℝ) :=
  ∫ a, phase u a * g a ∂μ

/-- The Cauchy transform of `g μ` at regularization `e`, tested against `χ` at frequency
`y`. -/
def tested (μ : Measure ℝ) (g : ℝ → ℂ) (χ : SchwartzMap ℝ ℂ) (y e : ℝ) :=
  ∫ x, phase y x * χ x * (∫ a, g a / denom e a x ∂μ)

/-- The one-sided Fourier integral that is the limit of `tested` as `e → 0⁺`. -/
def projection (μ : Measure ℝ) (g : ℝ → ℂ) (χ : SchwartzMap ℝ ℂ) (y : ℝ) :=
  -K * ∫ s in Ioi (-y), (𝓕 χ) s * amp μ g (s+y)

/-- The principal term `-2 π i ∫ a, exp (2 π i y a) χ a g a ∂μ`. -/
def principal (μ : Measure ℝ) (g : ℝ → ℂ) (χ : SchwartzMap ℝ ℂ) (y : ℝ) :=
  -K * ∫ a, phase y a * χ a * g a ∂μ

omit [SFinite μ] in
theorem amp_bound (hg : Integrable g μ) (u : ℝ) :
    ‖amp μ g u‖ ≤ ∫ a, ‖g a‖ ∂μ := by
  apply norm_integral_le_of_norm_le hg.norm
  filter_upwards with a
  simp

omit [SFinite μ] in
theorem amp_cont (hg : Integrable g μ) : Continuous (amp μ g) := by
  apply continuous_of_dominated (F := fun u a => phase u a * g a) _ _ hg.norm
  · exact Eventually.of_forall fun a => by simp_rw [phase_eq_exp]; fun_prop
  · intro u
    have hphase : Continuous (phase u) :=
      phase_cont.comp (continuous_const.prodMk continuous_id)
    exact hphase.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact fun u => Eventually.of_forall fun a => by simp

theorem first_swap (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ)
    {e : ℝ} (he : 0 < e) (y : ℝ) :
    tested μ g χ y e = ∫ a, g a * (∫ x, phase y x * χ x / denom e a x) ∂μ := by
  let H := fun x a => phase y x * χ x * (g a / denom e a x)
  have hi : Integrable (Function.uncurry H) (volume.prod μ) := by
    apply (χ.integrable.norm.mul_prod (hg.norm.div_const e)).mono'
    · have hχ := χ.continuous.measurable
      exact (show Measurable (Function.uncurry H) by
        simp only [H, phase_eq_exp, denom]
        fun_prop).aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.uncurry,H,norm_mul,phase_norm,one_mul,norm_div]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (norm_nonneg _) he (denom_lb he _ _)) (norm_nonneg _)
  have h : tested μ g χ y e = ∫ x, ∫ a, H x a ∂μ := by
    simp only [tested,H, integral_const_mul]
  rw [h,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold H
  ring

theorem phase_swap {ν : Measure ℝ} [SFinite ν] {P : ℝ → ℂ}
    (hm : Measurable g) (hg : Integrable g μ) (hmP : Measurable P)
    (hiP : Integrable P ν) (y : ℝ) :
    (∫ a, g a * (∫ s, P s * phase (s+y) a ∂ν) ∂μ) =
      ∫ s, P s * amp μ g (s+y) ∂ν := by
  let H := fun a s => g a * (P s * phase (s+y) a)
  have hi : Integrable (Function.uncurry H) (μ.prod ν) := by
    apply (hg.norm.mul_prod hiP.norm).mono'
    · exact (show Measurable (Function.uncurry H) by
        simp only [H, phase_eq_exp]
        fun_prop).aestronglyMeasurable
    · filter_upwards with p
      simp [Function.uncurry,H]
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with s
  rw [amp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  unfold H
  ring

theorem tested_eq (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ)
    {e : ℝ} (he : 0 < e) (y : ℝ) :
    tested μ g χ y e =
      -K * ∫ s in Ioi (-y), ((damp e y s : ℂ) * (𝓕 χ) s) * amp μ g (s+y) := by
  let P (s : ℝ) := (damp e y s : ℂ) * (𝓕 χ) s
  have hp : Measurable P :=
    (show Continuous P by unfold P damp; fun_prop).measurable
  have hi : IntegrableOn P (Ioi (-y)) := by
    apply ((𝓕 χ).integrable (μ := volume)).norm.integrableOn.mono' hp.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    unfold P
    rw [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ damp e y s from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (damp_le he.le hs)
  rw [first_swap χ hm hg he y]
  have hr := phase_swap hm hg hp hi y
  change _ = -K * (∫ s in Ioi (-y), P s * amp μ g (s+y))
  rw [← hr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [atom_test χ he y a, mul_left_comm]
  congr 2
  apply integral_congr_ae
  filter_upwards with s
  unfold P
  ring

theorem principal_eq (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ)
    (y : ℝ) : principal μ g χ y =
      -K * (∫ s, (𝓕 χ) s * amp μ g (s+y)) := by
  rw [principal, ← phase_swap hm hg (𝓕 χ).continuous.measurable (𝓕 χ).integrable y]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  rw [← test_inverse χ a, mul_comm _ (g a), ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [phase_add]
  ring

theorem lower_limit (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ)
    (y : ℝ) :
    Tendsto (tested μ g χ y) (𝓝[>] (0:ℝ)) (𝓝 (projection μ g χ y)) := by
  let F (e s : ℝ) := (damp e y s : ℂ) * (𝓕 χ) s * amp μ g (s+y)
  let M := ∫ a, ‖g a‖ ∂μ
  have ht : Tendsto (fun e => ∫ s in Ioi (-y), F e s) (𝓝[>] (0:ℝ))
      (𝓝 (∫ s in Ioi (-y), (𝓕 χ) s * amp μ g (s+y))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖(𝓕 χ) s‖ * M) ?_ ?_
      ((((𝓕 χ).integrable (μ := volume)).norm.mul_const M).integrableOn) ?_
    · have hc := amp_cont hg
      exact Eventually.of_forall fun e =>
        (show Continuous (F e) by unfold F damp; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have he' : 0 < e := he
      have hl := damp_le he'.le (show -y < s from hs)
      unfold F
      rw [norm_mul,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ damp e y s from (Real.exp_pos _).le)]
      exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hl)
        (amp_bound hg _) (norm_nonneg _) (norm_nonneg _)
    · filter_upwards with s
      have hc : Continuous (fun e => F e s) := by unfold F damp; fun_prop
      have h0 : F 0 s = (𝓕 χ) s * amp μ g (s+y) := by simp [F,damp]
      rw [← h0]
      exact hc.continuousWithinAt
  apply (ht.const_mul (-K)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he using (tested_eq χ hm hg he y).symm

omit [SFinite μ] in
private theorem line_int (χ : SchwartzMap ℝ ℂ) (hg : Integrable g μ) (y : ℝ) :
    Integrable (fun s => (𝓕 χ) s * amp μ g (s+y)) := by
  have hc := amp_cont hg
  refine (((𝓕 χ).integrable (μ := volume)).norm.mul_const (∫ a, ‖g a‖ ∂μ)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with s
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (amp_bound hg _) (norm_nonneg _)

theorem error_eq (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ)
    (y : ℝ) :
    projection μ g χ y - principal μ g χ y =
      K * ∫ s in Iic (-y), (𝓕 χ) s * amp μ g (s+y) := by
  have h := integral_add_compl (measurableSet_Ioi (a := -y)) (line_int χ hg y)
  rw [compl_Ioi] at h
  rw [projection, principal_eq χ hm hg y, ← h]
  ring

/-- The difference between `projection` and `principal`, multiplied by any power of `y`,
tends to `0` as `y → ∞`. -/
theorem error_rapid (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ)
    (n : ℕ) :
    Tendsto (fun y : ℝ => (y:ℂ)^n * (projection μ g χ y - principal μ g χ y))
      atTop (𝓝 0) := by
  let F := fun y : ℝ => (Iic (-y)).indicator
    (fun s => (y:ℂ)^n * ((𝓕 χ) s * amp μ g (s+y)))
  let M := ∫ a, ‖g a‖ ∂μ
  have ht : Tendsto (fun y => ∫ s, F y s) atTop (𝓝 (∫ _s : ℝ, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => (‖s‖^n * ‖(𝓕 χ) s‖) * M) ?_ ?_
      ((SchwartzMap.integrable_pow_mul volume (𝓕 χ) n).mul_const M) ?_
    · filter_upwards with y
      unfold F
      apply AEStronglyMeasurable.indicator _ measurableSet_Iic
      exact ((line_int χ hg y).const_mul _).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      filter_upwards with s
      by_cases hs : s ∈ Iic (-y)
      · have hle : s ≤ -y := hs
        have hns : y ≤ ‖s‖ := by
          rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : s ≤ 0)]
          linarith
        unfold F
        rw [indicator_of_mem hs,norm_mul,norm_mul,norm_pow,Complex.norm_real,
          Real.norm_of_nonneg hy,← mul_assoc]
        have hpow := pow_le_pow_left₀ hy hns n
        exact mul_le_mul (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
          (amp_bound hg _) (norm_nonneg _) (by positivity)
      · have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
        unfold F
        rw [indicator_of_notMem hs,norm_zero]
        positivity
    · filter_upwards with s
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (-s)] with y hy
      have hs : s ∉ Iic (-y) := by rw [mem_Iic,not_le]; linarith
      unfold F
      rw [indicator_of_notMem hs]
  simp only [integral_zero] at ht
  have h := ht.const_mul K
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with y
  unfold F
  rw [integral_indicator measurableSet_Iic,integral_const_mul,error_eq χ hm hg]
  ring

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.CauchyWindow
