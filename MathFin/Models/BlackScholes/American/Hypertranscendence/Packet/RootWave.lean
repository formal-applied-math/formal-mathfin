/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import MathFin.Probability.Fourier.Tauberian.ModelBounds
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic

/-!
# Localizing the model transforms by a smooth test

Tested Fourier integrals of the model transforms near a square-root edge. A model whose
weighted values converge contributes its limit at the center; a compactly supported `C²`
remainder contributes nothing at weight `edgeWeight`.

## Main definitions

* `rootOsc f y`: the Fourier integral `∫ x, phase y x * f x`.

## Main results

* `root_model_wave`: for integrable `g` with bounded weighted values converging to `a`,
  `edgeWeight y * rootOsc (χ * 𝓕 g) y → χ 0 * a`.
* `root_smooth_wave`: for compactly supported `C²` `f`, `edgeWeight y * rootOsc f y → 0`.
* `root_center_shift`: moving the center `b` of the edge to the origin.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier transform, square-root singularity, oscillatory integral, asymptotics,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter MeasureTheory Set CauchyWindow
open scoped Topology FourierTransform ContDiff
noncomputable section

/-- The Fourier integral `∫ x, phase y x * f x`. -/
def rootOsc (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x, phase y x * f x

private theorem root_phase_int {f : ℝ → ℂ} (hf : Integrable f) (y : ℝ) :
    Integrable (fun x => phase y x * f x) := by
  have hcont : Continuous (phase y) := phase_cont.comp (continuous_const.prodMk continuous_id)
  apply hf.mono (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, phase_norm, one_mul]

theorem root_osc_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (y : ℝ) :
    rootOsc (fun x => f x + g x) y = rootOsc f y + rootOsc g y := by
  simp only [rootOsc, mul_add, integral_add (root_phase_int hf y) (root_phase_int hg y)]

theorem root_osc_const (a : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    rootOsc (fun x => a * f x) y = a * rootOsc f y := by
  rw [rootOsc, rootOsc, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

theorem root_model_int {g χ : ℝ → ℂ} (hi : Integrable g)
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) :
    Integrable (fun x => χ x * 𝓕 g x) := by
  have hg : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  exact (hs.continuous.mul hg).integrable_of_hasCompactSupport
    (hc.mul_right (f' := 𝓕 g))

private theorem test_shift_fourier (χ : ℝ → ℂ) (y t : ℝ) :
    𝓕 (fun x => phase y x * χ x) t = 𝓕 χ (t-y) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, phase_eq_exp, K, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem root_model_convolution {g χ : ℝ → ℂ} (hi : Integrable g)
    (hχ : Integrable χ) (y : ℝ) :
    rootOsc (fun x => χ x * 𝓕 g x) y = ∫ u, 𝓕 χ (-u) * g (y-u) := by
  have hf : (∫ t, 𝓕 (fun x => phase y x * χ x) t • g t) =
      ∫ x, (phase y x * χ x) • 𝓕 g x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (root_phase_int hχ y) hi
  simp only [test_shift_fourier, smul_eq_mul, mul_assoc] at hf
  rw [rootOsc, ← hf, ← integral_sub_left_eq_self _ volume y]
  simp only [sub_right_comm y _ y, sub_self, zero_sub]

private theorem root_envelope (ψ : SchwartzMap ℝ ℂ) :
    Integrable (fun u : ℝ => edgeWeight u * ‖ψ (-u)‖) := by
  have hi : Integrable (fun u : ℝ => 2 * ‖ψ (-u)‖ + 2 * (‖-u‖ ^ 2 * ‖ψ (-u)‖)) :=
    ((ψ.integrable.norm.const_mul 2).add ((ψ.integrable_pow_mul volume 2).const_mul 2)).comp_neg
  have hm : Measurable (fun u : ℝ => edgeWeight u * ‖ψ (-u)‖) := by
    have hc := ψ.continuous
    unfold edgeWeight rayWeight
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards with u
  have hbound : edgeWeight u ≤ 2 + 2 * ‖u‖ ^ 2 := by
    unfold edgeWeight rayWeight
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_right u (0:ℝ)])
      (show (3:ℝ)/2 ≤ 2 by norm_num)).trans ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu]
      nlinarith [sq_nonneg u]
    · rw [max_eq_left hu]
      nlinarith [sq_nonneg (u-1)]
  have hpos : 0 < edgeWeight u := Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _)) _
  rw [Real.norm_of_nonneg (mul_nonneg hpos.le (norm_nonneg _)), norm_neg u]
  exact (mul_le_mul_of_nonneg_right hbound (norm_nonneg (ψ (-u)))).trans_eq (by ring)

theorem root_model_wave {g χ : ℝ → ℂ} {a : ℂ} {M : ℝ}
    (hm : Measurable g) (hi : Integrable g)
    (hb : ∀ t, edgeWeight t * ‖g t‖ ≤ M)
    (ht : Tendsto (fun t => (edgeWeight t : ℂ) * g t) atTop (𝓝 a))
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) :
    Tendsto (fun y => (edgeWeight y : ℂ) * rootOsc (fun x => χ x * 𝓕 g x) y)
      atTop (𝓝 (χ 0 * a)) := by
  let φ := hc.toSchwartzMap hs
  have hφ : Measurable (fun u => 𝓕 χ (-u)) :=
    (𝓕 φ).continuous.measurable.comp measurable_neg
  have hint : (∫ u, 𝓕 χ (-u)) = χ 0 := by
    rw [integral_neg_eq_self _ volume]
    have he := test_inverse φ 0
    simpa only [phase_eq_exp, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      using! he
  have hw := window_limit (p := 3/2) (by norm_num) hm hφ hb (root_envelope (𝓕 φ)) ht
  rw [hint] at hw
  simp only [root_model_convolution hi (hs.continuous.integrable_of_hasCompactSupport hc)]
  exact hw

private theorem root_weight_quotient :
    Tendsto (fun t : ℝ => edgeWeight t / t ^ 2) atTop (𝓝 0) := by
  have h := (rayWeight_ratio (3/2) 1).mul
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  unfold edgeWeight rayWeight
  rw [max_eq_left (sub_nonneg.mpr ht.le), show 1+(t-1) = t by ring,
    show -(1/2 : ℝ) = 3/2 - ((2:ℕ) : ℝ) by norm_num,
    Real.rpow_sub ht0, Real.rpow_natCast]
  have hn := (Real.rpow_pos_of_pos ht0 (3/2 : ℝ)).ne'
  field_simp

private theorem root_osc_neg (f : ℝ → ℂ) (y : ℝ) : rootOsc f y = 𝓕 f (-y) := by
  rw [rootOsc, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [phase_eq_exp, K, smul_eq_mul]
  push_cast
  ring_nf

/-- Twice continuous differentiability suffices for a negligible remainder. -/
theorem root_smooth_wave {f : ℝ → ℂ} (hs : HasCompactSupport f) (hd : ContDiff ℝ 2 f) :
    Tendsto (fun y => (edgeWeight y : ℂ) * rootOsc f y) atTop (𝓝 0) := by
  have hd1 : ContDiff ℝ 1 (deriv f) := hd.deriv'
  have hi : Integrable f := hd.continuous.integrable_of_hasCompactSupport hs
  have hi1 : Integrable (deriv f) :=
    hd1.continuous.integrable_of_hasCompactSupport hs.deriv
  have hi2 : Integrable (deriv (deriv f)) :=
    hd1.continuous_deriv_one.integrable_of_hasCompactSupport hs.deriv.deriv
  have ht : Tendsto (𝓕 (deriv (deriv f))) atBot (𝓝 0) :=
    (Real.zero_at_infty_fourier _).mono_left atBot_le_cocompact
  rw [Real.fourier_deriv hi1 (hd1.differentiable one_ne_zero) hi2,
    Real.fourier_deriv hi (hd.differentiable (by norm_num)) hi1] at ht
  let a : ℂ := 2 * Real.pi * Complex.I
  have ha : a ≠ 0 := by
    unfold a
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h := root_weight_quotient.ofReal.mul ((ht.comp tendsto_neg_atTop_atBot).div_const (a ^ 2))
  rw [Complex.ofReal_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht0
  rw [root_osc_neg]
  simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    smul_eq_mul]
  change ↑(edgeWeight t) / (t:ℂ)^2 * (a * -t * (a * -t * 𝓕 f (-t)) / a^2) =
    ↑(edgeWeight t) * 𝓕 f (-t)
  have htne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  field_simp

theorem root_center_shift (H : ℂ → ℂ) (χ : ℝ → ℂ) (b y : ℝ) :
    phase (-y) b * windowFourier (fun x => H (Complex.sqrt ((b:ℂ) - x))) χ y =
      rootOsc (fun x => χ (x + b) * H (Complex.sqrt (-(x:ℂ)))) y := by
  unfold windowFourier rootOsc
  rw [← integral_const_mul, ← integral_add_right_eq_self _ b]
  apply integral_congr_ae
  filter_upwards with x
  simp only [phase_eq_exp, Complex.ofReal_add, Complex.ofReal_neg,
    show (b:ℂ) - (x+b : ℂ) = -(x:ℂ) by ring, ← mul_assoc, ← Complex.exp_add]
  ring_nf

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
