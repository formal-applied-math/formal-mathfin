/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic

/-!
# Testing a convolution at the sum of two rate centers

Let `w` and `v` be continuous, localized by tests `α` and `β`, with local Fourier coefficients
`a` at `x` of order `p` and `b` at `z` of order `q`. Then their convolution has coefficient
`a * b` at `x + z`, of order `p + q`.

## Main results

* `pair_limit`: for `0 ≤ p`, `0 ≤ q`, `limit p x w α a` and `limit q z v β b` give
  `limit (p + q) (x + z) (((α * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (β * v))) χ (a * b * χ (x + z))`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

convolution, Fourier coefficient, Fourier inversion, oscillatory integral,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped Convolution

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory CauchyWindow
open scoped Topology ContDiff FourierTransform Convolution
noncomputable section

variable {w v α β χ : ℝ → ℂ} {x z p q : ℝ} {a b : ℂ}

private theorem pair_fourier (f : ℝ → ℂ) (y : ℝ) :
    (𝓕 f) (-y) = ∫ u, phase y u * f u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [phase_eq_exp, K, smul_eq_mul]
  push_cast
  ring_nf

private theorem pair_wave (w α : ℝ → ℂ) (y : ℝ) :
    windowFourier w α y = (𝓕 (α * w)) (-y) := by
  rw [pair_fourier]
  simp only [windowFourier, Pi.mul_apply, mul_assoc]

private theorem pair_local_int (hw : Continuous w) (hα : Test univ α) :
    Integrable (α * w) :=
  (hα.smooth.continuous.mul hw).integrable_of_hasCompactSupport hα.compact.mul_right

private theorem pair_wave_cont (hw : Continuous w) (hα : Test univ α) :
    Continuous (windowFourier w α) := by
  have hc : Continuous (𝓕 (α * w)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (pair_local_int hw hα)
  rw [funext (pair_wave w α)]
  exact hc.comp continuous_neg

private theorem pair_weight_pos (p y : ℝ) : 0 < rayWeight p y :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _)) _

/-- The limit bounds the positive tail. On every lower ray, use the
unweighted integral bound and monotonicity of the weight. -/
private theorem pair_bound (hp : 0 ≤ p) (ha : limit p x w α a) :
    ∃ M, ∀ y, rayWeight p y * ‖phase (-y) x * windowFourier w α y‖ ≤ M := by
  unfold limit at ha
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (ha.norm.eventually_lt_const (lt_add_one ‖a‖))
  refine ⟨max (‖a‖+1) (rayWeight p Y * ∫ u, ‖α u‖ * ‖w u‖), fun y => ?_⟩
  rcases le_total Y y with hy | hy
  · apply le_max_of_le_left
    have h := (hY y hy).le
    simpa only [mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pair_weight_pos p y).le] using h
  · apply le_max_of_le_right
    have hw : rayWeight p y ≤ rayWeight p Y := by
      exact Real.rpow_le_rpow (add_nonneg zero_le_one (le_max_right _ _))
        (add_le_add le_rfl (max_le_max_right _ hy)) hp
    refine mul_le_mul hw ?_ (norm_nonneg _) (pair_weight_pos p Y).le
    rw [norm_mul, phase_norm, one_mul]
    unfold windowFourier
    apply (norm_integral_le_integral_norm _).trans_eq
    simp only [norm_mul, phase_norm, one_mul]

private theorem pair_weight_le (u : ℝ) {n : ℕ} (hn : p ≤ n) :
    rayWeight p u ≤ 2^n * (1 + ‖u‖^n) := by
  have hn' : 0 ≤ max u 0 := le_max_right _ _
  have h : max u 0 ≤ ‖u‖ := max_le (by simpa [Real.norm_eq_abs] using le_abs_self u)
    (norm_nonneg _)
  unfold rayWeight
  refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hn') hn).trans ?_
  rw [Real.rpow_natCast]
  rcases le_total ‖u‖ 1 with hu | hu
  · exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 + max u 0 ≤ 2) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · calc
      _ ≤ (2 * ‖u‖)^n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left zero_le_one

private def pairKernel (ψ : SchwartzMap ℝ ℂ) (r u : ℝ) :=
  phase (-u) r * (𝓕 ψ) (-u)

private theorem pair_kernel_int (ψ : SchwartzMap ℝ ℂ) (r p : ℝ) :
    Integrable (fun u => rayWeight p u * ‖pairKernel ψ r u‖) := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  let φ := 𝓕 ψ
  have hi : Integrable (fun u : ℝ => (2:ℝ)^n * (‖φ (-u)‖ + ‖-u‖^n * ‖φ (-u)‖)) :=
    (φ.integrable.norm.add (φ.integrable_pow_mul volume n)).comp_neg.const_mul _
  have hm : Measurable (fun u => rayWeight p u * ‖pairKernel ψ r u‖) := by
    unfold rayWeight pairKernel phase
    have hφ := (𝓕 ψ).continuous
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (mul_nonneg (pair_weight_pos _ _).le (norm_nonneg _))]
  simp only [pairKernel, norm_mul, phase_norm, one_mul, norm_neg, φ]
  exact (mul_le_mul_of_nonneg_right (pair_weight_le u hn.le) (norm_nonneg _)).trans_eq (by ring)

private theorem pair_kernel_value (ψ : SchwartzMap ℝ ℂ) (r : ℝ) :
    (∫ u, pairKernel ψ r u) = ψ r :=
  (integral_neg_eq_self (fun u : ℝ => phase u r * (𝓕 ψ) u) volume).trans (test_inverse ψ r)

/-- Fourier inversion for the spatial test. Fubini is justified by the
product of the two integrable absolute values. -/
private theorem pair_window {f : ℝ → ℂ} (hf : Integrable f) (ψ : SchwartzMap ℝ ℂ) (y : ℝ) :
    windowFourier f ψ y = ∫ u, (𝓕 ψ) (-u) * (𝓕 f) (-(y-u)) := by
  let H := fun x u : ℝ => (𝓕 ψ) (-u) * (phase (y-u) x * f x)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply (hf.norm.mul_prod (𝓕 ψ).integrable.comp_neg.norm).mono'
    · have hp : Continuous (fun z : ℝ × ℝ => phase (y-z.2) z.1) := by
        simp only [phase_eq_exp]
        fun_prop
      have hφ : Continuous (fun z : ℝ × ℝ => (𝓕 ψ) (-z.2)) :=
        (𝓕 ψ).continuous.comp continuous_snd.neg
      exact hφ.aestronglyMeasurable.mul
        (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst)
    · filter_upwards with z
      simp only [Function.uncurry, H, norm_mul, phase_norm, one_mul]
      exact (mul_comm _ _).le
  have hx (x : ℝ) : (∫ u, H x u) = phase y x * ψ x * f x := by
    rw [← pair_kernel_value ψ x, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [H, pairKernel]
    rw [sub_eq_add_neg, phase_add]
    ring
  have hu (u : ℝ) : (∫ x, H x u) = (𝓕 ψ) (-u) * (𝓕 f) (-(y-u)) := by
    rw [pair_fourier, ← integral_const_mul]
  unfold windowFourier
  simp_rw [← hx, ← hu]
  exact integral_integral_swap hi

private theorem pair_phases (x z y u : ℝ) :
    phase (-y) (x+z) =
      phase (-u) (x+z) * (phase (-(y-u)) x * phase (-(y-u)) z) := by
  simp only [phase_eq_exp]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem pair_product (hw : Integrable (α*w)) (hv : Integrable (β*v))
    (ψ : SchwartzMap ℝ ℂ) (x z y : ℝ) :
    phase (-y) (x+z) * windowFourier (((α*w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (β*v))) ψ y =
      ∫ u, pairKernel ψ (x+z) u *
        ((phase (-(y-u)) x * windowFourier w α (y-u)) * (phase (-(y-u)) z * windowFourier v β
          (y-u))) := by
  have hi : Integrable (((α*w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (β*v))) :=
    hw.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hv
  rw [pair_window hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hf : (𝓕 (((α*w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (β*v)))) (-(y-u)) =
      (𝓕 (α*w)) (-(y-u)) * (𝓕 (β*v)) (-(y-u)) :=
    Real.fourier_mul_convolution_eq hw hv _
  rw [hf, pair_wave, pair_wave, pair_phases x z y u]
  unfold pairKernel
  ring

/-- Two compactly localized rate densities contribute at the sum of their
centers, with orders adding and amplitudes multiplying. -/
theorem pair_limit (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : Continuous w) (hv : Continuous v)
    (hα : Test univ α) (hβ : Test univ β) (hc : Test univ χ)
    (ha : limit p x w α a) (hb : limit q z v β b) :
    limit (p+q) (x+z) (((α*w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (β*v))) χ (a*b*χ (x+z)) := by
  let ψ := hc.compact.toSchwartzMap hc.smooth
  let f := fun y => phase (-y) x * windowFourier w α y
  let g := fun y => phase (-y) z * windowFourier v β y
  have hf : Continuous f :=
    (phase_cont.comp (continuous_neg.prodMk continuous_const)).mul (pair_wave_cont hw hα)
  have hg : Continuous g :=
    (phase_cont.comp (continuous_neg.prodMk continuous_const)).mul (pair_wave_cont hv hβ)
  have hψ : Continuous (pairKernel ψ (x+z)) :=
    (phase_cont.comp (continuous_neg.prodMk continuous_const)).mul
      ((𝓕 ψ).continuous.comp continuous_neg)
  have hfa : Tendsto (fun y => (rayWeight p y : ℂ) * f y) atTop (𝓝 a) := by
    simpa only [limit, f, mul_assoc] using ha
  have hgb : Tendsto (fun y => (rayWeight q y : ℂ) * g y) atTop (𝓝 b) := by
    simpa only [limit, g, mul_assoc] using hb
  obtain ⟨_, hM⟩ := pair_bound hp ha
  obtain ⟨_, hN⟩ := pair_bound hq hb
  have h := window_product_limit hp hq hf.measurable hg.measurable hψ.measurable
    hM hN (pair_kernel_int ψ (x+z) (p+q)) hfa hgb
  rw [pair_kernel_value, mul_comm (ψ (x+z))] at h
  refine h.congr' (Eventually.of_forall fun y => ?_)
  dsimp only [f, g]
  rw [← pair_product (pair_local_int hw hα) (pair_local_int hv hβ), ← mul_assoc]
  rfl

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
