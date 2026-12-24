/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.Tauberian.Data
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Tactic.Polynomial.Basic

/-!
# Test functions with nonnegative Fourier transform concentrated on an interval

For an interval `(a, b)` and `ε > 0` there is a smooth compactly supported `χ` whose Fourier
transform is real, nonnegative, integrable, of total mass one, and has mass less than `ε` outside
`(a, b)`. These are the kernels used to average the edge signal.

## Main results

* `edge_test`: existence of such a test function `χ` with Fourier transform `K`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Fourier transform, test function, approximate identity, Tauberian theorem, MSC 44A10, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexConjugate Convolution
noncomputable section

/-! # Localized nonnegative band-limited tests

The Fourier transform of the self-convolution of a real even bump is
nonnegative. Its mass is finite by rapid decay and positive by continuity at
zero. Normalize, dilate and modulate to concentrate inside any open interval.
-/

/-- There is a smooth compactly supported test with a nonnegative Fourier transform of mass one. -/
theorem exists_smooth_compactSupport_fourier_nonneg :
    ∃ (χ : ℝ → ℂ) (K : ℝ → ℝ), HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
      (∀ u : ℝ, 𝓕 χ u = (K u : ℂ)) ∧ (∀ u : ℝ, 0 ≤ K u) ∧ Integrable K ∧
      (∫ u, K u) = 1 := by
  have bump_real_fourier (φ : ContDiffBump (0:ℝ)) (u : ℝ) :
      let f := fun t => (φ.normed volume t : ℂ)
      conj (𝓕 f u) = 𝓕 f u := by
    dsimp
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj,
      ← integral_neg_eq_self (fun t : ℝ =>
        Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) •
          (φ.normed volume t : ℂ)) volume]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, φ.normed_neg]
    push_cast
    ring_nf
  let φ : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f := fun t => (φ.normed volume t : ℂ)
  have fs : HasCompactSupport f :=
    φ.hasCompactSupport_normed.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have fd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp φ.contDiff_normed
  have fi : Integrable f := fd.continuous.integrable_of_hasCompactSupport fs
  let g := f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f
  have gs : HasCompactSupport g := fs.convolution _ fs
  have gd : ContDiff ℝ ∞ g :=
    fs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) fi.locallyIntegrable fd
  have gr (u : ℝ) : 𝓕 g u = (‖𝓕 f u‖^2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, bump_real_fourier φ u]
    exact Real.fourier_mul_convolution_eq fi fi u
  have gz : 𝓕 g 0 = 1 := by
    rw [gr, Real.fourier_real_eq_integral_exp_smul]
    simp [f, integral_complex_ofReal, φ.integral_normed]
  have hcoe := SchwartzMap.fourier_coe (gs.toSchwartzMap gd)
  have gi : Integrable (𝓕 g) := by
    rw [← show 𝓕 (gs.toSchwartzMap gd) = 𝓕 g from hcoe]
    exact (𝓕 (gs.toSchwartzMap gd)).integrable
  have gc : Continuous (𝓕 g) := by
    rw [← show 𝓕 (gs.toSchwartzMap gd) = 𝓕 g from hcoe]
    exact (𝓕 (gs.toSchwartzMap gd)).continuous
  let m := ∫ u, ‖𝓕 g u‖
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero gc.norm gi.norm
    (fun u => norm_nonneg _) (x := 0) (by simp [gz])
  refine ⟨fun t => (m⁻¹ : ℝ) * g t, fun u => m⁻¹ * ‖𝓕 g u‖, ?_,
    contDiff_const.mul gd, ?_, fun u => mul_nonneg (by positivity) (norm_nonneg _),
    gi.norm.const_mul _, ?_⟩
  · exact gs.mul_left (f := fun _ => ((m⁻¹ : ℝ) : ℂ))
  · intro u
    rw [Complex.ofReal_mul, gr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), ← gr]
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul, smul_eq_mul, mul_left_comm]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'

private def testShift (χ : ℝ → ℂ) (c r x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x * c : ℝ) : ℂ) * Complex.I) * χ (x / r)

private theorem testShift_fourier (χ : ℝ → ℂ) (c u : ℝ) {r : ℝ} (hr : 0 < r) :
    𝓕 (testShift χ c r) u = (r : ℂ) * 𝓕 χ (r*(u-c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← Complex.real_smul, ← abs_of_pos hr, ← Measure.integral_comp_div]
  simp only [abs_of_pos hr]
  apply integral_congr_ae
  filter_upwards with x
  simp only [testShift, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← add_mul, ← Complex.ofReal_add]
  congr 2
  field_simp
  ring

/-- Dilating an integrable kernel about a center makes its mass outside an interval small. -/
theorem exists_dilate_integral_compl_Ioo_lt {a b c ε : ℝ} (hc : c ∈ Ioo a b)
    (he : 0 < ε) {K : ℝ → ℝ} (hi : Integrable K) :
    ∃ r > 0, (∫ u in (Ioo a b)ᶜ, r * K (r * (u-c))) < ε := by
  let B (r : ℝ) := {x : ℝ | x/r + c ∈ (Ioo a b)ᶜ}
  have hB (r : ℝ) : MeasurableSet (B r) :=
    measurableSet_Ioo.compl.preimage (show Measurable (fun x : ℝ => x/r + c) by fun_prop)
  have ht : Tendsto (fun r => ∫ x, (B r).indicator K x) atTop (𝓝 0) := by
    have hz : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) := by simp
    rw [hz]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖K x‖)
      (Eventually.of_forall fun r => (hi.indicator (hB r)).aestronglyMeasurable)
      ?_ hi.norm ?_
    · exact Eventually.of_forall fun r => Eventually.of_forall fun x => by
        by_cases hx : x ∈ B r
        · simp [hx]
        · simp [hx]
    · apply Eventually.of_forall
      intro x
      have hx : Tendsto (fun r : ℝ => x/r + c) atTop (𝓝 c) := by
        simpa using ((tendsto_const_nhds (x := x)).div_atTop
          (tendsto_id (x := (atTop : Filter ℝ)))).add_const c
      apply tendsto_const_nhds.congr'
      filter_upwards [hx.eventually (isOpen_Ioo.mem_nhds hc)] with r hr
      exact (indicator_of_notMem (show x ∉ B r from not_not.mpr hr) K).symm
  obtain ⟨r, hr, hlt⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨r, hr, ?_⟩
  have hnorm : (∫ x, r * (B r).indicator K (r * (x - c))) = ∫ x, (B r).indicator K x := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun t => (B r).indicator K (r * t)) c,
      Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr), smul_eq_mul,
      mul_inv_cancel_left₀ hr.ne']
  rw [← hnorm] at hlt
  rw [← integral_indicator measurableSet_Ioo.compl]
  convert! hlt using 1
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator, B, mul_div_cancel_left₀ _ hr.ne', mul_ite]

/-- For `a < b` and `ε > 0` there is a smooth compactly supported `χ` whose Fourier transform is
a real function `K ≥ 0`, integrable with `∫ K = 1` and with mass less than `ε` outside
`(a, b)`. -/
theorem edge_test {a b ε : ℝ} (hab : a < b) (he : 0 < ε) :
    ∃ (χ : ℝ → ℂ) (K : ℝ → ℝ), HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
      (∀ u : ℝ, 𝓕 χ u = (K u : ℂ)) ∧ (∀ u : ℝ, 0 ≤ K u) ∧ Integrable K ∧
      (∫ u, K u) = 1 ∧ (∫ u in (Ioo a b)ᶜ, K u) < ε := by
  obtain ⟨χ, K, hs, hd, hf, hp, hi, hm⟩ := exists_smooth_compactSupport_fourier_nonneg
  obtain ⟨c, hca, hcb⟩ := exists_between hab
  obtain ⟨r, hr, hsmall⟩ := exists_dilate_integral_compl_Ioo_lt
    (show c ∈ Ioo a b from ⟨hca, hcb⟩) he hi
  have hnorm : (∫ x, r * K (r * (x - c))) = ∫ x, K x := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun t => K (r * t)) c,
      Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr), smul_eq_mul,
      mul_inv_cancel_left₀ hr.ne']
  refine ⟨testShift χ c r, fun u => r * K (r * (u-c)), ?_, ?_, ?_,
    fun u => mul_nonneg hr.le (hp _), ?_, hnorm.trans hm, hsmall⟩
  · have hχ : HasCompactSupport (fun x => χ (x/r)) := by
      simp only [div_eq_mul_inv]
      exact hs.comp_homeomorph (Homeomorph.mulRight₀ _ (inv_ne_zero hr.ne'))
    exact hχ.mul_left (f := fun x => Complex.exp (((2 * Real.pi * x * c : ℝ) : ℂ) * Complex.I))
  · exact ((Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun x : ℝ => 2 * Real.pi * x * c) by fun_prop)).mul
        contDiff_const).cexp.mul (hd.comp (contDiff_id.div_const r))
  · intro u
    rw [testShift_fourier χ c u hr, hf, Complex.ofReal_mul]
  · exact (((integrable_comp_mul_left_iff K hr.ne').mpr hi).comp_sub_right c).const_mul r

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
