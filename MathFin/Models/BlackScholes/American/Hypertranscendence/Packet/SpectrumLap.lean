/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Laplace differentiation and vertical bounds for exponentially integrable densities

For a spectrum `w`, the Laplace transform is bounded on vertical lines by the `L¹` norm of the
exponentially tilted density, is analytic for `Re z > T`, and has derivative the Laplace transform of `-x w x`.

## Main results

* `norm_lap_le`: `‖twoSidedLaplace w z‖ ≤ ∫ x, ‖exponentialTilt (Re z) w x‖`.
* `Spectrum.analytic`: `twoSidedLaplace w` is analytic at `z` for `T < Re z`.
* `Spectrum.freq`: `freq w` is again a spectrum.
* `Rep.differentiate`: if `w` represents `f`, then `freq w` represents `deriv f`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, differentiation under the integral, analyticity, spectral density,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {T ρ : ℝ} {f w : ℝ → ℂ} {z : ℂ}

private def kernel (w : ℝ → ℂ) (z : ℂ) (x : ℝ) := Complex.exp (-z*x) * w x

private theorem kernel_norm (w : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    ‖kernel w z x‖ = Real.exp (-z.re * x) * ‖w x‖ := by
  simp [kernel, Complex.norm_exp]

private theorem kernel_tilt (w : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    ‖kernel w z x‖ = ‖exponentialTilt z.re w x‖ := by
  rw [kernel_norm]
  simp [exponentialTilt, Complex.norm_exp]

/-- The Laplace transform at `z` is bounded by the `L¹` norm of the exponentialTilt at `Re z`. -/
theorem norm_lap_le (w : ℝ → ℂ) {z : ℂ} {U : ℝ} (hz : z.re = U) :
    ‖twoSidedLaplace w z‖ ≤ ∫ x, ‖exponentialTilt U w x‖ := by
  subst U
  apply (norm_integral_le_integral_norm (kernel w z)).trans_eq
  simp_rw [kernel_tilt]

private theorem kernel_bound (w : ℝ → ℂ) {a b δ : ℝ} (hδ : 0 < δ)
    (hz : a + δ < z.re ∧ z.re < b - δ) (x : ℝ) :
    ‖kernel (freq w) z x‖ ≤ (‖exponentialTilt a w x‖ + ‖exponentialTilt b w x‖) / δ := by
  have he : Real.exp (-z.re*x + δ*|x|) ≤ Real.exp (-a*x) + Real.exp (-b*x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by nlinarith [hz.1])
    · rw [abs_of_nonpos hx]
      apply le_add_of_nonneg_of_le (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by nlinarith [hz.2])
  rw [kernel_norm, freq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ hδ]
  simp only [exponentialTilt, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [← add_mul]
  have hx : δ*|x| ≤ Real.exp (δ*|x|) := by linarith [Real.add_one_le_exp (δ*|x|)]
  rw [Real.exp_add] at he
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hx (Real.exp_pos (-z.re*x)).le).trans he) (norm_nonneg (w x)))
  exact le_of_eq (by ring)

private theorem kernel_derivative (hw : Spectrum T ρ w) (hz : T < z.re) :
    Integrable (kernel (freq w) z) ∧ HasDerivAt (twoSidedLaplace w) (twoSidedLaplace (freq w) z)
      z := by
  let δ := (z.re - T) / 4
  let a := z.re - 2*δ
  let b := z.re + 2*δ
  have hδ : 0 < δ := by unfold δ; linarith
  have ha : T < a := by unfold a δ; linarith
  have hb : T < b := by unfold b; linarith
  let S := {y : ℂ | a + δ < y.re ∧ y.re < b - δ}
  have hS : S ∈ 𝓝 z := by
    rw [show S = {y : ℂ | a + δ < y.re} ∩ {y : ℂ | y.re < b - δ} by ext; simp [S]]
    apply inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show a + δ < z.re by unfold a; linarith))
    exact (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show z.re < b - δ by unfold b; linarith)
  have hc := hw.cont
  have hm (y : ℂ) : Continuous (kernel w y) := by unfold kernel; fun_prop
  have hi : Integrable (kernel w z) := by
    apply (integrable_norm_iff (hm z).aestronglyMeasurable).mp
    simp_rw [kernel_tilt]
    exact (hw.int z.re hz).norm
  have hm' : Continuous (kernel (freq w) z) := by unfold kernel freq; fun_prop
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := kernel w)
    (F' := kernel (freq w)) hS (Eventually.of_forall fun y => (hm y).aestronglyMeasurable)
    hi hm'.aestronglyMeasurable (Eventually.of_forall fun x y hy => kernel_bound w hδ hy x)
    (((hw.int a ha).norm.add (hw.int b hb).norm).div_const δ) ?_
  filter_upwards with x
  intro y _
  unfold kernel freq
  simpa only [Pi.neg_apply, neg_mul, one_mul, mul_assoc] using
    (((hasDerivAt_id' y).neg.mul_const (x : ℂ)).cexp.mul_const (w x))

theorem Spectrum.analytic (hw : Spectrum T ρ w) {z : ℂ} (hz : T < z.re) :
    AnalyticAt ℂ (twoSidedLaplace w) z := by
  have hd : DifferentiableOn ℂ (twoSidedLaplace w) {y : ℂ | T < y.re} :=
    fun _ hy => (kernel_derivative hw hy).2.differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) z hz

theorem Spectrum.freq (hw : Spectrum T ρ w) : Spectrum T ρ (Packet.freq w) := by
  refine ⟨?_, ?_, ?_⟩
  · have hc := hw.cont
    unfold Packet.freq
    fun_prop
  · intro x hx
    rw [Packet.freq, hw.below _ hx, mul_zero]
  · intro t ht
    exact (kernel_derivative (z := t) hw ht).1

theorem Rep.differentiate (hf : Rep T ρ f w) :
    Rep T ρ (_root_.deriv f) (Packet.freq w) := by
  refine ⟨hf.toSpectrum.freq, ?_⟩
  obtain ⟨A,hA⟩ := eventually_atTop.1 hf.tail
  filter_upwards [eventually_gt_atTop T, eventually_gt_atTop A] with t ht hAt
  have he : f =ᶠ[𝓝 t] (fun s : ℝ => twoSidedLaplace w s) :=
    (eventually_gt_nhds hAt).mono fun _ hs => hA _ hs.le
  exact ((kernel_derivative (z := t) hf.toSpectrum ht).2.comp_ofReal.congr_of_eventuallyEq he).deriv

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
