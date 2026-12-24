/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# The mean of a shifted kernel from the characteristic function

For a finite measure `m` on `ℝ` and a kernel `g`, the function `k ↦ ∫ g(x − k) dm(x)` is the
correlation of `m` with `g`. Its Fourier transform is the product of the characteristic function
of `m` and the transform of `g`, so Fourier inversion recovers it at every `k`:

  `∫ g(x − k) dm(x) = (2π)⁻¹ ∫ e^{−ivk} φ_m(v) ĝ(v) dv`, with `ĝ(v) = ∫ e^{−ivy} g(y) dy`.

The measure may have atoms and need not have a density: the kernel is continuous, so the
correlation is continuous, and the inversion holds at every point and not only almost everywhere.

## Main results

* `integral_comp_sub_eq_integral_charFun_mul`: the inversion formula.

## References

* [W. Rudin, *Real and Complex Analysis*][Rudin1987], Chapter 9

## Tags

Fourier inversion, characteristic function, convolution, MSC 60E10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped FourierTransform

/-- The correlation `k ↦ ∫ g(x − k) dm(x)` of a finite measure with a bounded continuous kernel is
continuous. -/
theorem continuous_integral_comp_sub {m : Measure ℝ} [IsFiniteMeasure m] {g : ℝ → ℂ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    Continuous fun k ↦ ∫ x, g (x - k) ∂m :=
  continuous_of_dominated (fun _ ↦ by fun_prop) (fun _ ↦ .of_forall fun _ ↦ hC _)
    (integrable_const C) (.of_forall fun _ ↦ by fun_prop)

/-- For a finite measure `m` and an integrable continuous kernel `g`, the function
`(k, x) ↦ g(x − k)` is integrable for the product of Lebesgue measure and `m`. -/
theorem integrable_comp_sub_prod {m : Measure ℝ} [IsFiniteMeasure m] {g : ℝ → ℂ}
    (hg : Continuous g) (hi : Integrable g) :
    Integrable (fun p : ℝ × ℝ ↦ g (p.2 - p.1)) (volume.prod m) := by
  refine (integrable_prod_iff' (by fun_prop)).2 ⟨.of_forall fun x ↦ hi.comp_sub_left x, ?_⟩
  simp only [integral_sub_left_eq_self (fun y ↦ ‖g y‖) volume, integrable_const]

/-- **The Fourier transform of the correlation**: for a finite measure `m` and an integrable
continuous kernel `g`, the transform of `k ↦ ∫ g(x − k) dm(x)` at `w` is the characteristic
function of `m` times `∫ e^{−ivy} g(y) dy`, both at `v = −2πw`. -/
theorem fourier_integral_comp_sub {m : Measure ℝ} [IsFiniteMeasure m] {g : ℝ → ℂ}
    (hg : Continuous g) (hi : Integrable g) (w : ℝ) :
    𝓕 (fun k ↦ ∫ x, g (x - k) ∂m) w =
      charFun m (-2 * Real.pi * w) *
        ∫ y : ℝ, Complex.exp (-((-2 * Real.pi * w : ℝ) * y * Complex.I)) * g y := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp ((-2 * Real.pi * p.1 * w : ℝ) * Complex.I) * g (p.2 - p.1)) (volume.prod m) :=
    (integrable_comp_sub_prod hg hi).bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Real.fourier_real_eq_integral_exp_smul, charFun_apply_real, ← integral_mul_const]
  simp only [smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only
  rw [← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [sub_sub_cancel, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The mean of a shifted kernel by Fourier inversion.** Let `m` be a finite measure on `ℝ`, with
characteristic function `φ_m`, and `g` a bounded, continuous and integrable kernel with transform
`ĝ(v) = ∫ e^{−ivy} g(y) dy`. If `φ_m · ĝ` is integrable, then for every `k`
`∫ g(x − k) dm(x) = (2π)⁻¹ ∫ e^{−ivk} φ_m(v) ĝ(v) dv`. -/
theorem integral_comp_sub_eq_integral_charFun_mul {m : Measure ℝ} [IsFiniteMeasure m] {g : ℝ → ℂ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (hi : Integrable g)
    (hint : Integrable fun v : ℝ ↦ charFun m v * ∫ y : ℝ, Complex.exp (-(v * y * Complex.I)) * g y)
    (k : ℝ) :
    ∫ x, g (x - k) ∂m = (2 * Real.pi)⁻¹ * ∫ v : ℝ, Complex.exp (-(v * k * Complex.I)) *
      (charFun m v * ∫ y : ℝ, Complex.exp (-(v * y * Complex.I)) * g y) := by
  have hπ : -2 * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
  have hF := funext (fourier_integral_comp_sub (m := m) hg hi)
  have h := congrFun ((continuous_integral_comp_sub (m := m) hg hC).fourierInv_fourier_eq
    (integrable_comp_sub_prod hg hi).integral_prod_left
    (hF ▸ hint.comp_mul_left' hπ)) k
  have habs : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
    rw [neg_mul, inv_neg, abs_neg, abs_of_pos (by positivity)]
  have hs := Measure.integral_comp_mul_left (fun v : ℝ ↦ Complex.exp (-(v * k * Complex.I)) *
      (charFun m v * ∫ y : ℝ, Complex.exp (-(v * y * Complex.I)) * g y)) (-2 * Real.pi)
  rw [habs, Complex.real_smul] at hs
  rw [← h, hF, Real.fourierInv_eq', ← hs]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

end MathFinLib
