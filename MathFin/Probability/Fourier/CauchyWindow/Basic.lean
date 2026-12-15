/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Init
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Testing the lower Cauchy transform on one atom

With ordinary frequency `y` and regularization `e > 0`, testing the Cauchy kernel
`1 / (a - x + i e)` of a single point `a` against a Schwartz function `χ` at frequency `y`
equals a one-sided integral of `𝓕 χ` against a damped phase. The angular-frequency form is
in `CauchyWindowAngular`.

## Main definitions

* `CauchyWindow.K`: the constant `2 π i`.
* `CauchyWindow.phase`: the character `exp (2 π i x y)`.
* `CauchyWindow.denom`: the denominator `a - x + i e`.
* `CauchyWindow.damp`: the damping factor `exp (-2 π e (s + y))`.

## Main results

* `CauchyWindow.test_inverse`: Fourier inversion for a Schwartz function in this convention.
* `CauchyWindow.atom_test`: the one-atom identity.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Cauchy transform, Fourier transform, Schwartz function, boundary value, MSC 44A10, MSC 35R35
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.CauchyWindow
open Filter Set MeasureTheory Complex
open scoped FourierTransform Topology
noncomputable section

/-- The constant `2 π i` of the ordinary-frequency Fourier convention. -/
def K : ℂ := 2 * Real.pi * I

/-- The Fourier character `exp (2 π i x y)`. -/
def phase (y x : ℝ) : ℂ := Real.fourierChar (x * y)

theorem phase_eq_exp (y x : ℝ) : phase y x = Complex.exp (K * x * y) := by
  rw [phase, Real.fourierChar_apply, K]
  congr 1
  push_cast
  ring

@[simp] theorem phase_norm (y x : ℝ) : ‖phase y x‖ = 1 := by
  rw [phase_eq_exp, Complex.norm_exp]
  simp [K,Complex.mul_re,Complex.mul_im]

theorem phase_cont : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by
  unfold phase
  fun_prop

private theorem test_fourier (χ : SchwartzMap ℝ ℂ) (s : ℝ) :
    (∫ x, phase (-s) x * χ x) = (𝓕 χ) s := by
  change _ = (𝓕 (χ : ℝ → ℂ)) s
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_eq_exp, K, smul_eq_mul]
  push_cast
  ring_nf

theorem test_inverse (χ : SchwartzMap ℝ ℂ) (a : ℝ) :
    (∫ s, phase s a * (𝓕 χ) s) = χ a := by
  have he := χ.integrable.fourierInv_fourier_eq (𝓕 χ).integrable
    (χ.continuous.continuousAt (x:=a))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with s
  rw [phase_eq_exp, K, smul_eq_mul]
  change _ = _ * (𝓕 χ) s
  push_cast
  ring_nf

/-- The regularized Cauchy denominator `a - x + i e`. -/
def denom (e a x : ℝ) : ℂ := a - (x : ℂ) + e * I

theorem denom_lb {e : ℝ} (he : 0 < e) (a x : ℝ) : e ≤ ‖denom e a x‖ := by
  simpa [denom,abs_of_pos he] using Complex.abs_im_le_norm (denom e a x)

theorem denom_ne {e : ℝ} (he : 0 < e) (a x : ℝ) : denom e a x ≠ 0 :=
  norm_pos_iff.mp (he.trans_le (denom_lb he a x))

/-- The damping factor `exp (-2 π e (s + y))`. -/
def damp (e y s : ℝ) := Real.exp ((-2 * Real.pi * e) * (s+y))

private theorem damp_int {e : ℝ} (he : 0 < e) (y : ℝ) :
    IntegrableOn (damp e y) (Ioi (-y)) := by
  have h : -2 * Real.pi * e < 0 := by
    have hπ := Real.pi_pos
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hπ) he
  have hi := (integrableOn_exp_mul_Ioi h (-y)).mul_const (Real.exp ((-2 * Real.pi * e)*y))
  unfold damp IntegrableOn
  simpa only [mul_add, Real.exp_add] using hi

private theorem cexp_split (e a x y s : ℝ) :
    Complex.exp (K * denom e a x * (s+y : ℝ)) =
      (damp e y s : ℂ) * phase (s+y) a * phase (-(s+y)) x := by
  rw [phase_eq_exp,phase_eq_exp,damp,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold K denom
  push_cast
  linear_combination (2*(Real.pi:ℂ)*e*(s+y)) * Complex.I_sq

private theorem atom_resolvent {e : ℝ} (he : 0 < e) (a x y : ℝ) :
    (-K) * (∫ s in Ioi (-y), Complex.exp (K * denom e a x * (s+y : ℝ))) =
      (denom e a x)⁻¹ := by
  have hk : K ≠ 0 := by simp [K,Real.pi_ne_zero]
  have hd : (K * denom e a x).re < 0 := by
    simp [K,denom,Complex.mul_re,Complex.mul_im]
    positivity
  simp_rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [integral_mul_const, integral_exp_mul_complex_Ioi hd]
  rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg]
  have ha := denom_ne he a x
  field_simp

theorem phase_add (s y a : ℝ) :
    phase (s+y) a = phase s a * phase y a := by
  simp only [phase_eq_exp, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem damp_le {e y s : ℝ} (he : 0 ≤ e) (hs : -y < s) :
    damp e y s ≤ 1 := by
  have h : -2 * Real.pi * e ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      Real.pi_pos.le) he
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h (by linarith))

/-- For `e > 0`, testing the Cauchy kernel of a single point `a` against a Schwartz function
equals a one-sided Fourier integral. -/
theorem atom_test (χ : SchwartzMap ℝ ℂ) {e : ℝ} (he : 0 < e) (y a : ℝ) :
    (∫ x, phase y x * χ x / denom e a x) =
      -K * ∫ s in Ioi (-y), (damp e y s : ℂ) * phase (s+y) a * (𝓕 χ) s := by
  let H := fun x s : ℝ => phase y x * χ x * Complex.exp (K * denom e a x * (s+y : ℝ))
  have hi : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Ioi (-y)))) := by
    apply (χ.integrable.norm.mul_prod (damp_int he y)).mono'
    · exact (show Continuous (Function.uncurry H) by
        simp only [H, Function.uncurry, phase_eq_exp, denom]; fun_prop).aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.uncurry,H,cexp_split,norm_mul,phase_norm,one_mul,mul_one,
        Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ damp e y p.2 from (Real.exp_pos _).le)]
      exact le_rfl
  have hx (x : ℝ) : phase y x * χ x / denom e a x = -K * ∫ s in Ioi (-y), H x s := by
    unfold H
    rw [integral_const_mul, mul_left_comm,atom_resolvent he,div_eq_mul_inv]
  have hs (s : ℝ) : (∫ x, H x s) =
      (damp e y s : ℂ) * phase (s+y) a * (𝓕 χ) s := by
    rw [← test_fourier, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hp : phase y x * phase (-(s+y)) x = phase (-s) x := by
      rw [← phase_add,show y+ -(s+y) = -s by ring]
    unfold H
    rw [cexp_split,← hp]
    ring
  simp_rw [hx]
  rw [integral_const_mul, integral_integral_swap hi]
  simp_rw [hs]

end
end MathFin.BlackScholes.AmericanPut.Hyper.CauchyWindow
