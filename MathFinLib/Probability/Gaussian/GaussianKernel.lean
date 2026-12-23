/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Gaussian.FeynmanKacHeatEquation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The centred Gaussian density on a finite-dimensional Euclidean space

`gaussKernel t` is the density of the centred normal law with covariance `t` times the identity on a
Euclidean space of dimension `m`. The file proves the facts that smoothing with it needs: total mass
one, the semigroup property, and the Fourier integrals of the density and of its first two
derivatives, in real form.

On the line it is Mathlib's `gaussianPDFReal` with mean zero, with a power in place of the square
root (`gaussianPDFReal_eq_gaussKernel`), and so it is `heatKernel t` of
`Probability/Gaussian/FeynmanKacHeatEquation.lean` (`heatKernel_eq_gaussKernel`).

## Main definitions

* `gaussKernel`: the centred Gaussian density with variance `t` in each direction.

## Main results

* `integral_gaussKernel`, `memLp_gaussKernel`: the density has integral one and is in `L²`.
* `memLp_gaussianPDFReal`: a normal law on the line with positive variance has a density in `L²`.
* `gaussKernel_mul`, `integral_gaussKernel_mul`: completing the square, and the semigroup property.
* `integral_exp_mul_cos`, `integral_exp_mul_sin`, `integral_exp_mul_inner_mul_cos`: the Fourier
  integrals of the Gaussian weight, without a polynomial factor and with factors of degree one and
  two.

## Tags

Gaussian density, heat kernel, semigroup property, Fourier transform, MSC 60E10, MSC 42B10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace NNReal

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The density -/

/-- The density at `x` of the centred normal law with variance `t` in each direction. -/
noncomputable def gaussKernel (t : ℝ) (x : E) : ℝ :=
  (2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (2 * t))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gaussKernel_pos {t : ℝ} (ht : 0 < t) (x : E) : 0 < gaussKernel t x := by
  unfold gaussKernel; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gaussKernel_nonneg {t : ℝ} (ht : 0 < t) (x : E) : 0 ≤ gaussKernel t x :=
  (gaussKernel_pos ht x).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gaussKernel_neg (t : ℝ) (x : E) : gaussKernel t (-x) = gaussKernel t x := by
  simp [gaussKernel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[fun_prop] lemma continuous_gaussKernel (t : ℝ) : Continuous (gaussKernel t : E → ℝ) := by
  unfold gaussKernel; fun_prop

omit [FiniteDimensional ℝ E] in
@[fun_prop] lemma measurable_gaussKernel (t : ℝ) : Measurable (gaussKernel t : E → ℝ) :=
  (continuous_gaussKernel t).measurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gaussKernel_le {t : ℝ} (ht : 0 < t) (x : E) :
    gaussKernel t x ≤ (2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

/-- The Gaussian weight is integrable. -/
lemma integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ exp (-b * ‖x‖ ^ 2)) := by
  refine .of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gaussKernel_eq (t : ℝ) : (gaussKernel t : E → ℝ) = fun x ↦
    (2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-(1 / (2 * t)) * ‖x‖ ^ 2) := by
  ext x; rw [gaussKernel]; ring_nf

/-- The density has integral one. -/
lemma integral_gaussKernel {t : ℝ} (ht : 0 < t) : ∫ x : E, gaussKernel t x = 1 := by
  rw [gaussKernel_eq, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  rw [show π / (1 / (2 * t)) = 2 * π * t by field_simp, ← rpow_add (by positivity)]
  rw [show -(Module.finrank ℝ E : ℝ) / 2 + Module.finrank ℝ E / 2 = 0 by ring, rpow_zero]

lemma integrable_gaussKernel {t : ℝ} (ht : 0 < t) : Integrable (gaussKernel t : E → ℝ) :=
  .of_integral_ne_zero (by simp [integral_gaussKernel ht])

/-- The density is square integrable. -/
lemma memLp_gaussKernel {t : ℝ} (ht : 0 < t) : MemLp (gaussKernel t : E → ℝ) 2 := by
  rw [memLp_two_iff_integrable_sq (continuous_gaussKernel t).aestronglyMeasurable]
  refine ((integrable_gaussKernel ht).const_mul ((2 * π * t) ^
    (-(Module.finrank ℝ E : ℝ) / 2))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (gaussKernel_le ht x) (gaussKernel_nonneg ht x)

/-- On the line, `gaussKernel` is the density of a normal law, moved by the mean. -/
lemma gaussianPDFReal_eq_gaussKernel (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x = gaussKernel (v : ℝ) (x - m) := by
  rw [gaussianPDFReal, gaussKernel, Module.finrank_self, norm_eq_abs, sq_abs, Nat.cast_one,
    neg_div 2 (1 : ℝ), rpow_neg (by positivity), sqrt_eq_rpow]

/-- On the line and for `t > 0`, `gaussKernel` is the heat kernel of the Feynman–Kac files. -/
lemma heatKernel_eq_gaussKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    FeynmanKacHeatEquation.heatKernel t x = gaussKernel t x := by
  rw [FeynmanKacHeatEquation.heatKernel_eq_gaussianPDFReal ht, gaussianPDFReal_eq_gaussKernel,
    Real.coe_toNNReal _ ht.le, sub_zero]

/-- A normal law with positive variance has a square integrable density. -/
lemma memLp_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : MemLp (gaussianPDFReal m v) 2 := by
  refine ((memLp_gaussKernel (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))).comp_measurePreserving
    (measurePreserving_sub_right volume m)).ae_eq (ae_of_all _ fun x ↦ ?_)
  exact (gaussianPDFReal_eq_gaussKernel m v x).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The product of two Gaussian densities, by completing the square. -/
lemma gaussKernel_mul {ε : ℝ} (hε : 0 < ε) (x y z : E) :
    gaussKernel ε (x - y) * gaussKernel ε (x - z)
      = gaussKernel (2 * ε) (y - z) * gaussKernel (ε / 2) (x - (2 : ℝ)⁻¹ • (y + z)) := by
  have h : ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2
      = 2 * ‖x - (2 : ℝ)⁻¹ • (y + z)‖ ^ 2 + ‖y - z‖ ^ 2 / 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x y,
      real_inner_comm x z, real_inner_comm y z]
    ring
  have hc : (2 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * π * (ε / 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have he : exp (-‖x - y‖ ^ 2 / (2 * ε)) * exp (-‖x - z‖ ^ 2 / (2 * ε)) =
     exp (-‖y - z‖ ^ 2 / (2 * (2 * ε))) * exp (-‖x - (2 : ℝ)⁻¹ • (y + z)‖ ^ 2 / (2 * (ε / 2))) := by
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    linarith
  simp only [gaussKernel]
  linear_combination hc * exp (-‖x - y‖ ^ 2 / (2 * ε)) * exp (-‖x - z‖ ^ 2 / (2 * ε)) +
     (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * π * (ε / 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * he

/-- The semigroup property: `∫ ψ_ε(x - y) ψ_ε(x - z) dx = ψ_{2ε}(y - z)`. -/
lemma integral_gaussKernel_mul {ε : ℝ} (hε : 0 < ε) (y z : E) :
    ∫ x, gaussKernel ε (x - y) * gaussKernel ε (x - z) = gaussKernel (2 * ε) (y - z) := by
  simp_rw [gaussKernel_mul hε, integral_const_mul]
  rw [integral_sub_right_eq_self (gaussKernel (ε / 2)), integral_gaussKernel (by positivity),
    mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasDerivAt_gaussKernel {t : ℝ} (ht : 0 < t) (w v : E) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gaussKernel t (w + r • v))
      (-(⟪w + r • v, v⟫ / t) * gaussKernel t (w + r • v)) r := by
  have h1 : HasDerivAt (fun r : ℝ ↦ w + r • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add w
  have h2 := h1.norm_sq
  have h3 := (((h2.neg).div_const (2 * t)).exp).const_mul
    ((2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  refine h3.congr_deriv ?_
  simp only [gaussKernel, Pi.neg_apply]
  field_simp

/-! ### Fourier integrals -/

/-- A polynomial weight of degree four against a Gaussian. -/
lemma integrable_poly_mul_exp {ε : ℝ} (hε : 0 < ε) :
    Integrable fun l : E ↦ (1 + ‖l‖ ^ 2) ^ 2 * exp (-ε * ‖l‖ ^ 2) := by
  refine ((integrable_exp_neg_mul_sq_norm (E := E) (half_pos hε)).const_mul
    ((1 + 4 / ε) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun l ↦ ?_)
  rw [norm_of_nonneg (by positivity)]
  have h1 : 1 + ‖l‖ ^ 2 ≤ (1 + 4 / ε) * exp (ε / 4 * ‖l‖ ^ 2) := by
    calc 1 + ‖l‖ ^ 2 ≤ (1 + 4 / ε) * (ε / 4 * ‖l‖ ^ 2 + 1) := by
          have : (1 + 4 / ε) * (ε / 4 * ‖l‖ ^ 2 + 1) = 1 + ‖l‖ ^ 2 + (ε / 4 * ‖l‖ ^ 2 + 4 / ε) := by
            field_simp; ring
          rw [this]; exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by gcongr; exact add_one_le_exp _
  calc _ ≤ ((1 + 4 / ε) * exp (ε / 4 * ‖l‖ ^ 2)) ^ 2 * exp (-ε * ‖l‖ ^ 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]; congr 2; push_cast; ring

/-- The Fourier transform of the Gaussian weight. -/
lemma integral_exp_mul_cos {ε : ℝ} (hε : 0 < ε) (w : E) :
    ∫ l : E, exp (-ε * ‖l‖ ^ 2) * cos ⟪l, w⟫
      = (2 * π) ^ Module.finrank ℝ E * gaussKernel (2 * ε) w := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := ε) (by simpa)
    Complex.I w
  have h2 := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re] at h2
  · convert h2 using 1
    · refine integral_congr_ae (ae_of_all _ fun l ↦ ?_)
      simp only [RCLike.re_eq_complex_re, Complex.exp_re]
      congr 2
      · simp [← Complex.ofReal_pow]
      · simp [← Complex.ofReal_pow, real_inner_comm]
    · have : (π / ε : ℂ) ^ (Module.finrank ℝ E / 2 : ℂ) *
          Complex.exp (Complex.I ^ 2 * ‖w‖ ^ 2 / (4 * ε)) =
          (((π / ε) ^ (Module.finrank ℝ E / 2 : ℝ) * exp (- ‖w‖ ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
        push_cast; simp
      rw [this, RCLike.re_eq_complex_re, Complex.ofReal_re, gaussKernel, ← mul_assoc]
      congr 1
      · rw [← rpow_natCast, show (2 * π) ^ (Module.finrank ℝ E : ℝ) =
          ((2 * π) ^ 2) ^ (Module.finrank ℝ E / 2 : ℝ) by
            rw [← rpow_natCast, ← rpow_mul (by positivity)]; congr 1; push_cast; ring, neg_div,
           rpow_neg (by positivity), ← div_eq_mul_inv, ← div_rpow (by positivity) (by positivity)]
        congr 1; field_simp
      · congr 2; ring
  · exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _

/-- The Fourier transform of a first derivative of the Gaussian density. -/
lemma integral_exp_mul_sin {ε : ℝ} (hε : 0 < ε) (w u : E) :
    ∫ l : E, exp (-ε * ‖l‖ ^ 2) * (⟪l, u⟫ * sin ⟪l, w⟫)
      = (2 * π) ^ Module.finrank ℝ E * (⟪w, u⟫ / (2 * ε) * gaussKernel (2 * ε) w) := by
  have hb := (integrable_poly_mul_exp (E := E) hε).const_mul ‖u‖
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun (r : ℝ) l ↦ exp (-ε * ‖l‖ ^ 2) * cos ⟪l, w + r • u⟫)
    (F' := fun (r : ℝ) l ↦ exp (-ε * ‖l‖ ^ 2) * (-sin ⟪l, w + r • u⟫ * ⟪l, u⟫))
    (x₀ := (0 : ℝ)) (s := univ) Filter.univ_mem (Filter.Eventually.of_forall fun r ↦ by fun_prop)
    ((integrable_exp_neg_mul_sq_norm hε).mono' (by fun_prop) (ae_of_all _ fun l ↦ ?_))
    (by fun_prop) (ae_of_all _ fun l r _ ↦ ?_) hb (ae_of_all _ fun l r _ ↦ ?_)).2
  · have h' := ((hasDerivAt_gaussKernel (t := 2 * ε) (by positivity) w u 0).const_mul
      ((2 * π) ^ Module.finrank ℝ E)).unique (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (integral_exp_mul_cos hε _).symm))
    simp only [zero_smul, add_zero] at h'
    rw [← neg_inj, ← integral_neg]
    calc _ = _ := integral_congr_ae (ae_of_all _ fun l ↦ by ring)
      _ = _ := h'.symm
      _ = _ := by ring
  · simpa [abs_mul] using mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  · have h1 : |⟪l, u⟫| ≤ ‖l‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have h2 : ‖l‖ ≤ (1 + ‖l‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖l‖ - 1), sq_nonneg (‖l‖ ^ 2)]
    rw [norm_mul, norm_mul, norm_neg, norm_eq_abs, norm_eq_abs, norm_eq_abs, abs_exp]
    calc _ ≤ exp (-ε * ‖l‖ ^ 2) * (1 * (‖l‖ * ‖u‖)) := by gcongr; exact abs_sin_le_one _
      _ ≤ exp (-ε * ‖l‖ ^ 2) * (1 * ((1 + ‖l‖ ^ 2) ^ 2 * ‖u‖)) := by gcongr
      _ = _ := by ring
  · have h1 : HasDerivAt (fun r : ℝ ↦ ⟪l, w + r • u⟫) ⟪l, u⟫ r := by
      simp_rw [inner_add_right, real_inner_smul_right]
      simpa using ((hasDerivAt_id r).mul_const ⟪l, u⟫).const_add ⟪l, w⟫
    exact h1.cos.const_mul _

/-- The Fourier transform of a second derivative of the Gaussian density. -/
lemma integral_exp_mul_inner_mul_cos {ε : ℝ} (hε : 0 < ε) (w u v : E) :
    ∫ l : E, exp (-ε * ‖l‖ ^ 2) * (⟪l, u⟫ * ⟪l, v⟫ * cos ⟪l, w⟫)
      = (2 * π) ^ Module.finrank ℝ E *
        ((⟪u, v⟫ / (2 * ε) - ⟪w, u⟫ * ⟪w, v⟫ / (4 * ε ^ 2)) * gaussKernel (2 * ε) w) := by
  have hb := (integrable_poly_mul_exp (E := E) hε).const_mul (‖u‖ * ‖v‖)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun (r : ℝ) l ↦ exp (-ε * ‖l‖ ^ 2) * (⟪l, u⟫ * sin ⟪l, w + r • v⟫))
    (F' := fun (r : ℝ) l ↦ exp (-ε * ‖l‖ ^ 2) * (⟪l, u⟫ * (cos ⟪l, w + r • v⟫ * ⟪l, v⟫)))
    (x₀ := (0 : ℝ)) (s := univ) Filter.univ_mem (Filter.Eventually.of_forall fun r ↦ by fun_prop)
    (((integrable_poly_mul_exp (E := E) hε).const_mul ‖u‖).mono' (by fun_prop)
      (ae_of_all _ fun l ↦ ?_))
    (by fun_prop) (ae_of_all _ fun l r _ ↦ ?_) hb (ae_of_all _ fun l r _ ↦ ?_)).2
  · have h1 : HasDerivAt (fun r : ℝ ↦ ⟪w + r • v, u⟫) ⟪v, u⟫ 0 := by
      simp_rw [inner_add_left, real_inner_smul_left]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪v, u⟫).const_add ⟪w, u⟫
    have h' := (((h1.div_const (2 * ε)).mul
      (hasDerivAt_gaussKernel (t := 2 * ε) (by positivity) w v 0)).const_mul
      ((2 * π) ^ Module.finrank ℝ E)).unique (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (integral_exp_mul_sin hε _ _).symm))
    simp only [zero_smul, add_zero] at h'
    calc _ = _ := integral_congr_ae (ae_of_all _ fun l ↦ by ring)
      _ = _ := h'.symm
      _ = _ := by rw [real_inner_comm v u]; field_simp; ring
  · have h1 : |⟪l, u⟫| ≤ ‖l‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have h2 : ‖l‖ ≤ (1 + ‖l‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖l‖ - 1), sq_nonneg (‖l‖ ^ 2)]
    rw [norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, norm_eq_abs, abs_exp]
    calc _ ≤ exp (-ε * ‖l‖ ^ 2) * ((‖l‖ * ‖u‖) * 1) := by gcongr; exact abs_sin_le_one _
      _ ≤ exp (-ε * ‖l‖ ^ 2) * (((1 + ‖l‖ ^ 2) ^ 2 * ‖u‖) * 1) := by gcongr
      _ = _ := by ring
  · have h1 : |⟪l, u⟫| ≤ ‖l‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have h3 : |⟪l, v⟫| ≤ ‖l‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have h2 : ‖l‖ * ‖l‖ ≤ (1 + ‖l‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖l‖ ^ 2)]
    rw [norm_mul, norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, norm_eq_abs, norm_eq_abs, abs_exp]
    calc _ ≤ exp (-ε * ‖l‖ ^ 2) * ((‖l‖ * ‖u‖) * (1 * (‖l‖ * ‖v‖))) := by
          gcongr; exact abs_cos_le_one _
      _ = exp (-ε * ‖l‖ ^ 2) * ((‖l‖ * ‖l‖) * (‖u‖ * ‖v‖)) := by ring
      _ ≤ exp (-ε * ‖l‖ ^ 2) * ((1 + ‖l‖ ^ 2) ^ 2 * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring
  · have h1 : HasDerivAt (fun r : ℝ ↦ ⟪l, w + r • v⟫) ⟪l, v⟫ r := by
      simp_rw [inner_add_right, real_inner_smul_right]
      simpa using ((hasDerivAt_id r).mul_const ⟪l, v⟫).const_add ⟪l, w⟫
    exact (h1.sin.const_mul _).const_mul _

end MathFinLib
