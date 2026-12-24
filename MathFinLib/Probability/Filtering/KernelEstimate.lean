/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Filtering.SmoothedEnergy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The kernel estimate for the Zakai equation

Along the Zakai equation with drift `b`, diffusion coefficient `σ` and observation function `g`, the
drift of the smoothed energy `‖T_ε μ‖²` is the quadratic form

`J^ε(μ) = 2 Σ_ij ⟨T_ε μ, ∂_ij T_ε (a_ij μ)⟩ - 2 Σ_i ⟨T_ε μ, ∂_i T_ε (b_i μ)⟩ + Σ_i ‖T_ε (g_i μ)‖²`

with `a = σ σᵀ / 2`. This file bounds it by a multiple of `‖T_ε |μ|‖²` that does not depend on `ε`.
No derivative of a measure is needed to state this. The form is the double integral over `μ ⊗ μ` of
the explicit kernel `zakaiKernel`, and that is the definition used here.

The proof of the estimate has three steps.

* Exchange of the two variables turns `b y` into `(b y - b z) / 2`, which the Lipschitz condition
  bounds by `‖y - z‖`.
* The symmetrised diffusion term is a term in `σ y - σ z` plus a mixed term. In Fourier variables
  the mixed term is minus a sum of squares, so it is dropped.
* A polynomial in `‖y - z‖² / ε` times `ψ_{2ε}` is at most a constant times `ψ_{4ε}`.

The form is also a Gaussian average over the frequency `l` of `fourierForm l μ`. This is what Itô's
formula gives for the drift of the squared modulus of the Fourier transform of a solution at `l`.
So the energy identity can be proved one frequency at a time, without a basis of `L²`.

## Main definitions

* `zakaiKernel`, `zakaiForm`: the kernel and the quadratic form `J^ε`. The columns of `σ` are
  indexed by `ι`, and `σ y : PiLp 2 fun _ : ι ↦ E` carries the Frobenius norm.
* `zakaiConst`: the constant `M = 2 c₁ L_b + c₂ L_σ² + C_g²`, with `c₁ = 2 ^ (1 + m / 2) / e` and
  `c₂ = 2 ^ (5 + m / 2) / e²`.
* `generatorCos`, `generatorSin`: the generator of the signal applied to `cos ⟪l, ·⟫` and
  `sin ⟪l, ·⟫`.
* `fourierForm`: the drift of `fourierEnergy l` along the Zakai equation.

## Main results

* `zakaiForm_le`: `J^ε(μ) ≤ M ‖T_ε |μ|‖²`.
* `zakaiForm_eq_fourier`: `(2π)^m J^ε(μ) = ∫ exp (-ε ‖l‖²) fourierForm l μ dl`.

## References

* [A. Calvia and G. Ferrari, *Nonlinear Filtering of Partially Observed Systems Arising in Singular
  Stochastic Optimal Control*][CalviaFerrari2022], §4

## Tags

Zakai equation, nonlinear filtering, Gaussian smoothing, energy estimate, Fourier transform,
MSC 60G35, MSC 60H15, MSC 42B10
-/

@[expose] public section

open MeasureTheory Real Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

/-- The kernel of `zakaiForm`. With `w = y - z` and `ψ = ψ_{2ε}` it is
`2 (A_y ψ(· - z))(y) + ⟪g y, g z⟫ ψ(w)`, where `A_y` is the second-order operator with drift `b y`
and diffusion coefficient `σ y`. The derivatives of `ψ` are written out. -/
noncomputable def zakaiKernel (ε : ℝ) (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (g : E → G)
    (y z : E) : ℝ :=
  (-(⟪b y, y - z⟫ / ε) + ((∑ k, ⟪σ y k, y - z⟫ ^ 2) / (4 * ε ^ 2) - ‖σ y‖ ^ 2 / (2 * ε))
    + ⟪g y, g z⟫) * gaussKernel (2 * ε) (y - z)

/-- The quadratic form `J^ε(μ)`: the drift of `‖T_ε μ‖²` along the Zakai equation with drift `b`,
diffusion coefficient `σ` (given by its columns) and observation function `g`. -/
noncomputable def zakaiForm (ε : ℝ) (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (g : E → G)
    (μ : SignedMeasure E) : ℝ :=
  ∫ᵛ y, ∫ᵛ z, zakaiKernel ε b σ g y z ∂<•μ ∂<•μ

/-- The constant of the kernel estimate in dimension `m`, for the Lipschitz constants `Lb` of the
drift and `Lσ` of the diffusion coefficient and the bound `Cg` of the observation function. -/
noncomputable def zakaiConst (m : ℕ) (Lb Lσ Cg : ℝ) : ℝ :=
  2 ^ (2 + m / 2 : ℝ) / exp 1 * Lb + 2 ^ (5 + m / 2 : ℝ) / exp 1 ^ 2 * Lσ ^ 2 + Cg ^ 2

section weights
variable {κ : Measure E} [IsFiniteMeasure κ] {s : E → ℝ}

/-- The mixed second-order term has a sign. -/
private lemma integral_mixed_nonpos (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {v : E → E} (hv : Measurable v) {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C) :
    ∫ p, s p.1 * s p.2 * ((⟪v p.1, p.1 - p.2⟫ * ⟪v p.2, p.1 - p.2⟫ / (4 * ε ^ 2)
      - ⟪v p.1, v p.2⟫ / (2 * ε)) * gaussKernel (2 * ε) (p.1 - p.2)) ∂(κ.prod κ) ≤ 0 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hbd (l y : E) : |⟪l, v y⟫| ≤ ‖l‖ * C :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact hC y)
  have h (l : E) := integral_prod_cos (κ := κ) hs hs1 (f := fun y ↦ ⟪l, v y⟫)
    (h := fun y ↦ ⟪l, v y⟫) (by fun_prop) (by fun_prop) (hbd l) (hbd l) l
  have key : (2 * π) ^ Module.finrank ℝ E * -∫ p, s p.1 * s p.2 *
        ((⟪v p.1, p.1 - p.2⟫ * ⟪v p.2, p.1 - p.2⟫ / (4 * ε ^ 2)
          - ⟪v p.1, v p.2⟫ / (2 * ε)) * gaussKernel (2 * ε) (p.1 - p.2)) ∂(κ.prod κ)
      = ∫ l, exp (-ε * ‖l‖ ^ 2) * ((∫ y, s y * (⟪l, v y⟫ * cos ⟪l, y⟫) ∂κ) ^ 2
          + (∫ y, s y * (⟪l, v y⟫ * sin ⟪l, y⟫) ∂κ) ^ 2) := by
    simp only [← sq] at h
    simp_rw [← h, ← integral_const_mul (exp _), mul_left_comm (exp _) (s _ * s _)]
    rw [← integral_form_swap hs hs1 (by unfold Function.uncurry; fun_prop)
      ((integrable_poly_mul_exp (E := E) hε).const_mul (C ^ 2))]
    · simp_rw [integral_exp_mul_inner_mul_cos hε]
      rw [← integral_neg, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      simp only [real_inner_comm (v p.1) (p.1 - p.2), real_inner_comm (v p.2) (p.1 - p.2)]
      ring
    · intro l p
      have h2 : ‖l‖ * ‖l‖ ≤ (1 + ‖l‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖l‖ ^ 2)]
      rw [abs_mul, abs_exp, abs_mul, abs_mul]
      calc _ ≤ exp (-ε * ‖l‖ ^ 2) * ((‖l‖ * C) * (‖l‖ * C) * 1) := by
            gcongr
            · exact hbd _ _
            · exact hbd _ _
            · exact abs_cos_le_one _
        _ = exp (-ε * ‖l‖ ^ 2) * ((‖l‖ * ‖l‖) * C ^ 2) := by ring
        _ ≤ exp (-ε * ‖l‖ ^ 2) * ((1 + ‖l‖ ^ 2) ^ 2 * C ^ 2) := by gcongr
        _ = _ := by ring
  have h0 : 0 ≤ ∫ l, exp (-ε * ‖l‖ ^ 2) * ((∫ y, s y * (⟪l, v y⟫ * cos ⟪l, y⟫) ∂κ) ^ 2
          + (∫ y, s y * (⟪l, v y⟫ * sin ⟪l, y⟫) ∂κ) ^ 2) :=
    integral_nonneg fun l ↦ by positivity
  rw [← key] at h0
  have := nonneg_of_mul_nonneg_right h0 (by positivity : 0 < (2 * π) ^ Module.finrank ℝ E)
  linarith

end weights

section kernel
variable {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E} {g : E → G} {ε Kb Kσ Cg : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Doubling the variance frees the factor `exp (-‖w‖² / (8 ε))`. -/
private lemma gaussKernel_two_mul {ε : ℝ} (hε : 0 < ε) (w : E) :
    gaussKernel (2 * ε) w = 2 ^ (Module.finrank ℝ E / 2 : ℝ) * exp (-(‖w‖ ^ 2 / (8 * ε)))
      * gaussKernel (2 * (2 * ε)) w := by
  have h1 : (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
      = 2 ^ (Module.finrank ℝ E / 2 : ℝ) *
        (2 * π * (2 * (2 * ε))) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [show 2 * π * (2 * (2 * ε)) = 2 * (2 * π * (2 * ε)) by ring,
      mul_rpow (x := 2) (by positivity) (by positivity), ← mul_assoc (2 ^ _), ← rpow_add two_pos]
    rw [show (Module.finrank ℝ E / 2 : ℝ) + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring, rpow_zero,
      one_mul]
  have h2 : exp (-‖w‖ ^ 2 / (2 * (2 * ε)))
      = exp (-(‖w‖ ^ 2 / (8 * ε))) * exp (-‖w‖ ^ 2 / (2 * (2 * (2 * ε)))) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [gaussKernel, gaussKernel, h1, h2]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The kernel absorbs a quadratic polynomial. -/
private lemma quad_mul_gaussKernel_le {ε : ℝ} (hε : 0 < ε) (w : E) :
    (1 + ‖w‖ ^ 2) * gaussKernel (2 * ε) w
    ≤ (1 + 4 * ε) * (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  have h1 : 1 + ‖w‖ ^ 2 ≤ (1 + 4 * ε) * exp (‖w‖ ^ 2 / (4 * ε)) := by
    calc 1 + ‖w‖ ^ 2 ≤ (1 + 4 * ε) * (‖w‖ ^ 2 / (4 * ε) + 1) := by
          have : (1 + 4 * ε) * (‖w‖ ^ 2 / (4 * ε) + 1)
              = 1 + ‖w‖ ^ 2 + (‖w‖ ^ 2 / (4 * ε) + 4 * ε) := by field_simp; ring
          rw [this]; exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by gcongr; exact add_one_le_exp _
  have h2 : exp (‖w‖ ^ 2 / (4 * ε)) * gaussKernel (2 * ε) w
      = (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [gaussKernel, mul_left_comm, ← exp_add,
      show ‖w‖ ^ 2 / (4 * ε) + -‖w‖ ^ 2 / (2 * (2 * ε)) = 0 by ring, exp_zero, mul_one]
  calc _ ≤ (1 + 4 * ε) * exp (‖w‖ ^ 2 / (4 * ε)) * gaussKernel (2 * ε) w :=
        mul_le_mul_of_nonneg_right h1 (gaussKernel_nonneg (by positivity) _)
    _ = _ := by rw [mul_assoc, h2]

private lemma measurable_zakaiKernel (hb : Measurable b) (hσ : Measurable σ) (hg : Measurable g) :
    Measurable (Function.uncurry (zakaiKernel ε b σ g)) := by
  have h (k : ι) : Measurable fun y ↦ σ y k := by fun_prop
  unfold Function.uncurry zakaiKernel
  fun_prop

omit [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The kernel is bounded when the coefficients are. -/
lemma exists_zakaiKernel_bound (hε : 0 < ε) (hb : ∀ x, ‖b x‖ ≤ Kb) (hσ : ∀ x, ‖σ x‖ ≤ Kσ)
    (hg : ∀ x, ‖g x‖ ≤ Cg) : ∃ C, ∀ y z, |zakaiKernel ε b σ g y z| ≤ C := by
  have hb0 : 0 ≤ Kb := (norm_nonneg _).trans (hb 0)
  have hσ0 : 0 ≤ Kσ := (norm_nonneg _).trans (hσ 0)
  have hg0 : 0 ≤ Cg := (norm_nonneg _).trans (hg 0)
  have hquad := quad_mul_gaussKernel_le (E := E) hε
  set c : ℝ := (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(Kb / ε + (Kσ ^ 2 / (4 * ε ^ 2) + Kσ ^ 2 / (2 * ε)) + Cg * Cg) * ((1 + 4 * ε) * c),
    fun y z ↦ ?_⟩
  set w := y - z
  have hw : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
  have h1 : |⟪b y, w⟫ / ε| ≤ Kb / ε * (1 + ‖w‖ ^ 2) := by
    rw [abs_div, abs_of_pos hε, div_mul_eq_mul_div]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hb y)
  have hsum : ∑ k, ⟪σ y k, w⟫ ^ 2 ≤ Kσ ^ 2 * ‖w‖ ^ 2 := by
    calc _ ≤ ∑ k, ‖σ y k‖ ^ 2 * ‖w‖ ^ 2 := by
          gcongr with k
          rw [← mul_pow, ← sq_abs]
          gcongr
          exact abs_real_inner_le_norm _ _
      _ = ‖σ y‖ ^ 2 * ‖w‖ ^ 2 := by rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
      _ ≤ _ := by gcongr; exact hσ y
  have h2 : |(∑ k, ⟪σ y k, w⟫ ^ 2) / (4 * ε ^ 2)| ≤ Kσ ^ 2 / (4 * ε ^ 2) * (1 + ‖w‖ ^ 2) := by
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div]
    gcongr
    nlinarith [sq_nonneg Kσ]
  have h3 : |‖σ y‖ ^ 2 / (2 * ε)| ≤ Kσ ^ 2 / (2 * ε) * (1 + ‖w‖ ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ Kσ ^ 2 / (2 * ε) * 1 := by rw [mul_one]; gcongr; exact hσ y
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have h4 : |⟪g y, g z⟫| ≤ Cg * Cg * (1 + ‖w‖ ^ 2) := by
    calc _ ≤ Cg * Cg * 1 := by
          rw [mul_one]
          exact (abs_real_inner_le_norm _ _).trans (by gcongr <;> exact hg _)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  rw [zakaiKernel, abs_mul, abs_of_pos (gaussKernel_pos (by positivity) _)]
  calc _ ≤ ((Kb / ε + (Kσ ^ 2 / (4 * ε ^ 2) + Kσ ^ 2 / (2 * ε)) + Cg * Cg) * (1 + ‖w‖ ^ 2))
        * gaussKernel (2 * ε) w := by
        refine mul_le_mul_of_nonneg_right ?_ (gaussKernel_nonneg (by positivity) _)
        refine (abs_add_le _ _).trans ?_
        rw [add_mul, add_mul, add_mul]
        refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) h4
        · rwa [abs_neg]
        · exact (abs_sub _ _).trans (add_le_add h2 h3)
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hquad w) (by positivity)

/-- The form as a double integral against the total variation. -/
lemma zakaiForm_eq (hb : Measurable b) (hσ : Measurable σ) (hg : Measurable g)
    {C : ℝ} (hC : ∀ y z, |zakaiKernel ε b σ g y z| ≤ C) {μ : SignedMeasure E} {s : E → ℝ}
    (hsm : Measurable s) (hs1 : ∀ x, |s x| = 1)
    (hs : ∀ f : E → ℝ, ∫ᵛ x, f x ∂<•μ = ∫ x, s x * f x ∂μ.totalVariation) :
    zakaiForm ε b σ g μ = ∫ p, s p.1 * s p.2 * zakaiKernel ε b σ g p.1 p.2
      ∂(μ.totalVariation.prod μ.totalVariation) := by
  have hm := measurable_zakaiKernel (ε := ε) hb hσ hg
  simp_rw [zakaiForm, hs]
  rw [integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  · refine Integrable.of_bound ?_ C (ae_of_all _ fun p ↦ ?_)
    · exact (((hsm.comp measurable_fst).mul (hsm.comp measurable_snd)).mul hm).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, hs1, hs1, one_mul, one_mul]
      exact hC _ _

end kernel

omit [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symmetrised kernel splits into a mixed term and a remainder that sees increments only. -/
private lemma abs_symm_zakaiKernel_sub_le {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E} {g : E → G}
    {Lb Lσ : ℝ≥0} {Cg ε : ℝ} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (hg : ∀ x, ‖g x‖ ≤ Cg) (hε : 0 < ε) (y z : E) :
    |(zakaiKernel ε b σ g y z + zakaiKernel ε b σ g z y) / 2
        - ∑ k, (⟪σ y k, y - z⟫ * ⟪σ z k, y - z⟫ / (4 * ε ^ 2) - ⟪σ y k, σ z k⟫ / (2 * ε))
          * gaussKernel (2 * ε) (y - z)|
      ≤ (2 ^ (2 + Module.finrank ℝ E / 2 : ℝ) / exp 1 * Lb
          + 2 ^ (5 + Module.finrank ℝ E / 2 : ℝ) / exp 1 ^ 2 * Lσ ^ 2)
            * gaussKernel (2 * (2 * ε)) (y - z)
        + Cg ^ 2 * gaussKernel (2 * ε) (y - z) := by
  have hg0 : 0 ≤ Cg := (norm_nonneg _).trans (hg 0)
  set w := y - z with hw
  set ψ := gaussKernel (2 * ε) w with hψ
  set r := ‖w‖ ^ 2 / (8 * ε) with hr
  have hr0 : 0 ≤ r := by positivity
  have hψ0 : 0 < ψ := gaussKernel_pos (by positivity) _
  have h4 : 0 < gaussKernel (2 * (2 * ε)) w := gaussKernel_pos (by positivity) _
  set D := σ y - σ z with hD
  have hDn : ‖D‖ ≤ Lσ * ‖w‖ := hσ.norm_sub_le y z
  have hbn : ‖b y - b z‖ ≤ Lb * ‖w‖ := hb.norm_sub_le y z
  have hw2 : ‖w‖ ^ 2 = 8 * ε * r := by rw [hr]; field_simp
  have hnorm (u : PiLp 2 fun _ : ι ↦ E) : ‖u‖ ^ 2 = ∑ k, ⟪u k, u k⟫ := by
    simp_rw [PiLp.norm_sq_eq_of_L2, real_inner_self_eq_norm_sq]
  -- the algebra
  have halg : (zakaiKernel ε b σ g y z + zakaiKernel ε b σ g z y) / 2
        - ∑ k, (⟪σ y k, w⟫ * ⟪σ z k, w⟫ / (4 * ε ^ 2) - ⟪σ y k, σ z k⟫ / (2 * ε)) * ψ
      = (-(⟪b y - b z, w⟫ / (2 * ε)) + ((∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2)
          - ‖D‖ ^ 2 / (2 * ε)) / 2 + ⟪g y, g z⟫) * ψ := by
    have hz : z - y = -w := by rw [hw, neg_sub]
    have h1 : ∑ k, ⟪D k, w⟫ ^ 2 = ∑ k, ⟪σ y k, w⟫ ^ 2 + ∑ k, ⟪σ z k, w⟫ ^ 2
        - 2 * ∑ k, ⟪σ y k, w⟫ * ⟪σ z k, w⟫ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hD, PiLp.sub_apply, inner_sub_left]; ring
    have h2 : ‖D‖ ^ 2 = ‖σ y‖ ^ 2 + ‖σ z‖ ^ 2 - 2 * ∑ k, ⟪σ y k, σ z k⟫ := by
      rw [hnorm, hnorm, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hD, PiLp.sub_apply, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (σ y k) (σ z k)]; ring
    have h3 : ∑ k, (⟪σ y k, w⟫ * ⟪σ z k, w⟫ / (4 * ε ^ 2) - ⟪σ y k, σ z k⟫ / (2 * ε)) * ψ
        = ((∑ k, ⟪σ y k, w⟫ * ⟪σ z k, w⟫) / (4 * ε ^ 2)
          - (∑ k, ⟪σ y k, σ z k⟫) / (2 * ε)) * ψ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
    rw [h3, h1, h2, zakaiKernel, zakaiKernel, hz, gaussKernel_neg, ← hw, ← hψ]
    simp only [inner_neg_right, neg_sq, inner_sub_left, real_inner_comm (g y) (g z)]
    field_simp
    ring
  rw [halg, abs_mul, abs_of_pos hψ0]
  -- the three bounds
  have hb1 : |⟪b y - b z, w⟫ / (2 * ε)| ≤ Lb * (4 * r) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ε), div_le_iff₀ (by positivity)]
    calc _ ≤ ‖b y - b z‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ Lb * ‖w‖ * ‖w‖ := by gcongr
      _ = Lb * ‖w‖ ^ 2 := by ring
      _ = _ := by rw [hw2]; ring
  have hs1 : (∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2) ≤ Lσ ^ 2 * (16 * r ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ k, ‖D k‖ ^ 2 * ‖w‖ ^ 2 := by
          gcongr with k
          rw [← mul_pow, ← sq_abs]
          gcongr
          exact abs_real_inner_le_norm _ _
      _ = ‖D‖ ^ 2 * ‖w‖ ^ 2 := by rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
      _ ≤ (Lσ * ‖w‖) ^ 2 * ‖w‖ ^ 2 := by gcongr
      _ = Lσ ^ 2 * (‖w‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [hw2]; ring
  have hs2 : ‖D‖ ^ 2 / (2 * ε) ≤ Lσ ^ 2 * (4 * r) := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (Lσ * ‖w‖) ^ 2 := by gcongr
      _ = Lσ ^ 2 * ‖w‖ ^ 2 := by ring
      _ = _ := by rw [hw2]; ring
  have hs1' : 0 ≤ (∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2) := by positivity
  have hs2' : 0 ≤ ‖D‖ ^ 2 / (2 * ε) := by positivity
  have hg1 : |⟪g y, g z⟫| ≤ Cg ^ 2 := by
    rw [sq]; exact (abs_real_inner_le_norm _ _).trans (by gcongr <;> exact hg _)
  -- absorb the polynomials
  have hψr : ψ = 2 ^ (Module.finrank ℝ E / 2 : ℝ) * exp (-r) * gaussKernel (2 * (2 * ε)) w :=
    gaussKernel_two_mul hε w
  set c : ℝ := 2 ^ (Module.finrank ℝ E / 2 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hexp (r : ℝ) : 4 * r * exp (-r) ≤ 4 / exp 1 := by
    have h := add_one_le_exp (r - 1)
    rw [exp_sub, le_div_iff₀ (exp_pos _)] at h
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (exp_pos _)]
    linarith
  have hexp2 : 16 * r ^ 2 * exp (-r) ≤ 64 / exp 1 ^ 2 := by
    have h2 : (4 * (r / 2) * exp (-(r / 2))) ^ 2 ≤ (4 / exp 1) ^ 2 := by
      gcongr; exact hexp _
    have h3 : exp (-(r / 2)) ^ 2 = exp (-r) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, h3, div_pow] at h2
    calc _ = 4 * ((4 * (r / 2)) ^ 2 * exp (-r)) := by ring
      _ ≤ 4 * (4 ^ 2 / exp 1 ^ 2) := by gcongr
      _ = _ := by ring
  have p1 : 4 * r * ψ ≤ c * (4 / exp 1) * gaussKernel (2 * (2 * ε)) w := by
    calc _ = c * (4 * r * exp (-r)) * gaussKernel (2 * (2 * ε)) w := by rw [hψr]; ring
      _ ≤ _ := by gcongr; exact hexp _
  have p2 : 16 * r ^ 2 * ψ ≤ c * (64 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w := by
    calc _ = c * (16 * r ^ 2 * exp (-r)) * gaussKernel (2 * (2 * ε)) w := by rw [hψr]; ring
      _ ≤ _ := by gcongr
  have p3 : 4 * r * ψ ≤ c * (64 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w := by
    refine p1.trans ?_
    have : 4 / exp 1 ≤ 64 / exp 1 ^ 2 := by
      rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
      nlinarith [exp_one_lt_d9, exp_pos 1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc0.le) h4.le
  have hsd : |((∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2) - ‖D‖ ^ 2 / (2 * ε)) / 2| * ψ
      ≤ Lσ ^ 2 * (c * (32 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w) := by
    have q1 : (∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2) * ψ
        ≤ Lσ ^ 2 * (c * (64 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w) := by
      calc _ ≤ Lσ ^ 2 * (16 * r ^ 2) * ψ := by gcongr
        _ = Lσ ^ 2 * (16 * r ^ 2 * ψ) := by ring
        _ ≤ _ := by gcongr
    have q2 : ‖D‖ ^ 2 / (2 * ε) * ψ
        ≤ Lσ ^ 2 * (c * (64 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w) := by
      calc _ ≤ Lσ ^ 2 * (4 * r) * ψ := by gcongr
        _ = Lσ ^ 2 * (4 * r * ψ) := by ring
        _ ≤ _ := by gcongr
    have q3 : |(∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2) - ‖D‖ ^ 2 / (2 * ε)| * ψ
        ≤ Lσ ^ 2 * (c * (64 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w) := by
      rcases abs_cases ((∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2) - ‖D‖ ^ 2 / (2 * ε)) with h | h <;>
      · rw [h.1]; nlinarith
    rw [abs_div, abs_two]
    calc _ = (|(∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2) - ‖D‖ ^ 2 / (2 * ε)| * ψ) / 2 := by ring
      _ ≤ (Lσ ^ 2 * (c * (64 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w)) / 2 := by gcongr
      _ = _ := by ring
  have hc2 : (2 : ℝ) ^ (2 + Module.finrank ℝ E / 2 : ℝ) = 4 * c := by
    rw [rpow_add two_pos, ← hc]; norm_num
  have hc5 : (2 : ℝ) ^ (5 + Module.finrank ℝ E / 2 : ℝ) = 32 * c := by
    rw [rpow_add two_pos, ← hc]; norm_num
  rw [hc2, hc5]
  calc _ ≤ (|⟪b y - b z, w⟫ / (2 * ε)| + |((∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2)
          - ‖D‖ ^ 2 / (2 * ε)) / 2| + |⟪g y, g z⟫|) * ψ := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
        rw [abs_neg]
    _ = |⟪b y - b z, w⟫ / (2 * ε)| * ψ + |((∑ k, ⟪D k, w⟫ ^ 2) / (4 * ε ^ 2)
          - ‖D‖ ^ 2 / (2 * ε)) / 2| * ψ + |⟪g y, g z⟫| * ψ := by ring
    _ ≤ Lb * (c * (4 / exp 1) * gaussKernel (2 * (2 * ε)) w)
        + Lσ ^ 2 * (c * (32 / exp 1 ^ 2) * gaussKernel (2 * (2 * ε)) w) + Cg ^ 2 * ψ := by
        refine add_le_add_three ?_ hsd (mul_le_mul_of_nonneg_right hg1 hψ0.le)
        calc _ ≤ Lb * (4 * r) * ψ := mul_le_mul_of_nonneg_right hb1 hψ0.le
          _ = Lb * (4 * r * ψ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left p1 Lb.coe_nonneg
    _ = _ := by ring

section assembly
variable {κ : Measure E} [IsFiniteMeasure κ] {s : E → ℝ}

private lemma integrable_gaussKernel_prod {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : E × E ↦ gaussKernel t (p.1 - p.2)) (κ.prod κ) :=
  .of_bound (by fun_prop) _ (ae_of_all _ fun p ↦ by
    rw [norm_of_nonneg (gaussKernel_nonneg ht _)]; exact gaussKernel_le ht _)

private lemma integrable_mixed (hsm : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) {v : E → E}
    (hv : Measurable v) {C ε : ℝ} (hC : ∀ x, ‖v x‖ ≤ C) (hε : 0 < ε) :
    Integrable (fun p : E × E ↦ s p.1 * s p.2 *
      ((⟪v p.1, p.1 - p.2⟫ * ⟪v p.2, p.1 - p.2⟫ / (4 * ε ^ 2) - ⟪v p.1, v p.2⟫ / (2 * ε))
        * gaussKernel (2 * ε) (p.1 - p.2))) (κ.prod κ) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    ((C ^ 2 / (4 * ε ^ 2) + C ^ 2 / (2 * ε))
      * ((1 + 4 * ε) * (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2)))
    (ae_of_all _ fun p ↦ ?_)
  set w := p.1 - p.2
  have hi (y : E) : |⟪v y, w⟫| ≤ C * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
  have h1 : |⟪v p.1, w⟫ * ⟪v p.2, w⟫ / (4 * ε ^ 2)| ≤ C ^ 2 / (4 * ε ^ 2) * (1 + ‖w‖ ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ε ^ 2), abs_mul, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc _ ≤ (C * ‖w‖) * (C * ‖w‖) := mul_le_mul (hi _) (hi _) (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg C]
  have h2 : |⟪v p.1, v p.2⟫ / (2 * ε)| ≤ C ^ 2 / (2 * ε) * (1 + ‖w‖ ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ε)]
    calc _ ≤ C ^ 2 / (2 * ε) * 1 := by
          rw [mul_one, sq]
          gcongr
          exact (abs_real_inner_le_norm _ _).trans (by gcongr <;> exact hC _)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have hss : |s p.1| * |s p.2| ≤ 1 :=
    (mul_le_mul (hs1 _) (hs1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hψ := gaussKernel_nonneg (by positivity : 0 < 2 * ε) w
  rw [norm_mul, norm_mul, norm_mul, norm_of_nonneg hψ, norm_eq_abs, norm_eq_abs, norm_eq_abs]
  calc _ ≤ 1 * (|⟪v p.1, w⟫ * ⟪v p.2, w⟫ / (4 * ε ^ 2) - ⟪v p.1, v p.2⟫ / (2 * ε)|
          * gaussKernel (2 * ε) w) := mul_le_mul_of_nonneg_right hss (by positivity)
    _ ≤ ((C ^ 2 / (4 * ε ^ 2) + C ^ 2 / (2 * ε)) * (1 + ‖w‖ ^ 2)) * gaussKernel (2 * ε) w := by
        rw [one_mul, add_mul]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) hψ
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (quad_mul_gaussKernel_le hε w) (by positivity)

end assembly

/-- **The kernel estimate.** If `b` and `σ` are bounded and Lipschitz continuous and `g` is bounded
and measurable, then `J^ε(μ) ≤ M ‖T_ε |μ|‖²` for every finite signed measure `μ` and every `ε > 0`,
with `M = zakaiConst m Lb Lσ Cg`. The bounds of `b` and `σ` do not enter the constant. -/
theorem zakaiForm_le {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E} {g : E → G}
    {Lb Lσ : ℝ≥0} {Kb Kσ Cg ε : ℝ} (hb : LipschitzWith Lb b) (hbK : ∀ x, ‖b x‖ ≤ Kb)
    (hσ : LipschitzWith Lσ σ) (hσK : ∀ x, ‖σ x‖ ≤ Kσ) (hg : Measurable g)
    (hgC : ∀ x, ‖g x‖ ≤ Cg) (hε : 0 < ε) (μ : SignedMeasure E) :
    zakaiForm ε b σ g μ ≤ zakaiConst (Module.finrank ℝ E) Lb Lσ Cg
      * smoothEnergy ε μ.totalVariation.toSignedMeasure := by
  have hsm := measurable_jordanSign μ
  have hs1 := abs_jordanSign μ
  have hs (f : E → ℝ) := integral_eq_jordanSign_smul μ f
  simp only [smul_eq_mul] at hs
  have hs1' (x : E) := (hs1 x).le
  obtain ⟨C, hC⟩ := exists_zakaiKernel_bound hε hbK hσK hgC
  have hbm := hb.continuous.measurable
  have hσm := hσ.continuous.measurable
  have hKm := measurable_zakaiKernel (ε := ε) hbm hσm hg
  have hest := abs_symm_zakaiKernel_sub_le hb hσ hgC hε
  rw [zakaiForm_eq hbm hσm hg hC hsm hs1 hs, zakaiConst]
  have h1 : smoothEnergy (2 * ε) μ.totalVariation.toSignedMeasure
      ≤ smoothEnergy ε μ.totalVariation.toSignedMeasure := smoothEnergy_anti _ hε (by linarith)
  rw [smoothEnergy_toSignedMeasure _ hε,
    smoothEnergy_toSignedMeasure _ (by positivity : 0 < 2 * ε)] at h1
  rw [smoothEnergy_toSignedMeasure _ hε]
  have hfin : IsFiniteMeasure μ.totalVariation := inferInstance
  generalize jordanSign μ = s at *
  generalize μ.totalVariation = κ at *
  generalize zakaiKernel ε b σ g = K at *
  have hc0 : 0 ≤ 2 ^ (2 + Module.finrank ℝ E / 2 : ℝ) / exp 1 * (Lb : ℝ)
    + 2 ^ (5 + Module.finrank ℝ E / 2 : ℝ) / exp 1 ^ 2 * (Lσ : ℝ) ^ 2 := by positivity
  generalize 2 ^ (2 + Module.finrank ℝ E / 2 : ℝ) / exp 1 * (Lb : ℝ)
    + 2 ^ (5 + Module.finrank ℝ E / 2 : ℝ) / exp 1 ^ 2 * (Lσ : ℝ) ^ 2 = c at *
  have hss (p : E × E) : |s p.1 * s p.2| = 1 := by rw [abs_mul, hs1, hs1, one_mul]
  have hKi : Integrable (fun p : E × E ↦ s p.1 * s p.2 * K p.1 p.2) (κ.prod κ) :=
    .of_bound ((by fun_prop : Measurable fun p : E × E ↦ s p.1 * s p.2).mul
      hKm).aestronglyMeasurable C (ae_of_all _ fun p ↦ by
        rw [norm_mul, norm_eq_abs, hss, one_mul]; exact hC _ _)
  have hσk (k : ι) : Measurable fun y ↦ σ y k := by fun_prop
  have hσK' (k : ι) (y : E) : ‖σ y k‖ ≤ Kσ := (PiLp.norm_apply_le (σ y) k).trans (hσK y)
  have hNi (k : ι) := integrable_mixed (κ := κ) hsm hs1' (hσk k) (hσK' k) hε
  have hneg := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦
    integral_mixed_nonpos (κ := κ) hsm hs1' hε (hσk k) (hσK' k)
  rw [← integral_finsetSum _ fun k _ ↦ hNi k] at hneg
  have hg2 := (integrable_gaussKernel_prod (κ := κ) (by positivity : 0 < 2 * ε)).const_mul (Cg ^ 2)
  have hg4 := (integrable_gaussKernel_prod (κ := κ) (by positivity : 0 < 2 * (2 * ε))).const_mul c
  obtain ⟨hKi2, hsymm⟩ := integral_symm_kernel hKi
  have hmain := integral_mono hKi2 ((hg4.add hg2).add (integrable_finsetSum Finset.univ
    fun k _ ↦ hNi k)) fun p ↦ by
      have h := hest p.1 p.2
      have h2 := le_abs_self (s p.1 * s p.2 * ((K p.1 p.2 + K p.2 p.1) / 2
        - ∑ k, (⟪σ p.1 k, p.1 - p.2⟫ * ⟪σ p.2 k, p.1 - p.2⟫ / (4 * ε ^ 2)
          - ⟪σ p.1 k, σ p.2 k⟫ / (2 * ε)) * gaussKernel (2 * ε) (p.1 - p.2)))
      rw [abs_mul, hss, one_mul, mul_sub, Finset.mul_sum] at h2
      simp only [Pi.add_apply]
      linarith
  rw [hsymm]
  refine hmain.trans ?_
  rw [integral_add' (hg4.add hg2) (integrable_finsetSum Finset.univ fun k _ ↦ hNi k),
    integral_add' hg4 hg2, integral_const_mul, integral_const_mul, add_mul]
  have := mul_le_mul_of_nonneg_left h1 hc0
  linarith

/-! ## The form in Fourier variables -/

/-- The generator `A φ = ⟪b, ∇φ⟫ + (Σ_k D²φ(σ_k, σ_k)) / 2` applied to `φ = cos ⟪l, ·⟫`. -/
noncomputable def generatorCos (l : E) (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (y : E) : ℝ :=
  -(⟪l, b y⟫ * sin ⟪l, y⟫) - (∑ k, ⟪l, σ y k⟫ ^ 2) / 2 * cos ⟪l, y⟫

/-- The generator `A φ = ⟪b, ∇φ⟫ + (Σ_k D²φ(σ_k, σ_k)) / 2` applied to `φ = sin ⟪l, ·⟫`. -/
noncomputable def generatorSin (l : E) (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (y : E) : ℝ :=
  ⟪l, b y⟫ * cos ⟪l, y⟫ - (∑ k, ⟪l, σ y k⟫ ^ 2) / 2 * sin ⟪l, y⟫

/-- The drift of `fourierEnergy l` along the Zakai equation. With `e y = exp (i ⟪l, y⟫)` it is
`2 Re (conj (μ(e)) μ(A e)) + ‖μ(e g)‖²`. -/
noncomputable def fourierForm (l : E) (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (g : E → G)
    (μ : SignedMeasure E) : ℝ :=
  2 * ((∫ᵛ y, cos ⟪l, y⟫ ∂<•μ) * (∫ᵛ y, generatorCos l b σ y ∂<•μ)
      + (∫ᵛ y, sin ⟪l, y⟫ ∂<•μ) * ∫ᵛ y, generatorSin l b σ y ∂<•μ)
    + ‖∫ᵛ y, cos ⟪l, y⟫ • g y ∂<•μ‖ ^ 2 + ‖∫ᵛ y, sin ⟪l, y⟫ • g y ∂<•μ‖ ^ 2

/-- A measurable function of polynomial growth is integrable against the Gaussian weight. -/
lemma integrable_exp_mul_of_le {ε : ℝ} (hε : 0 < ε) {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ l, |f l| ≤ C * (1 + ‖l‖ ^ 2) ^ 2) :
    Integrable fun l ↦ exp (-ε * ‖l‖ ^ 2) * f l := by
  refine ((integrable_poly_mul_exp (E := E) hε).const_mul C).mono' (by fun_prop)
    (ae_of_all _ fun l ↦ ?_)
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_exp]
  calc _ ≤ exp (-ε * ‖l‖ ^ 2) * (C * (1 + ‖l‖ ^ 2) ^ 2) := by gcongr; exact h l
    _ = _ := by ring

/-- **The Fourier form.** Up to the factor `(2π)^m`, the form `J^ε(μ)` is the Gaussian average of
the drift of `|∫ exp (i ⟪l, y⟫) μ(dy)|²` over the frequency `l`. -/
theorem zakaiForm_eq_fourier {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E} {g : E → G}
    {Kb Kσ Cg ε : ℝ} (hb : Measurable b) (hbK : ∀ x, ‖b x‖ ≤ Kb) (hσ : Measurable σ)
    (hσK : ∀ x, ‖σ x‖ ≤ Kσ) (hg : Measurable g) (hgC : ∀ x, ‖g x‖ ≤ Cg) (hε : 0 < ε)
    (μ : SignedMeasure E) :
    (2 * π) ^ Module.finrank ℝ E * zakaiForm ε b σ g μ
      = ∫ l, exp (-ε * ‖l‖ ^ 2) * fourierForm l b σ g μ := by
  have hsm := measurable_jordanSign μ
  have hs1 := abs_jordanSign μ
  have hs1' (x : E) := (abs_jordanSign μ x).le
  obtain ⟨C, hC⟩ := exists_zakaiKernel_bound hε hbK hσK hgC
  rw [zakaiForm_eq hb hσ hg hC hsm hs1 (integral_eq_jordanSign_smul μ)]
  simp_rw [fourierForm, generatorCos, generatorSin, integral_eq_jordanSign_smul μ]
  generalize jordanSign μ = s at *
  have hfin : IsFiniteMeasure μ.totalVariation := inferInstance
  generalize μ.totalVariation = κ at *
  have hσk (k : ι) : Measurable fun y ↦ σ y k := by fun_prop
  have hKb : 0 ≤ Kb := (norm_nonneg _).trans (hbK 0)
  -- bounds at a fixed frequency
  have hbl (l y : E) : |⟪l, b y⟫| ≤ ‖l‖ * Kb :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hbK y) (norm_nonneg _))
  have hσl (l y : E) : |∑ k, ⟪l, σ y k⟫ ^ 2| ≤ ‖l‖ ^ 2 * Kσ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ ∑ k, ‖l‖ ^ 2 * ‖σ y k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖l‖ ^ 2 * ‖σ y‖ ^ 2 := by rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
      _ ≤ _ := by gcongr; exact hσK y
  have hgl (y z : E) : |⟪g y, g z⟫| ≤ Cg * Cg :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hgC _) (hgC _) (norm_nonneg _)
      ((norm_nonneg _).trans (hgC 0)))
  -- the integrand in frequency
  set H : E → E × E → ℝ := fun l p ↦ exp (-ε * ‖l‖ ^ 2) *
    (-2 * (⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫) - (∑ k, ⟪l, σ p.1 k⟫ ^ 2) * cos ⟪l, p.1 - p.2⟫
      + ⟪g p.1, g p.2⟫ * cos ⟪l, p.1 - p.2⟫) with hH
  have hle1 (l : E) : ‖l‖ ≤ (1 + ‖l‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖l‖ - 1), sq_nonneg (‖l‖ ^ 2)]
  have hle2 (l : E) : ‖l‖ ^ 2 ≤ (1 + ‖l‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖l‖ ^ 2)]
  have hle0 (l : E) : 1 ≤ (1 + ‖l‖ ^ 2) ^ 2 := one_le_pow₀ (by linarith [sq_nonneg ‖l‖])
  have hKerr (p : E × E) :
      ∫ l, H l p = (2 * π) ^ Module.finrank ℝ E * zakaiKernel ε b σ g p.1 p.2 := by
    have e1 : Integrable fun l : E ↦ exp (-ε * ‖l‖ ^ 2) * (⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫) :=
      integrable_exp_mul_of_le hε (by fun_prop) (C := Kb) fun l ↦ by
        rw [abs_mul]
        calc _ ≤ ‖l‖ * Kb := (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
              (hbl l _)
          _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hle1 l) hKb
    have e2 (k : ι) : Integrable fun l : E ↦
        exp (-ε * ‖l‖ ^ 2) * (⟪l, σ p.1 k⟫ * ⟪l, σ p.1 k⟫ * cos ⟪l, p.1 - p.2⟫) :=
      integrable_exp_mul_of_le hε (by fun_prop) (C := ‖σ p.1 k‖ ^ 2) fun l ↦ by
        rw [abs_mul, abs_mul]
        have := abs_real_inner_le_norm l (σ p.1 k)
        calc _ ≤ |⟪l, σ p.1 k⟫| * |⟪l, σ p.1 k⟫| :=
              mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
          _ ≤ (‖l‖ * ‖σ p.1 k‖) * (‖l‖ * ‖σ p.1 k‖) := by gcongr
          _ = ‖σ p.1 k‖ ^ 2 * ‖l‖ ^ 2 := by ring
          _ ≤ _ := by exact mul_le_mul_of_nonneg_left (hle2 l) (sq_nonneg _)
    have e3 : Integrable fun l : E ↦ exp (-ε * ‖l‖ ^ 2) * cos ⟪l, p.1 - p.2⟫ :=
      integrable_exp_mul_of_le hε (by fun_prop) (C := 1) fun l ↦ by
        rw [one_mul]; exact (abs_cos_le_one _).trans (hle0 l)
    have h1 (l : E) : H l p = -2 * (exp (-ε * ‖l‖ ^ 2) * (⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫))
        - ∑ k, exp (-ε * ‖l‖ ^ 2) * (⟪l, σ p.1 k⟫ * ⟪l, σ p.1 k⟫ * cos ⟪l, p.1 - p.2⟫)
        + ⟪g p.1, g p.2⟫ * (exp (-ε * ‖l‖ ^ 2) * cos ⟪l, p.1 - p.2⟫) := by
      simp only [hH, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]; ring
    have e2' := integrable_finsetSum Finset.univ fun k _ ↦ e2 k
    have e12 : Integrable fun l : E ↦
        -2 * (exp (-ε * ‖l‖ ^ 2) * (⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫))
          - ∑ k, exp (-ε * ‖l‖ ^ 2) * (⟪l, σ p.1 k⟫ * ⟪l, σ p.1 k⟫ * cos ⟪l, p.1 - p.2⟫) :=
      (e1.const_mul _).sub e2'
    simp_rw [h1]
    rw [integral_add e12 (e3.const_mul _), integral_sub (e1.const_mul _) e2',
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ ↦ e2 k,
      integral_exp_mul_sin hε, integral_exp_mul_cos hε]
    simp_rw [integral_exp_mul_inner_mul_cos hε]
    rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_div, zakaiKernel, PiLp.norm_sq_eq_of_L2]
    simp_rw [real_inner_self_eq_norm_sq, ← sq, real_inner_comm (p.1 - p.2)]
    field_simp
    ring
  have hHm : Measurable (Function.uncurry H) := by
    unfold Function.uncurry; simp only [hH]; fun_prop
  have hHb (l : E) (p : E × E) : |H l p|
      ≤ (2 * Kb + Kσ ^ 2 + Cg * Cg) * ((1 + ‖l‖ ^ 2) ^ 2 * exp (-ε * ‖l‖ ^ 2)) := by
    have t1 : |-2 * (⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫)| ≤ 2 * Kb * (1 + ‖l‖ ^ 2) ^ 2 := by
      rw [abs_mul, abs_neg, abs_two, mul_assoc, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      calc _ ≤ ‖l‖ * Kb := (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
            (hbl l _)
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hle1 l) hKb
    have t2 : |(∑ k, ⟪l, σ p.1 k⟫ ^ 2) * cos ⟪l, p.1 - p.2⟫| ≤ Kσ ^ 2 * (1 + ‖l‖ ^ 2) ^ 2 := by
      rw [abs_mul]
      calc _ ≤ ‖l‖ ^ 2 * Kσ ^ 2 := (mul_le_of_le_one_right (abs_nonneg _)
            (abs_cos_le_one _)).trans (hσl l _)
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hle2 l) (sq_nonneg _)
    have t3 : |⟪g p.1, g p.2⟫ * cos ⟪l, p.1 - p.2⟫| ≤ Cg * Cg * (1 + ‖l‖ ^ 2) ^ 2 := by
      rw [abs_mul]
      calc _ ≤ Cg * Cg := (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
            (hgl _ _)
        _ ≤ _ := le_mul_of_one_le_right (mul_self_nonneg _) (hle0 l)
    rw [hH, abs_mul, abs_exp]
    calc _ ≤ exp (-ε * ‖l‖ ^ 2) * (2 * Kb * (1 + ‖l‖ ^ 2) ^ 2 + Kσ ^ 2 * (1 + ‖l‖ ^ 2) ^ 2
          + Cg * Cg * (1 + ‖l‖ ^ 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3)
      _ = _ := by ring
  have hstep : (2 * π) ^ Module.finrank ℝ E
        * ∫ p, s p.1 * s p.2 * zakaiKernel ε b σ g p.1 p.2 ∂(κ.prod κ)
      = ∫ l, ∫ p, s p.1 * s p.2 * H l p ∂(κ.prod κ) := by
    rw [← integral_form_swap hsm hs1' hHm ((integrable_poly_mul_exp hε).const_mul _) hHb,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp only [hKerr]; ring)
  rw [hstep]
  refine integral_congr_ae (ae_of_all _ fun l ↦ ?_)
  simp only
  -- a fixed frequency
  have hint {f : E × E → ℝ} (hf : Measurable f) {D : ℝ} (hD : ∀ p, |f p| ≤ D) :
      Integrable (fun p ↦ s p.1 * s p.2 * f p) (κ.prod κ) :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) D (ae_of_all _ fun p ↦ by
      rw [norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, norm_eq_abs, hs1, hs1, one_mul, one_mul]
      exact hD p)
  have hint1 {f : E → ℝ} (hf : Measurable f) {D : ℝ} (hD : ∀ y, |f y| ≤ D) :
      Integrable (fun y ↦ s y * f y) κ := integrable_weight_mul hsm hs1' hf hD
  have bcos {f : E → ℝ} {D : ℝ} (hD : ∀ y, |f y| ≤ D) (y : E) : |f y * cos ⟪l, y⟫| ≤ D := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hD y)
  have bsin {f : E → ℝ} {D : ℝ} (hD : ∀ y, |f y| ≤ D) (y : E) : |f y * sin ⟪l, y⟫| ≤ D := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hD y)
  let e := stdOrthonormalBasis ℝ G
  have hgi (i) : Measurable fun y ↦ ⟪e i, g y⟫ := by fun_prop
  have hgib (i) (y : E) : |⟪e i, g y⟫| ≤ Cg := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.norm_eq_one, one_mul]; exact hgC y
  have hβm : Measurable fun y ↦ ⟪l, b y⟫ := by fun_prop
  have hαm : Measurable fun y ↦ ∑ k, ⟪l, σ y k⟫ ^ 2 := by fun_prop
  have hone (y : E) : |(fun _ : E ↦ (1 : ℝ)) y| ≤ 1 := by simp
  have i1 := integral_prod_sin (κ := κ) hsm hs1' hβm (measurable_const (a := (1 : ℝ)))
    (hbl l) hone l
  have i2 := integral_prod_cos (κ := κ) hsm hs1' hαm (measurable_const (a := (1 : ℝ)))
    (hσl l) hone l
  have i3 (i) := integral_prod_cos (κ := κ) hsm hs1' (hgi i) (hgi i) (hgib i) (hgib i) l
  simp only [mul_one, one_mul] at i1 i2
  have j1 := hint (f := fun p ↦ ⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫) (by fun_prop) (D := ‖l‖ * Kb)
    fun p ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hbl l _)
  have j2 := hint (f := fun p ↦ (∑ k, ⟪l, σ p.1 k⟫ ^ 2) * cos ⟪l, p.1 - p.2⟫) (by fun_prop)
    (D := ‖l‖ ^ 2 * Kσ ^ 2) fun p ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hσl l _)
  have j3 (i) := hint (f := fun p ↦ ⟪e i, g p.1⟫ * ⟪e i, g p.2⟫ * cos ⟪l, p.1 - p.2⟫)
    (by fun_prop) (D := Cg * Cg) fun p ↦ by
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
        (mul_le_mul (hgib i _) (hgib i _) (abs_nonneg _) ((abs_nonneg _).trans (hgib i p.1)))
  have j3' := integrable_finsetSum Finset.univ fun i _ ↦ j3 i
  have hlhs : ∫ p, s p.1 * s p.2 * H l p ∂(κ.prod κ) = exp (-ε * ‖l‖ ^ 2) *
      (-2 * ∫ p, s p.1 * s p.2 * (⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫) ∂(κ.prod κ)
        - ∫ p, s p.1 * s p.2 * ((∑ k, ⟪l, σ p.1 k⟫ ^ 2) * cos ⟪l, p.1 - p.2⟫) ∂(κ.prod κ)
        + ∑ i, ∫ p, s p.1 * s p.2 * (⟪e i, g p.1⟫ * ⟪e i, g p.2⟫ * cos ⟪l, p.1 - p.2⟫)
          ∂(κ.prod κ)) := by
    have j12 : Integrable (fun p : E × E ↦
        -2 * (s p.1 * s p.2 * (⟪l, b p.1⟫ * sin ⟪l, p.1 - p.2⟫))
          - s p.1 * s p.2 * ((∑ k, ⟪l, σ p.1 k⟫ ^ 2) * cos ⟪l, p.1 - p.2⟫)) (κ.prod κ) :=
      (j1.const_mul _).sub j2
    rw [← integral_finsetSum _ fun i _ ↦ j3 i, ← integral_const_mul (-2),
      ← integral_sub (j1.const_mul _) j2, ← integral_add j12 j3', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have : ⟪g p.1, g p.2⟫ = ∑ i, ⟪e i, g p.1⟫ * ⟪e i, g p.2⟫ := by
      rw [← e.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (e i)]
    simp only [hH, this, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hvec {f : E → ℝ} (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1) :
      ‖∫ y, s y • f y • g y ∂κ‖ ^ 2 = ∑ i, (∫ y, s y * (⟪e i, g y⟫ * f y) ∂κ) ^ 2 := by
    have hi : Integrable (fun y ↦ s y • f y • g y) κ :=
      .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) Cg (ae_of_all _ fun y ↦ by
        rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, hs1, one_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf1 y)).trans (hgC y))
    rw [← e.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_inner hi, norm_eq_abs, sq_abs]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [real_inner_smul_right]; ring
  rw [hlhs, i1, i2, hvec (by fun_prop) fun y ↦ abs_cos_le_one _,
    hvec (by fun_prop) fun y ↦ abs_sin_le_one _]
  simp_rw [i3, Finset.sum_add_distrib, ← sq, smul_eq_mul]
  have k1 : ∫ y, s y * (-(⟪l, b y⟫ * sin ⟪l, y⟫) - (∑ k, ⟪l, σ y k⟫ ^ 2) / 2 * cos ⟪l, y⟫) ∂κ
      = -(∫ y, s y * (⟪l, b y⟫ * sin ⟪l, y⟫) ∂κ)
        - (∫ y, s y * ((∑ k, ⟪l, σ y k⟫ ^ 2) * cos ⟪l, y⟫) ∂κ) / 2 := by
    have n1 : Integrable (fun y ↦ -(s y * (⟪l, b y⟫ * sin ⟪l, y⟫))) κ :=
      (hint1 (by fun_prop) (bsin (hbl l))).neg
    rw [← integral_neg, ← integral_div,
      ← integral_sub n1 (((hint1 (by fun_prop) (bcos (hσl l)))).div_const _)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have k2 : ∫ y, s y * (⟪l, b y⟫ * cos ⟪l, y⟫ - (∑ k, ⟪l, σ y k⟫ ^ 2) / 2 * sin ⟪l, y⟫) ∂κ
      = (∫ y, s y * (⟪l, b y⟫ * cos ⟪l, y⟫) ∂κ)
        - (∫ y, s y * ((∑ k, ⟪l, σ y k⟫ ^ 2) * sin ⟪l, y⟫) ∂κ) / 2 := by
    rw [← integral_div, ← integral_sub
      (hint1 (by fun_prop) (bcos (hbl l))) (((hint1 (by fun_prop) (bsin (hσl l)))).div_const _)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [k1, k2]
  ring

end MathFinLib
