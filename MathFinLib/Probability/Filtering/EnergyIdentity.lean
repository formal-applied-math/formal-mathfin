/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.VolterraPicard
public import MathFinLib.Probability.Filtering.KernelEstimate

/-!
# Energy bounds from an energy identity

Let `ζ₁` and `ζ₂` be measurable families of finite measures, indexed by time and chance, whose mass
has a bounded second moment. This file is about the numbers `E ‖T_ε (ζ₁_t - ζ₂_t)‖²`.

The first result computes them from the Fourier transform of `ζ₁_t - ζ₂_t`, one frequency at a time.
Suppose that at a time `t` and for each frequency `l`

`E |(ζ₁_t - ζ₂_t)(e_l)|² = |ξ(e_l)|² + ∫₀ᵗ E fourierForm l (ζ₁_s - ζ₂_s) ds`,

where `e_l y = exp (i ⟪l, y⟫)`. Integration against `exp (-ε ‖l‖²) dl / (2π)^m` turns this into
`E ‖T_ε (ζ₁_t - ζ₂_t)‖² = ‖T_ε ξ‖² + ∫₀ᵗ E J^ε (ζ₁_s - ζ₂_s) ds`, with the form `J^ε` of
`KernelEstimate`. Fubini's theorem applies because the integrand grows at most like `(1 + ‖l‖²)²`
times the squared mass. No orthonormal basis of `L²` and no stochastic Fubini theorem are needed.

The other results use this last equality, the kernel estimate and Gronwall's inequality. For a
family of positive measures they bound the energy by its initial value times `exp (M t)`. A family
of signed measures with bounded energies that starts from zero vanishes. The equality is quadratic
in the family, so for a difference it does not follow from the equalities for the two terms.

The equalities are hypotheses here and are written out in each statement. `ZakaiUniqueness` proves
them for solutions of the Zakai equation. Only expectations at deterministic times occur, so there
is no stopping time and no maximal inequality.

## Main definitions

* `ZakaiCoeffBounds`: the conditions on `b`, `σ` and `g` at one time and one outcome.

## Main results

* `integral_smoothEnergy_sub_eq`: the energy of a difference from the energies at each frequency.
* `integral_smoothEnergy_le`: `E ‖T_ε ζ_t‖² ≤ exp (M t) ‖T_ε ξ‖²` for positive measures.
* `lintegral_energySup_le`: the same for the supremum over `ε`.
* `ae_eq_zero_of_integral_smoothEnergy_eq`: a signed family with bounded energies and initial value
  zero vanishes.

## References

* [A. Calvia and G. Ferrari, *Nonlinear Filtering of Partially Observed Systems Arising in Singular
  Stochastic Optimal Control*][CalviaFerrari2022], §4

## Tags

Zakai equation, nonlinear filtering, energy identity, Fourier transform, Gronwall inequality,
MSC 60G35, MSC 60H15
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped RealInnerProductSpace ENNReal NNReal

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Coefficients -/

/-- The conditions on the coefficients at one time and one outcome: drift and diffusion coefficient
are bounded and Lipschitz continuous, the observation function is bounded and measurable. -/
structure ZakaiCoeffBounds (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (g : E → G)
    (Lb Lσ : ℝ≥0) (Kb Kσ Cg : ℝ) : Prop where
  lipschitz_b : LipschitzWith Lb b
  norm_b_le : ∀ x, ‖b x‖ ≤ Kb
  lipschitz_σ : LipschitzWith Lσ σ
  norm_σ_le : ∀ x, ‖σ x‖ ≤ Kσ
  measurable_g : Measurable g
  norm_g_le : ∀ x, ‖g x‖ ≤ Cg

section bounds
variable {Lb Lσ : ℝ≥0} {Kb Kσ Cg : ℝ}

/-- The constant of the kernel estimate is nonnegative. -/
lemma zakaiConst_nonneg (m : ℕ) (Lb Lσ : ℝ≥0) (Cg : ℝ) : 0 ≤ zakaiConst m Lb Lσ Cg := by
  unfold zakaiConst; positivity

/-- The kernel estimate for coefficients with the bounds of `ZakaiCoeffBounds`. -/
lemma ZakaiCoeffBounds.zakaiForm_le {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E} {g : E → G}
    (h : ZakaiCoeffBounds b σ g Lb Lσ Kb Kσ Cg) {ε : ℝ} (hε : 0 < ε) (μ : SignedMeasure E) :
    zakaiForm ε b σ g μ ≤ zakaiConst (Module.finrank ℝ E) Lb Lσ Cg
      * smoothEnergy ε μ.totalVariation.toSignedMeasure :=
  MathFinLib.zakaiForm_le h.lipschitz_b h.norm_b_le h.lipschitz_σ h.norm_σ_le h.measurable_g
    h.norm_g_le hε μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ G] in
omit [FiniteDimensional ℝ G] [BorelSpace G] in
lemma ZakaiCoeffBounds.abs_generatorCos_le {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E} {g : E → G}
    (h : ZakaiCoeffBounds b σ g Lb Lσ Kb Kσ Cg) (l y : E) :
    |generatorCos l b σ y| ≤ (Kb + Kσ ^ 2) * (1 + ‖l‖ ^ 2) ∧
      |generatorSin l b σ y| ≤ (Kb + Kσ ^ 2) * (1 + ‖l‖ ^ 2) := by
  have hKb : 0 ≤ Kb := (norm_nonneg _).trans (h.norm_b_le 0)
  have hbl : |⟪l, b y⟫| ≤ (1 + ‖l‖ ^ 2) * Kb := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (by nlinarith [sq_nonneg (‖l‖ - 1), norm_nonneg l]) (h.norm_b_le y)
      (norm_nonneg _) (by positivity))
  have hσl : |(∑ k, ⟪l, σ y k⟫ ^ 2) / 2| ≤ (1 + ‖l‖ ^ 2) * Kσ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ ∑ k, ⟪l, σ y k⟫ ^ 2 := half_le_self (by positivity)
      _ ≤ ∑ k, ‖l‖ ^ 2 * ‖σ y k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖l‖ ^ 2 * ‖σ y‖ ^ 2 := by rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
      _ ≤ _ := by
          refine mul_le_mul (by linarith) ?_ (sq_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_σ_le y) 2
  have hm {a c B : ℝ} (ha : |a| ≤ B) (hc : |c| ≤ 1) : |a * c| ≤ B := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans ha
  constructor
  · refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith [hm hbl (abs_sin_le_one ⟪l, y⟫), hm hσl (abs_cos_le_one ⟪l, y⟫)]
  · refine (abs_sub _ _).trans ?_
    linarith [hm hbl (abs_cos_le_one ⟪l, y⟫), hm hσl (abs_sin_le_one ⟪l, y⟫)]

/-- The drift at frequency `l` is at most `C (1 + ‖l‖²)²` times the squared mass. -/
lemma ZakaiCoeffBounds.abs_fourierForm_le {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E} {g : E → G}
    (h : ZakaiCoeffBounds b σ g Lb Lσ Kb Kσ Cg) (l : E) (ζ η : Measure E) [IsFiniteMeasure ζ]
    [IsFiniteMeasure η] : |fourierForm l b σ g (ζ.toSignedMeasure - η.toSignedMeasure)|
      ≤ (4 * (Kb + Kσ ^ 2) + 2 * Cg ^ 2) * (1 + ‖l‖ ^ 2) ^ 2 * (ζ.real univ + η.real univ) ^ 2 := by
  have hb := h.lipschitz_b.continuous.measurable
  have hσ := h.lipschitz_σ.continuous.measurable
  have hσk (k : ι) : Measurable fun y ↦ σ y k := by fun_prop
  have hg := h.measurable_g
  have hKb : 0 ≤ Kb := (norm_nonneg _).trans (h.norm_b_le 0)
  have hCg : 0 ≤ Cg := (norm_nonneg _).trans (h.norm_g_le 0)
  set S := ζ.real univ + η.real univ with hS
  have hS0 : 0 ≤ S := by positivity
  set q := 1 + ‖l‖ ^ 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith [sq_nonneg ‖l‖]
  have b1 := norm_integral_sub_toSignedMeasure_le ζ η (f := fun y ↦ cos ⟪l, y⟫)
    (by fun_prop : Measurable _).stronglyMeasurable (C := 1) fun y ↦ abs_cos_le_one _
  have b2 := norm_integral_sub_toSignedMeasure_le ζ η (f := fun y ↦ sin ⟪l, y⟫)
    (by fun_prop : Measurable _).stronglyMeasurable (C := 1) fun y ↦ abs_sin_le_one _
  have b3 := norm_integral_sub_toSignedMeasure_le ζ η (f := generatorCos l b σ)
    (by unfold generatorCos; fun_prop : Measurable _).stronglyMeasurable
    fun y ↦ (h.abs_generatorCos_le l y).1
  have b4 := norm_integral_sub_toSignedMeasure_le ζ η (f := generatorSin l b σ)
    (by unfold generatorSin; fun_prop : Measurable _).stronglyMeasurable
    fun y ↦ (h.abs_generatorCos_le l y).2
  have b5 := norm_integral_sub_toSignedMeasure_le ζ η (f := fun y ↦ cos ⟪l, y⟫ • g y)
    (by fun_prop : Measurable _).stronglyMeasurable (C := Cg) fun y ↦ by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans (h.norm_g_le y)
  have b6 := norm_integral_sub_toSignedMeasure_le ζ η (f := fun y ↦ sin ⟪l, y⟫ • g y)
    (by fun_prop : Measurable _).stronglyMeasurable (C := Cg) fun y ↦ by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans (h.norm_g_le y)
  rw [← hS] at b1 b2 b3 b4 b5 b6
  rw [norm_eq_abs] at b1 b2 b3 b4
  rw [one_mul] at b1 b2
  have c1 := mul_le_mul b1 b3 (abs_nonneg _) hS0
  have c2 := mul_le_mul b2 b4 (abs_nonneg _) hS0
  rw [← abs_mul] at c1 c2
  have c5 := pow_le_pow_left₀ (norm_nonneg _) b5 2
  have c6 := pow_le_pow_left₀ (norm_nonneg _) b6 2
  unfold fourierForm
  have hKK : 0 ≤ (Kb + Kσ ^ 2) * S ^ 2 := by positivity
  have hCS : 0 ≤ Cg ^ 2 * S ^ 2 := by positivity
  have hq2 : q ≤ q ^ 2 := by nlinarith
  have hq3 : 1 ≤ q ^ 2 := hq1.trans hq2
  have d1 := mul_le_mul_of_nonneg_left hq2 hKK
  have d2 := mul_le_mul_of_nonneg_left hq3 hCS
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [(abs_le.1 c1).1, (abs_le.1 c2).1,
      sq_nonneg ‖∫ᵛ y, cos ⟪l, y⟫ • g y ∂<•(ζ.toSignedMeasure - η.toSignedMeasure)‖,
      sq_nonneg ‖∫ᵛ y, sin ⟪l, y⟫ • g y ∂<•(ζ.toSignedMeasure - η.toSignedMeasure)‖]
  · nlinarith [(abs_le.1 c1).2, (abs_le.1 c2).2]

end bounds

section fubini
variable {X : Type*} [MeasurableSpace X] {b : X → E → E} {σ : X → E → PiLp 2 fun _ : ι ↦ E}
  {g : X → E → G} {Lb Lσ : ℝ≥0} {Kb Kσ Cg : ℝ} {ζ η : X → Measure E}
  [∀ x, IsFiniteMeasure (ζ x)] [∀ x, IsFiniteMeasure (η x)]

private lemma stronglyMeasurable_fourierForm (hb : Measurable fun p : X × E ↦ b p.1 p.2)
    (hσ : Measurable fun p : X × E ↦ σ p.1 p.2) (hg : Measurable fun p : X × E ↦ g p.1 p.2)
    (hcoef : ∀ x, ZakaiCoeffBounds (b x) (σ x) (g x) Lb Lσ Kb Kσ Cg)
    (hζ : Measurable ζ) (hη : Measurable η) :
    StronglyMeasurable fun p : E × X ↦ fourierForm p.1 (b p.2) (σ p.2) (g p.2)
      ((ζ p.2).toSignedMeasure - (η p.2).toSignedMeasure) := by
  have hζ' : Measurable fun p : E × X ↦ ζ p.2 := hζ.comp measurable_snd
  have hη' : Measurable fun p : E × X ↦ η p.2 := hη.comp measurable_snd
  have hb' : Measurable fun p : (E × X) × E ↦ b p.1.2 p.2 :=
    hb.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hσ' : Measurable fun p : (E × X) × E ↦ σ p.1.2 p.2 :=
    hσ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hg' : Measurable fun p : (E × X) × E ↦ g p.1.2 p.2 :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hσk (k : ι) : Measurable fun p : (E × X) × E ↦ σ p.1.2 p.2 k := by fun_prop
  have hin : Measurable fun p : (E × X) × E ↦ ⟪p.1.1, p.2⟫ := by fun_prop
  have m1 := stronglyMeasurable_integral_sub_toSignedMeasure hζ' hη'
    (f := fun p y ↦ cos ⟪p.1, y⟫)
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
    (C := fun _ ↦ 1) fun p y ↦ abs_cos_le_one _
  have m2 := stronglyMeasurable_integral_sub_toSignedMeasure hζ' hη'
    (f := fun p y ↦ sin ⟪p.1, y⟫)
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
    (C := fun _ ↦ 1) fun p y ↦ abs_sin_le_one _
  have m3 := stronglyMeasurable_integral_sub_toSignedMeasure hζ' hη'
    (f := fun p y ↦ generatorCos p.1 (b p.2) (σ p.2) y)
    (by unfold Function.uncurry generatorCos; fun_prop : Measurable _).stronglyMeasurable
    fun p y ↦ ((hcoef p.2).abs_generatorCos_le p.1 y).1
  have m4 := stronglyMeasurable_integral_sub_toSignedMeasure hζ' hη'
    (f := fun p y ↦ generatorSin p.1 (b p.2) (σ p.2) y)
    (by unfold Function.uncurry generatorSin; fun_prop : Measurable _).stronglyMeasurable
    fun p y ↦ ((hcoef p.2).abs_generatorCos_le p.1 y).2
  have m5 := stronglyMeasurable_integral_sub_toSignedMeasure hζ' hη'
    (f := fun p y ↦ cos ⟪p.1, y⟫ • g p.2 y)
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
    (C := fun _ ↦ Cg) fun p y ↦ by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans
        ((hcoef p.2).norm_g_le y)
  have m6 := stronglyMeasurable_integral_sub_toSignedMeasure hζ' hη'
    (f := fun p y ↦ sin ⟪p.1, y⟫ • g p.2 y)
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
    (C := fun _ ↦ Cg) fun p y ↦ by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans
        ((hcoef p.2).norm_g_le y)
  exact ((((m1.mul m3).add (m2.mul m4)).const_mul 2).add (m5.norm.pow 2)).add (m6.norm.pow 2)

variable {π' : Measure X} [SFinite π']

omit [SFinite π'] in
private lemma integrable_exp_mul_fourierForm (hb : Measurable fun p : X × E ↦ b p.1 p.2)
    (hσ : Measurable fun p : X × E ↦ σ p.1 p.2) (hg : Measurable fun p : X × E ↦ g p.1 p.2)
    (hcoef : ∀ x, ZakaiCoeffBounds (b x) (σ x) (g x) Lb Lσ Kb Kσ Cg)
    (hζ : Measurable ζ) (hη : Measurable η)
    (hS : Integrable (fun x ↦ ((ζ x).real univ + (η x).real univ) ^ 2) π') {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : E × X ↦ exp (-ε * ‖p.1‖ ^ 2) * fourierForm p.1 (b p.2) (σ p.2) (g p.2)
      ((ζ p.2).toSignedMeasure - (η p.2).toSignedMeasure)) (volume.prod π') := by
  have hdom := ((integrable_poly_mul_exp (E := E) hε).const_mul
    (4 * (Kb + Kσ ^ 2) + 2 * Cg ^ 2)).mul_prod hS
  have hexp : StronglyMeasurable fun p : E × X ↦ exp (-ε * ‖p.1‖ ^ 2) :=
    (by fun_prop : Measurable _).stronglyMeasurable
  refine hdom.mono' (hexp.mul
    (stronglyMeasurable_fourierForm hb hσ hg hcoef hζ hη)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_exp]
  calc _ ≤ exp (-ε * ‖p.1‖ ^ 2) * ((4 * (Kb + Kσ ^ 2) + 2 * Cg ^ 2) * (1 + ‖p.1‖ ^ 2) ^ 2
        * ((ζ p.2).real univ + (η p.2).real univ) ^ 2) :=
        mul_le_mul_of_nonneg_left ((hcoef p.2).abs_fourierForm_le _ _ _) (exp_pos _).le
    _ = _ := by ring

/-- Fubini for the drift. -/
private lemma integral_zakaiForm_eq_fourier (hb : Measurable fun p : X × E ↦ b p.1 p.2)
    (hσ : Measurable fun p : X × E ↦ σ p.1 p.2) (hg : Measurable fun p : X × E ↦ g p.1 p.2)
    (hcoef : ∀ x, ZakaiCoeffBounds (b x) (σ x) (g x) Lb Lσ Kb Kσ Cg)
    (hζ : Measurable ζ) (hη : Measurable η)
    (hS : Integrable (fun x ↦ ((ζ x).real univ + (η x).real univ) ^ 2) π') {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ zakaiForm ε (b x) (σ x) (g x)
        ((ζ x).toSignedMeasure - (η x).toSignedMeasure)) π' ∧
      Integrable (fun l ↦ exp (-ε * ‖l‖ ^ 2) * ∫ x, fourierForm l (b x) (σ x) (g x)
        ((ζ x).toSignedMeasure - (η x).toSignedMeasure) ∂π') ∧
      (2 * π) ^ Module.finrank ℝ E * ∫ x, zakaiForm ε (b x) (σ x) (g x)
        ((ζ x).toSignedMeasure - (η x).toSignedMeasure) ∂π'
        = ∫ l, exp (-ε * ‖l‖ ^ 2) * ∫ x, fourierForm l (b x) (σ x) (g x)
          ((ζ x).toSignedMeasure - (η x).toSignedMeasure) ∂π' := by
  have hint := integrable_exp_mul_fourierForm hb hσ hg hcoef hζ hη hS hε
  have hc : (2 * π) ^ Module.finrank ℝ E ≠ 0 := by positivity
  have hz (x : X) : ∫ l, exp (-ε * ‖l‖ ^ 2) * fourierForm l (b x) (σ x) (g x)
      ((ζ x).toSignedMeasure - (η x).toSignedMeasure) = (2 * π) ^ Module.finrank ℝ E
        * zakaiForm ε (b x) (σ x) (g x) ((ζ x).toSignedMeasure - (η x).toSignedMeasure) :=
    (zakaiForm_eq_fourier (hcoef x).lipschitz_b.continuous.measurable (hcoef x).norm_b_le
      (hcoef x).lipschitz_σ.continuous.measurable (hcoef x).norm_σ_le (hcoef x).measurable_g
      (hcoef x).norm_g_le hε _).symm
  refine ⟨?_, ?_, ?_⟩
  · have h := hint.integral_prod_right
    simp only [hz] at h
    exact (h.const_mul ((2 * π) ^ Module.finrank ℝ E)⁻¹).congr
      (ae_of_all _ fun x ↦ by simp only; rw [inv_mul_cancel_left₀ hc])
  · have h := hint.integral_prod_left
    simpa only [integral_const_mul] using h
  · rw [← integral_const_mul]
    simp_rw [← hz, ← integral_const_mul (exp _)]
    exact (integral_integral_swap (f := fun l x ↦ exp (-ε * ‖l‖ ^ 2) *
      fourierForm l (b x) (σ x) (g x) ((ζ x).toSignedMeasure - (η x).toSignedMeasure)) hint).symm

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma fourierForm_zero_one (l : E) (μ : SignedMeasure E) :
    fourierForm l (0 : E → E) (0 : E → PiLp 2 fun _ : ι ↦ E) (fun _ ↦ (1 : ℝ)) μ
      = fourierEnergy l μ := by
  have h1 (y : E) : generatorCos l (0 : E → E) (0 : E → PiLp 2 fun _ : ι ↦ E) y = 0 := by
    simp [generatorCos]
  have h2 (y : E) : generatorSin l (0 : E → E) (0 : E → PiLp 2 fun _ : ι ↦ E) y = 0 := by
    simp [generatorSin]
  simp [fourierForm, fourierEnergy, h1, h2]

private lemma zakaiForm_zero_one {ε : ℝ} (hε : 0 < ε) (μ : SignedMeasure E) :
    zakaiForm ε (0 : E → E) (0 : E → PiLp 2 fun _ : ι ↦ E) (fun _ ↦ (1 : ℝ)) μ
      = smoothEnergy ε μ := by
  have h := zakaiForm_eq_fourier (b := (0 : E → E)) (σ := (0 : E → PiLp 2 fun _ : ι ↦ E))
    (g := fun _ ↦ (1 : ℝ)) (Kb := 0) (Kσ := 0) (Cg := 1) measurable_const (by simp)
    measurable_const (by simp) measurable_const (by simp) hε μ
  have hc : (2 * π) ^ Module.finrank ℝ E ≠ 0 := by positivity
  refine mul_left_cancel₀ hc (h.trans ?_)
  rw [smoothEnergy_eq_fourier hε]
  exact integral_congr_ae (ae_of_all _ fun l ↦ by
    simp only [← fourierForm_zero_one (ι := ι)])

/-- Fubini for the energy. -/
private lemma integral_smoothEnergy_eq_fourier (hζ : Measurable ζ) (hη : Measurable η)
    (hS : Integrable (fun x ↦ ((ζ x).real univ + (η x).real univ) ^ 2) π') {ε : ℝ} (hε : 0 < ε) :
    (2 * π) ^ Module.finrank ℝ E * ∫ x, smoothEnergy ε
        ((ζ x).toSignedMeasure - (η x).toSignedMeasure) ∂π'
      = ∫ l, exp (-ε * ‖l‖ ^ 2) * ∫ x, fourierEnergy l
          ((ζ x).toSignedMeasure - (η x).toSignedMeasure) ∂π' := by
  have h := (integral_zakaiForm_eq_fourier (π' := π') (b := fun _ : X ↦ (0 : E → E))
    (σ := fun _ : X ↦ (0 : E → PiLp 2 fun _ : Unit ↦ E)) (g := fun _ _ ↦ (1 : ℝ)) (Lb := 0)
    (Lσ := 0) (Kb := 0) (Kσ := 0) (Cg := 1) measurable_const measurable_const measurable_const
    (fun _ ↦ ⟨LipschitzWith.const 0, by simp, LipschitzWith.const 0, by simp, measurable_const,
      by simp⟩) hζ hη hS hε).2.2
  simpa only [fourierForm_zero_one, zakaiForm_zero_one hε] using h

/-- The Gaussian average of `fourierEnergy` converges. -/
private lemma integrable_exp_mul_fourierEnergy {ε : ℝ} (hε : 0 < ε) (μ : SignedMeasure E) :
    Integrable fun l ↦ exp (-ε * ‖l‖ ^ 2) * fourierEnergy l μ := by
  have h := (integral_zakaiForm_eq_fourier (π' := Measure.dirac ()) (b := fun _ ↦ (0 : E → E))
    (σ := fun _ ↦ (0 : E → PiLp 2 fun _ : Unit ↦ E)) (g := fun _ _ ↦ (1 : ℝ)) (Lb := 0)
    (Lσ := 0) (Kb := 0) (Kσ := 0) (Cg := 1) measurable_const measurable_const measurable_const
    (fun _ ↦ ⟨LipschitzWith.const 0, by simp, LipschitzWith.const 0, by simp, measurable_const,
      by simp⟩) (ζ := fun _ ↦ μ.toJordanDecomposition.posPart)
    (η := fun _ ↦ μ.toJordanDecomposition.negPart) measurable_const measurable_const
    (integrable_const _) hε).2.1
  have hμ : μ.toJordanDecomposition.posPart.toSignedMeasure
      - μ.toJordanDecomposition.negPart.toSignedMeasure = μ :=
    μ.toSignedMeasure_toJordanDecomposition
  simpa only [fourierForm_zero_one, hμ, integral_dirac] using h

end fubini

/-! ## From one frequency to the smoothed energy -/

variable [IsProbabilityMeasure P] {T : ℝ≥0} {b : ℝ≥0 → Ω → E → E}
  {σ : ℝ≥0 → Ω → E → PiLp 2 fun _ : ι ↦ E} {g : ℝ≥0 → Ω → E → G} {Lb Lσ : ℝ≥0} {Kb Kσ Cg : ℝ}
  {K : ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- The squared mass is integrable in time and chance. -/
private lemma lintegral_mass_sq_prod_ne_top [SFinite P] {F : Type*} [MeasurableSpace F]
    {ζ : ℝ≥0 → Ω → Measure F} (hζ : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2)
    {t : ℝ≥0} (hK : ∀ s ≤ t, ∫⁻ ω, ζ s ω univ ^ 2 ∂P ≤ K) :
    ∫⁻ p, ζ p.1 p.2 univ ^ 2 ∂((timeMeasure.restrict (Ioc 0 t)).prod P) ≠ ∞ := by
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2 univ ^ 2 :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hζ).pow_const 2
  rw [lintegral_prod _ hm.aemeasurable]
  have h1 : ∫⁻ s in Ioc 0 t, ∫⁻ ω, ζ s ω univ ^ 2 ∂P ∂timeMeasure
      ≤ ∫⁻ _ in Ioc 0 t, (K : ℝ≥0∞) ∂timeMeasure :=
    setLIntegral_mono measurable_const fun s hs ↦ hK s hs.2
  refine (h1.trans_lt ?_).ne
  rw [setLIntegral_const, timeMeasure_Ioc]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- **From one frequency to the smoothed energy.** If the second moments of the Fourier transform of
`ζ₁ t - ζ₂ t` are those of `ξ` plus the time integral of `fourierForm`, at each frequency `l`, then
the expected smoothed energy of `ζ₁ t - ζ₂ t` is that of `ξ` plus the time integral of
`zakaiForm`. -/
theorem integral_smoothEnergy_sub_eq
    (hb : Measurable fun p : (ℝ≥0 × Ω) × E ↦ b p.1.1 p.1.2 p.2)
    (hσ : Measurable fun p : (ℝ≥0 × Ω) × E ↦ σ p.1.1 p.1.2 p.2)
    (hg : Measurable fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.1.2 p.2)
    (hcoef : ∀ s ω, ZakaiCoeffBounds (b s ω) (σ s ω) (g s ω) Lb Lσ Kb Kσ Cg)
    {ζ₁ ζ₂ : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ₁ t ω)]
    [∀ t ω, IsFiniteMeasure (ζ₂ t ω)] (hζ₁ : Measurable fun p : ℝ≥0 × Ω ↦ ζ₁ p.1 p.2)
    (hζ₂ : Measurable fun p : ℝ≥0 × Ω ↦ ζ₂ p.1 p.2) {t : ℝ≥0}
    (hK₁ : ∀ s ≤ t, ∫⁻ ω, ζ₁ s ω univ ^ 2 ∂P ≤ K) (hK₂ : ∀ s ≤ t, ∫⁻ ω, ζ₂ s ω univ ^ 2 ∂P ≤ K)
    {ξ : SignedMeasure E}
    (h : ∀ l, ∫ ω, fourierEnergy l ((ζ₁ t ω).toSignedMeasure - (ζ₂ t ω).toSignedMeasure) ∂P
      = fourierEnergy l ξ + ∫ s in Ioc 0 t, ∫ ω, fourierForm l (b s ω) (σ s ω) (g s ω)
        ((ζ₁ s ω).toSignedMeasure - (ζ₂ s ω).toSignedMeasure) ∂P ∂timeMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, smoothEnergy ε ((ζ₁ t ω).toSignedMeasure - (ζ₂ t ω).toSignedMeasure) ∂P
      = smoothEnergy ε ξ + ∫ s in Ioc 0 t, ∫ ω, zakaiForm ε (b s ω) (σ s ω) (g s ω)
        ((ζ₁ s ω).toSignedMeasure - (ζ₂ s ω).toSignedMeasure) ∂P ∂timeMeasure := by
  have hζ₁t : Measurable (ζ₁ t) := hζ₁.comp measurable_prodMk_left
  have hζ₂t : Measurable (ζ₂ t) := hζ₂.comp measurable_prodMk_left
  have hSt : Integrable (fun ω ↦ ((ζ₁ t ω).real univ + (ζ₂ t ω).real univ) ^ 2) P :=
    ((memLp_two_real_univ hζ₁t ((hK₁ t le_rfl).trans_lt ENNReal.coe_lt_top).ne).add
      (memLp_two_real_univ hζ₂t ((hK₂ t le_rfl).trans_lt ENNReal.coe_lt_top).ne)).integrable_sq
  have hS : Integrable (fun p : ℝ≥0 × Ω ↦ ((ζ₁ p.1 p.2).real univ + (ζ₂ p.1 p.2).real univ) ^ 2)
      ((timeMeasure.restrict (Ioc 0 t)).prod P) :=
    ((memLp_two_real_univ (κ := fun p : ℝ≥0 × Ω ↦ ζ₁ p.1 p.2) hζ₁
      (lintegral_mass_sq_prod_ne_top hζ₁ hK₁)).add
      (memLp_two_real_univ (κ := fun p : ℝ≥0 × Ω ↦ ζ₂ p.1 p.2) hζ₂
        (lintegral_mass_sq_prod_ne_top hζ₂ hK₂))).integrable_sq
  obtain ⟨hz, hf, hzf⟩ := integral_zakaiForm_eq_fourier
    (b := fun p : ℝ≥0 × Ω ↦ b p.1 p.2) (σ := fun p : ℝ≥0 × Ω ↦ σ p.1 p.2)
    (g := fun p : ℝ≥0 × Ω ↦ g p.1 p.2) hb hσ hg (fun p ↦ hcoef p.1 p.2) hζ₁ hζ₂ hS hε
  have hc : (2 * π) ^ Module.finrank ℝ E ≠ 0 := by positivity
  refine mul_left_cancel₀ hc ((integral_smoothEnergy_eq_fourier hζ₁t hζ₂t hSt hε).trans ?_)
  -- the drift at a fixed frequency is integrable in time and chance
  have h2 (l : E) : ∫ s in Ioc 0 t, ∫ ω, fourierForm l (b s ω) (σ s ω) (g s ω)
      ((ζ₁ s ω).toSignedMeasure - (ζ₂ s ω).toSignedMeasure) ∂P ∂timeMeasure
      = ∫ p, fourierForm l (b p.1 p.2) (σ p.1 p.2) (g p.1 p.2)
        ((ζ₁ p.1 p.2).toSignedMeasure - (ζ₂ p.1 p.2).toSignedMeasure)
          ∂((timeMeasure.restrict (Ioc 0 t)).prod P) := by
    rw [integral_prod]
    have hsm := (stronglyMeasurable_fourierForm (b := fun p : ℝ≥0 × Ω ↦ b p.1 p.2)
      (σ := fun p : ℝ≥0 × Ω ↦ σ p.1 p.2) (g := fun p : ℝ≥0 × Ω ↦ g p.1 p.2) hb hσ hg
      (fun p ↦ hcoef p.1 p.2) hζ₁ hζ₂).comp_measurable (measurable_prodMk_left (x := l))
    exact (hS.const_mul _).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (hcoef p.1 p.2).abs_fourierForm_le l _ _)
  rw [mul_add, ← integral_prod _ hz, hzf, smoothEnergy_eq_fourier hε,
    ← integral_add (integrable_exp_mul_fourierEnergy hε ξ) hf]
  refine integral_congr_ae (ae_of_all _ fun l ↦ ?_)
  simp only [h l, h2, mul_add]

/-! ## Positive measures -/

/-- Monotonicity of the integral when only the larger function is known to be integrable. -/
lemma integral_le_integral_of_nonneg_right {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f h : X → ℝ} (hh : Integrable h m) (h0 : 0 ≤ᵐ[m] h) (hle : f ≤ᵐ[m] h) :
    ∫ x, f x ∂m ≤ ∫ x, h x ∂m := by
  by_cases hf : Integrable f m
  · exact integral_mono_ae hf hh hle
  · rw [integral_undef hf]; exact integral_nonneg_of_ae h0

section positive
variable {ζ : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ t ω)]

omit [IsProbabilityMeasure P] in
/-- The energy is integrable if the mass has a second moment. -/
private lemma integrable_smoothEnergy (hζ : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2) {t : ℝ≥0}
    (hK : ∫⁻ ω, ζ t ω univ ^ 2 ∂P ≤ K) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω ↦ smoothEnergy ε (ζ t ω).toSignedMeasure) P ∧
      ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P
        ≤ (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * K := by
  have hζt : Measurable (ζ t) := hζ.comp measurable_prodMk_left
  have hmass : Measurable fun ω ↦ ζ t ω univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp hζt
  have h1 (ω : Ω) : ENNReal.ofReal ((ζ t ω).real univ ^ 2) = ζ t ω univ ^ 2 := by
    rw [ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : Integrable (fun ω ↦ (ζ t ω).real univ ^ 2) P := by
    refine ⟨(hmass.ennreal_toReal.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simp_rw [h1]
    exact hK.trans_lt ENNReal.coe_lt_top
  have h3 : ∫ ω, (ζ t ω).real univ ^ 2 ∂P ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) h2.1]
    simp_rw [h1]
    exact ENNReal.toReal_le_coe_of_le_coe hK
  have h4 := h2.const_mul ((2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have h5 (ω : Ω) := smoothEnergy_le_mass (ζ t ω) hε
  have h6 : Integrable (fun ω ↦ smoothEnergy ε (ζ t ω).toSignedMeasure) P :=
    h4.mono' (measurable_smoothEnergy hζt ε).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [norm_of_nonneg (smoothEnergy_nonneg _ _)]; exact h5 ω)
  refine ⟨h6, (integral_mono h6 h4 h5).trans ?_⟩
  rw [integral_const_mul]
  gcongr

/-- **The energy bound.** Suppose that the expected smoothed energy of `ζ t` is that of the initial
value `ξ` plus the time integral of `zakaiForm`. Then it is at most `‖T_ε ξ‖² exp (M t)`, with
`M = zakaiConst m Lb Lσ Cg`. -/
theorem integral_smoothEnergy_le
    (hcoef : ∀ s ω, ZakaiCoeffBounds (b s ω) (σ s ω) (g s ω) Lb Lσ Kb Kσ Cg)
    (hζ : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2)
    (hK : ∀ t ≤ T, ∫⁻ ω, ζ t ω univ ^ 2 ∂P ≤ K) {ξ : SignedMeasure E} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ≤ T, ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P = smoothEnergy ε ξ
      + ∫ s in Ioc 0 t, ∫ ω, zakaiForm ε (b s ω) (σ s ω) (g s ω) (ζ s ω).toSignedMeasure ∂P
        ∂timeMeasure) :
    ∀ t ≤ T, ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P
      ≤ smoothEnergy ε ξ * exp (zakaiConst (Module.finrank ℝ E) Lb Lσ Cg * t) := by
  have hM0 := zakaiConst_nonneg (Module.finrank ℝ E) Lb Lσ Cg
  generalize hM : zakaiConst (Module.finrank ℝ E) Lb Lσ Cg = M at hM0 ⊢
  have hum : Measurable fun t ↦ ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P :=
    (StronglyMeasurable.integral_prod_right (f := fun t ω ↦ smoothEnergy ε (ζ t ω).toSignedMeasure)
      (measurable_smoothEnergy hζ ε).stronglyMeasurable).measurable
  have h0 (t : ℝ≥0) : 0 ≤ ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P :=
    integral_nonneg fun _ ↦ smoothEnergy_nonneg _ _
  have hi : IntegrableOn (fun t ↦ ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P) (Ioc 0 T)
      timeMeasure := by
    refine Measure.integrableOn_of_bounded (M := (2 * π * (2 * ε)) ^
      (-(Module.finrank ℝ E : ℝ) / 2) * K) (by simp [timeMeasure_Ioc]) hum.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    rw [norm_of_nonneg (h0 s)]
    exact (integrable_smoothEnergy hζ (hK s hs.2) hε).2
  refine Volterra.gronwall_timeMeasure (smoothEnergy_nonneg ε ξ) hM0 hi
    (fun t ht ↦ (integrable_smoothEnergy hζ (hK t ht) hε).2) fun t ht ↦ ?_
  rw [h t ht, ← integral_const_mul]
  refine add_le_add le_rfl (integral_le_integral_of_nonneg_right
    ((hi.mono_set (Ioc_subset_Ioc_right ht)).const_mul M)
    (ae_of_all _ fun s ↦ mul_nonneg hM0 (h0 s))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)))
  simp only
  rw [← integral_const_mul]
  refine integral_le_integral_of_nonneg_right
    ((integrable_smoothEnergy hζ (hK s (hs.2.trans ht)) hε).1.const_mul M)
    (ae_of_all _ fun ω ↦ mul_nonneg hM0 (smoothEnergy_nonneg _ _)) (ae_of_all _ fun ω ↦ ?_)
  simpa only [totalVariation_toSignedMeasure, hM] using
    (hcoef s ω).zakaiForm_le hε (ζ s ω).toSignedMeasure

/-- The energy bound for all smoothings at once: `E sup_ε ‖T_ε ζ_t‖² ≤ C exp (M t)` if the energies
of the initial value are at most `C`. -/
theorem lintegral_energySup_le
    (hcoef : ∀ s ω, ZakaiCoeffBounds (b s ω) (σ s ω) (g s ω) Lb Lσ Kb Kσ Cg)
    (hζ : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2)
    (hK : ∀ t ≤ T, ∫⁻ ω, ζ t ω univ ^ 2 ∂P ≤ K) {ξ : SignedMeasure E} {C : ℝ}
    (hξ : ∀ ε > 0, smoothEnergy ε ξ ≤ C)
    (h : ∀ ε > 0, ∀ t ≤ T, ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P = smoothEnergy ε ξ
      + ∫ s in Ioc 0 t, ∫ ω, zakaiForm ε (b s ω) (σ s ω) (g s ω) (ζ s ω).toSignedMeasure ∂P
        ∂timeMeasure) :
    ∀ t ≤ T, ∫⁻ ω, energySup (ζ t ω).toSignedMeasure ∂P
      ≤ ENNReal.ofReal (C * exp (zakaiConst (Module.finrank ℝ E) Lb Lσ Cg * t)) := by
  intro t ht
  have hζt : Measurable (ζ t) := hζ.comp measurable_prodMk_left
  unfold energySup
  rw [lintegral_iSup (fun n ↦ (measurable_smoothEnergy hζt _).ennreal_ofReal)
    fun n k h ω ↦ monotone_smoothEnergy_nat _ h]
  refine iSup_le fun n ↦ ?_
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smoothEnergy hζ (hK t ht) hn).1
    (ae_of_all _ fun _ ↦ smoothEnergy_nonneg _ _)]
  refine ENNReal.ofReal_le_ofReal ((integral_smoothEnergy_le hcoef hζ hK hn (h _ hn) t ht).trans ?_)
  gcongr
  exact hξ _ hn

end positive

/-! ## Signed measures -/

/-- **A signed family without initial value vanishes.** Let `D` be a family of signed measures whose
energies are bounded in expectation, and suppose that its expected smoothed energy is the time
integral of `zakaiForm`. Then `D t = 0` almost surely, at each time. -/
theorem ae_eq_zero_of_integral_smoothEnergy_eq {D : ℝ≥0 → Ω → SignedMeasure E} {B : ℝ}
    (hcoef : ∀ s ω, ZakaiCoeffBounds (b s ω) (σ s ω) (g s ω) Lb Lσ Kb Kσ Cg)
    (hD : ∀ ε > 0, Measurable fun p : ℝ≥0 × Ω ↦ smoothEnergy ε (D p.1 p.2))
    (hB : ∀ t ≤ T, ∫⁻ ω, energySup (D t ω) ∂P ≤ ENNReal.ofReal B)
    (h : ∀ ε > 0, ∀ t ≤ T, ∫ ω, smoothEnergy ε (D t ω) ∂P
      = ∫ s in Ioc 0 t, ∫ ω, zakaiForm ε (b s ω) (σ s ω) (g s ω) (D s ω) ∂P ∂timeMeasure) :
    ∀ t ≤ T, ∀ᵐ ω ∂P, D t ω = 0 := by
  have hM0 := zakaiConst_nonneg (Module.finrank ℝ E) Lb Lσ Cg
  have hker (s : ℝ≥0) (ω : Ω) {ε : ℝ} (hε : 0 < ε) := (hcoef s ω).zakaiForm_le hε (D s ω)
  generalize zakaiConst (Module.finrank ℝ E) Lb Lσ Cg = M at hM0 hker
  have hNm : Measurable fun p : ℝ≥0 × Ω ↦ energySup (D p.1 p.2) :=
    .iSup fun n ↦ (hD _ (by positivity)).ennreal_ofReal
  have hN (t : ℝ≥0) : Measurable fun ω ↦ energySup (D t ω) :=
    (hNm.comp (measurable_prodMk_left (x := t)) :)
  have hfin (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ ω, energySup (D t ω) ∂P ≠ ∞ :=
    ((hB t ht).trans_lt ENNReal.ofReal_lt_top).ne
  have hi : IntegrableOn (fun t ↦ (∫⁻ ω, energySup (D t ω) ∂P).toReal) (Ioc 0 T) timeMeasure := by
    refine Measure.integrableOn_of_bounded (M := (ENNReal.ofReal B).toReal)
      (by simp [timeMeasure_Ioc])
      (Measurable.lintegral_prod_right hNm).ennreal_toReal.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    rw [norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB s hs.2)
  -- the kernel estimate, for one smoothing
  have hstep (t : ℝ≥0) (ht : t ≤ T) {ε : ℝ} (hε : 0 < ε) : ∫ ω, smoothEnergy ε (D t ω) ∂P
      ≤ M * ∫ s in Ioc 0 t, (∫⁻ ω, energySup (D s ω) ∂P).toReal ∂timeMeasure := by
    rw [h ε hε t ht, ← integral_const_mul]
    refine integral_le_integral_of_nonneg_right
      ((hi.mono_set (Ioc_subset_Ioc_right ht)).const_mul M)
      (ae_of_all _ fun s ↦ mul_nonneg hM0 ENNReal.toReal_nonneg)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    have hs' := hfin s (hs.2.trans ht)
    have hae := ae_lt_top (hN s) hs'
    simp only
    rw [← integral_toReal (hN s).aemeasurable hae, ← integral_const_mul]
    refine integral_le_integral_of_nonneg_right
      ((integrable_toReal_of_lintegral_ne_top (hN s).aemeasurable hs').const_mul M)
      (ae_of_all _ fun ω ↦ mul_nonneg hM0 ENNReal.toReal_nonneg) ?_
    filter_upwards [hae] with ω hω
    exact (hker s ω hε).trans (mul_le_mul_of_nonneg_left
      (smoothEnergy_totalVariation_le (fun δ hδ ↦ smoothEnergy_le_energySup hω.ne hδ) hε) hM0)
  -- the supremum over the smoothings, and Gronwall's inequality
  have hgron := Volterra.gronwall_timeMeasure (A := 0) le_rfl hM0 hi
    (fun t ht ↦ ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB t ht)) fun t ht ↦ by
    have hr : 0 ≤ M * ∫ s in Ioc 0 t, (∫⁻ ω, energySup (D s ω) ∂P).toReal ∂timeMeasure :=
      mul_nonneg hM0 (integral_nonneg fun s ↦ ENNReal.toReal_nonneg)
    have hDt (n : ℕ) : Measurable fun ω ↦ smoothEnergy (1 / ((n : ℝ) + 1)) (D t ω) :=
      ((hD (1 / ((n : ℝ) + 1)) (by positivity)).comp (measurable_prodMk_left (x := t)) :)
    have h1 : ∫⁻ ω, energySup (D t ω) ∂P
        = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (smoothEnergy (1 / ((n : ℝ) + 1)) (D t ω)) ∂P :=
      lintegral_iSup (fun n ↦ (hDt n).ennreal_ofReal) fun n k h ω ↦ monotone_smoothEnergy_nat _ h
    rw [zero_add]
    refine ENNReal.toReal_le_of_le_ofReal hr (h1.trans_le (iSup_le fun n ↦ ?_))
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hint : Integrable (fun ω ↦ smoothEnergy (1 / ((n : ℝ) + 1)) (D t ω)) P := by
      refine (integrable_toReal_of_lintegral_ne_top (hN t).aemeasurable (hfin t ht)).mono'
        (hDt n).aestronglyMeasurable ?_
      filter_upwards [ae_lt_top (hN t) (hfin t ht)] with ω hω
      rw [norm_of_nonneg (smoothEnergy_nonneg _ _)]
      exact smoothEnergy_le_energySup hω.ne hn
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ smoothEnergy_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (hstep t ht hn)
  intro t ht
  have h0 : ∫⁻ ω, energySup (D t ω) ∂P = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ((hgron t ht).trans_eq (zero_mul _))
      ENNReal.toReal_nonneg)).resolve_right (hfin t ht)
  filter_upwards [(lintegral_eq_zero_iff (hN t)).1 h0] with ω hω
  exact eq_zero_of_energySup_eq_zero hω

omit [IsProbabilityMeasure P] in
/-- The expected energy of a difference. -/
lemma lintegral_energySup_sub_le {ζ₁ ζ₂ : Ω → Measure E} [∀ ω, IsFiniteMeasure (ζ₁ ω)]
    [∀ ω, IsFiniteMeasure (ζ₂ ω)] {B : ℝ} (hζ₁ : Measurable ζ₁) (hζ₂ : Measurable ζ₂)
    (h₁ : ∫⁻ ω, energySup (ζ₁ ω).toSignedMeasure ∂P ≤ ENNReal.ofReal B)
    (h₂ : ∫⁻ ω, energySup (ζ₂ ω).toSignedMeasure ∂P ≤ ENNReal.ofReal B) :
    ∫⁻ ω, energySup ((ζ₁ ω).toSignedMeasure - (ζ₂ ω).toSignedMeasure) ∂P
      ≤ ENNReal.ofReal (4 * B) := by
  have hm₁ : Measurable fun ω ↦ energySup (ζ₁ ω).toSignedMeasure :=
    .iSup fun n ↦ (measurable_smoothEnergy hζ₁ _).ennreal_ofReal
  have hm₂ : Measurable fun ω ↦ energySup (ζ₂ ω).toSignedMeasure :=
    .iSup fun n ↦ (measurable_smoothEnergy hζ₂ _).ennreal_ofReal
  refine (lintegral_mono fun ω ↦ energySup_sub_le (ζ₁ ω) (ζ₂ ω)).trans ?_
  rw [lintegral_add_left (hm₁.const_mul 2), lintegral_const_mul _ hm₁, lintegral_const_mul _ hm₂]
  calc _ ≤ 2 * ENNReal.ofReal B + 2 * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (4 * B) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]; ring

end MathFinLib
