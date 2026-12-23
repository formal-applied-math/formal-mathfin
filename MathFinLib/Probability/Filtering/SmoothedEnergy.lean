/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Analysis.FiniteMeasureFamily
public import MathFinLib.Probability.Gaussian.GaussianKernel
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# The energy of a smoothed signed measure

Let `μ` be a finite signed measure on a finite-dimensional Euclidean space `E` of dimension `m`, and
let `T_ε μ` be its convolution with the centred Gaussian density `ψ_ε` of variance `ε`. The number
`‖T_ε μ‖²`, the squared norm in `L²(E)`, is called the smoothed energy. Because `T_ε` is
self-adjoint and `T_ε T_ε = T_{2ε}`, it is the double integral of `ψ_{2ε}(y - z)` against `μ ⊗ μ`.
It is also a Gaussian average of the squared modulus of the Fourier transform of `μ`, so it
decreases in `ε`.

If the energies are bounded in `ε`, then `μ` has a density in `L²`, and the squared norm of the
density is the supremum of the energies. The proof is by duality and uses no weak compactness. For
`f` continuous with compact support, `∫ f dμ` is the limit of `∫ f T_ε μ dx`, so it is at most
`√C ‖f‖`. By density the bound passes to bounded measurable `f` in `L²`, and with the sign of `μ` as
a weight it passes from `μ` to the total variation `|μ|`. A Lebesgue null set therefore has mass
zero, and testing with the truncated density bounds its norm.

The same argument gives `‖T_ε |μ|‖² ≤ C` for a signed measure. A linear uniqueness proof needs this,
because the kernel estimate for the Zakai equation bounds the drift for `μ` by the energy of `|μ|`.

## Main definitions

* `gaussSmooth`: the convolution `T_ε μ`.
* `smoothEnergy`: the squared `L²` norm of `T_ε μ`.
* `fourierEnergy`: the squared modulus of the Fourier transform of `μ` at one frequency.
* `energySup`: the supremum of the smoothed energies over `ε > 0`, in `[0, ∞]`.

## Main results

* `smoothEnergy_eq`, `smoothEnergy_toSignedMeasure`: the energy as a double integral.
* `smoothEnergy_eq_fourier`: `(2π)^m ‖T_ε μ‖² = ∫ exp (-ε ‖l‖²) fourierEnergy l μ dl`.
* `smoothEnergy_totalVariation_le`: a bound on the energies of `μ` holds for `|μ|` too.
* `exists_density_of_smoothEnergy_le`: a signed measure with bounded energies has an `L²` density.
* `exists_nonneg_density_of_smoothEnergy_le`: the same for a finite positive measure, with a
  nonnegative density whose squared norm is the least upper bound of the energies.
* `smoothEnergy_withDensity_le`: the converse bound for a measure with a density in `L²`.
* `absolutelyContinuous_of_energySup`: a finite supremum is the squared `L²` norm of the density.
* `measurable_smoothEnergy`, `measurable_smoothEnergy_sub`: measurability along a family.

## References

* [A. Calvia and G. Ferrari, *Nonlinear Filtering of Partially Observed Systems Arising in Singular
  Stochastic Optimal Control*][CalviaFerrari2022], §4

## Tags

Gaussian smoothing, signed measure, L2 energy, Fourier transform, square integrable density, total
variation, MSC 60G35, MSC 42B10, MSC 28A33
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The smoothed energy -/

/-- The smoothed measure `T_ε μ`, the convolution of `μ` with the Gaussian density. -/
noncomputable def gaussSmooth (ε : ℝ) (μ : SignedMeasure E) (x : E) : ℝ :=
  ∫ᵛ y, gaussKernel ε (x - y) ∂<•μ

/-- The squared `L²` norm of `T_ε μ`. -/
noncomputable def smoothEnergy (ε : ℝ) (μ : SignedMeasure E) : ℝ := ∫ x, gaussSmooth ε μ x ^ 2

/-- The squared modulus of the Fourier transform of `μ` at `l`. -/
noncomputable def fourierEnergy (l : E) (μ : SignedMeasure E) : ℝ :=
  (∫ᵛ y, cos ⟪l, y⟫ ∂<•μ) ^ 2 + (∫ᵛ y, sin ⟪l, y⟫ ∂<•μ) ^ 2

section weights
variable {κ : Measure E} [IsFiniteMeasure κ] {s : E → ℝ}

/-- The squared `L²` norm of a smoothed weighted measure as a double integral. -/
private lemma integral_sq_smooth (hs : Measurable s)
    (hs1 : ∀ x, |s x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, (∫ y, s y * gaussKernel ε (x - y) ∂κ) ^ 2
      = ∫ p, s p.1 * s p.2 * gaussKernel (2 * ε) (p.1 - p.2) ∂(κ.prod κ) := by
  have h (x : E) : (∫ y, s y * gaussKernel ε (x - y) ∂κ) ^ 2 = ∫ p, s p.1 * s p.2 *
      (gaussKernel ε (x - p.1) * gaussKernel ε (x - p.2)) ∂(κ.prod κ) := by
    rw [sq, ← integral_prod_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
  simp_rw [h]
  rw [integral_integral_swap]
  · simp_rw [integral_const_mul, integral_gaussKernel_mul hε]
  · have hm : Measurable (Function.uncurry fun (x : E) (p : E × E) ↦ s p.1 * s p.2 *
        (gaussKernel ε (x - p.1) * gaussKernel ε (x - p.2))) := by
      unfold Function.uncurry; fun_prop
    have hb : Integrable (fun q : E × (E × E) ↦ gaussKernel ε (q.1 - q.2.1) *
        (2 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (volume.prod (κ.prod κ)) := by
      refine Integrable.mul_const ?_ _
      rw [integrable_prod_iff' (by fun_prop)]
      refine ⟨ae_of_all _ fun p ↦ (integrable_gaussKernel hε).comp_sub_right p.1, ?_⟩
      simp_rw [norm_of_nonneg (gaussKernel_nonneg hε _)]
      simp_rw [integral_sub_right_eq_self (gaussKernel ε : E → ℝ), integral_gaussKernel hε]
      exact integrable_const _
    refine hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simp only [Function.uncurry, norm_mul, norm_eq_abs, abs_of_pos (gaussKernel_pos hε _)]
    have h1 : |s q.2.1| * |s q.2.2| ≤ 1 :=
      (mul_le_mul (hs1 _) (hs1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 := gaussKernel_le hε (q.1 - q.2.2)
    have h3 := gaussKernel_nonneg hε (q.1 - q.2.1)
    have h4 := gaussKernel_nonneg hε (q.1 - q.2.2)
    calc _ ≤ 1 * (gaussKernel ε (q.1 - q.2.1) * gaussKernel ε (q.1 - q.2.2)) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr

/-- The double integral of `ψ_{2ε}` is a sum of squares under a Gaussian weight. -/
private lemma integral_gaussKernel_form (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    (2 * π) ^ Module.finrank ℝ E *
        ∫ p, s p.1 * s p.2 * gaussKernel (2 * ε) (p.1 - p.2) ∂(κ.prod κ)
      = ∫ l, exp (-ε * ‖l‖ ^ 2) * ((∫ y, s y * cos ⟪l, y⟫ ∂κ) ^ 2
          + (∫ y, s y * sin ⟪l, y⟫ ∂κ) ^ 2) := by
  have h (l : E) := integral_prod_cos (κ := κ) hs hs1 (f := fun _ ↦ 1) (h := fun _ ↦ 1)
    measurable_const measurable_const (C := 1) (D := 1) (by simp) (by simp) l
  simp only [one_mul, ← sq, one_pow] at h
  simp_rw [← h, ← integral_const_mul (exp _), mul_left_comm (exp _) (s _ * s _)]
  rw [← integral_form_swap hs hs1 (by unfold Function.uncurry; fun_prop)
    (integrable_exp_neg_mul_sq_norm hε)]
  · simp_rw [integral_exp_mul_cos hε, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
  · intro l p
    rw [abs_mul, abs_exp]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

/-- The energy grows as the smoothing gets weaker. -/
private lemma integral_gaussKernel_form_anti (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) {ε δ : ℝ}
    (hε : 0 < ε) (h : ε ≤ δ) :
    ∫ p, s p.1 * s p.2 * gaussKernel (2 * δ) (p.1 - p.2) ∂(κ.prod κ)
      ≤ ∫ p, s p.1 * s p.2 * gaussKernel (2 * ε) (p.1 - p.2) ∂(κ.prod κ) := by
  have hδ := hε.trans_le h
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (2 * π) ^ Module.finrank ℝ E)
  rw [integral_gaussKernel_form hs hs1 hε, integral_gaussKernel_form hs hs1 hδ]
  have hb {f : E → ℝ} (hf : ∀ x, |f x| ≤ 1) : (∫ y, s y * f y ∂κ) ^ 2 ≤ κ.real univ ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> [refine neg_le_of_abs_le ?_; refine le_of_abs_le ?_] <;>
    · refine (norm_integral_le_of_norm_le_const (μ := κ) (f := fun y ↦ s y * f y) (C := 1)
        (ae_of_all _ fun x ↦ ?_)).trans_eq (one_mul _)
      rw [norm_mul]
      exact (mul_le_mul (hs1 _) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine integral_mono_of_nonneg (ae_of_all _ fun l ↦ by positivity)
    (((integrable_exp_neg_mul_sq_norm hε).mul_const (κ.real univ ^ 2 + κ.real univ ^ 2)).mono'
      ?_ (ae_of_all _ fun l ↦ ?_)) (ae_of_all _ fun l ↦ ?_)
  · have h1 : StronglyMeasurable fun l : E ↦ ∫ y, s y * cos ⟪l, y⟫ ∂κ :=
      StronglyMeasurable.integral_prod_right (f := fun l y ↦ s y * cos ⟪l, y⟫)
        (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))
    have h2 : StronglyMeasurable fun l : E ↦ ∫ y, s y * sin ⟪l, y⟫ ∂κ :=
      StronglyMeasurable.integral_prod_right (f := fun l y ↦ s y * sin ⟪l, y⟫)
        (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))
    exact ((by fun_prop : Continuous fun l : E ↦ exp (-ε * ‖l‖ ^ 2)).stronglyMeasurable.mul
      ((h1.pow 2).add (h2.pow 2))).aestronglyMeasurable
  · rw [norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb fun x ↦ abs_cos_le_one _)
      (hb fun x ↦ abs_sin_le_one _)) (exp_pos _).le
  · simp only
    gcongr

end weights

/-- The energy as a double integral against the total variation. -/
lemma smoothEnergy_eq {μ : SignedMeasure E} {s : E → ℝ} (hsm : Measurable s)
    (hs1 : ∀ x, |s x| = 1)
    (hs : ∀ f : E → ℝ, ∫ᵛ x, f x ∂<•μ = ∫ x, s x * f x ∂μ.totalVariation) {ε : ℝ} (hε : 0 < ε) :
    smoothEnergy ε μ = ∫ p, s p.1 * s p.2 * gaussKernel (2 * ε) (p.1 - p.2)
      ∂(μ.totalVariation.prod μ.totalVariation) := by
  simp_rw [smoothEnergy, gaussSmooth, hs]
  exact integral_sq_smooth hsm (fun x ↦ (hs1 x).le) hε

/-- The energy of a positive measure as a double integral. -/
lemma smoothEnergy_toSignedMeasure (κ : Measure E) [IsFiniteMeasure κ] {ε : ℝ} (hε : 0 < ε) :
    smoothEnergy ε κ.toSignedMeasure
      = ∫ p, gaussKernel (2 * ε) (p.1 - p.2) ∂(κ.prod κ) := by
  have h := integral_sq_smooth (κ := κ) (s := fun _ ↦ 1) measurable_const (by simp) hε
  simpa [smoothEnergy, gaussSmooth] using h

lemma smoothEnergy_nonneg (ε : ℝ) (μ : SignedMeasure E) : 0 ≤ smoothEnergy ε μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The energy grows as the smoothing gets weaker. -/
lemma smoothEnergy_anti (μ : SignedMeasure E) {ε δ : ℝ} (hε : 0 < ε) (h : ε ≤ δ) :
    smoothEnergy δ μ ≤ smoothEnergy ε μ := by
  have hsm := measurable_jordanSign μ
  have hs1 := abs_jordanSign μ
  have hs (f : E → ℝ) := integral_eq_jordanSign_smul μ f
  simp only [smul_eq_mul] at hs
  rw [smoothEnergy_eq hsm hs1 hs hε, smoothEnergy_eq hsm hs1 hs (hε.trans_le h)]
  exact integral_gaussKernel_form_anti hsm (fun x ↦ (hs1 x).le) hε h

/-- Up to the factor `(2π)^m`, the energy is the Gaussian average of the squared modulus of the
Fourier transform. -/
theorem smoothEnergy_eq_fourier {ε : ℝ} (hε : 0 < ε) (μ : SignedMeasure E) :
    (2 * π) ^ Module.finrank ℝ E * smoothEnergy ε μ
      = ∫ l, exp (-ε * ‖l‖ ^ 2) * fourierEnergy l μ := by
  rw [smoothEnergy_eq (measurable_jordanSign μ) (abs_jordanSign μ)
    (integral_eq_jordanSign_smul μ) hε, integral_gaussKernel_form (measurable_jordanSign μ)
    (fun x ↦ (abs_jordanSign μ x).le) hε]
  simp_rw [fourierEnergy, integral_eq_jordanSign_smul μ, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- The integrals of `cos ⟪l, ·⟫` and `sin ⟪l, ·⟫` against a translated measure: a rotation. -/
lemma integral_cos_sin_map_add (ξ : Measure E) [IsFiniteMeasure ξ] (l v : E) :
    ∫ x, cos ⟪l, x⟫ ∂ξ.map (· + v)
        = (∫ x, cos ⟪l, x⟫ ∂ξ) * cos ⟪l, v⟫ - (∫ x, sin ⟪l, x⟫ ∂ξ) * sin ⟪l, v⟫ ∧
      ∫ x, sin ⟪l, x⟫ ∂ξ.map (· + v)
        = (∫ x, sin ⟪l, x⟫ ∂ξ) * cos ⟪l, v⟫ + (∫ x, cos ⟪l, x⟫ ∂ξ) * sin ⟪l, v⟫ := by
  have hv : AEMeasurable (· + v) ξ := by fun_prop
  have hc : Integrable (fun x ↦ cos ⟪l, x⟫) ξ :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ abs_cos_le_one _)
  have hs : Integrable (fun x ↦ sin ⟪l, x⟫) ξ :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ abs_sin_le_one _)
  rw [integral_map hv (by fun_prop), integral_map hv (by fun_prop)]
  simp only [inner_add_right, cos_add, sin_add]
  rw [integral_sub (hc.mul_const _) (hs.mul_const _), integral_add (hs.mul_const _)
    (hc.mul_const _)]
  simp only [integral_mul_const, and_self]

/-! ## Bounded energies and densities -/

section smooth
variable (μ : SignedMeasure E) {ε : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma gaussSmooth_eq (x : E) : gaussSmooth ε μ x
    = ∫ y, jordanSign μ y * gaussKernel ε (x - y) ∂μ.totalVariation := by
  rw [gaussSmooth, integral_eq_jordanSign_smul]; rfl

private lemma measurable_gaussSmooth : Measurable (gaussSmooth ε μ) := by
  have h := measurable_jordanSign μ
  simp_rw [funext (gaussSmooth_eq μ (ε := ε))]
  exact (StronglyMeasurable.integral_prod_right
    (f := fun x y ↦ jordanSign μ y * gaussKernel ε (x - y))
    (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))).measurable

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma abs_gaussSmooth_le (hε : 0 < ε) (x : E) : |gaussSmooth ε μ x|
    ≤ (2 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2) * μ.totalVariation.real univ := by
  rw [gaussSmooth_eq]
  refine norm_integral_le_of_norm_le_const (μ := μ.totalVariation)
    (f := fun y ↦ jordanSign μ y * gaussKernel ε (x - y)) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_eq_abs, abs_jordanSign, one_mul, norm_of_nonneg (gaussKernel_nonneg hε _)]
  exact gaussKernel_le hε _

/-- The smoothed measure is an integrable function. -/
private lemma integrable_gaussSmooth (hε : 0 < ε) : Integrable (gaussSmooth ε μ) := by
  have h := measurable_jordanSign μ
  simp_rw [funext (gaussSmooth_eq μ (ε := ε))]
  have hb : Integrable (fun q : E × E ↦ jordanSign μ q.2 * gaussKernel ε (q.1 - q.2))
      (volume.prod μ.totalVariation) := by
    rw [integrable_prod_iff' (by fun_prop)]
    have h0 (y : E) : Integrable (fun x ↦ jordanSign μ y * gaussKernel ε (x - y)) :=
      ((integrable_gaussKernel hε).comp_sub_right y).const_mul _
    refine ⟨ae_of_all _ h0, ?_⟩
    have h1 (y : E) : ∫ x, ‖jordanSign μ y * gaussKernel ε (x - y)‖ = 1 := by
      simp_rw [norm_mul, norm_eq_abs, abs_jordanSign, one_mul, abs_of_pos (gaussKernel_pos hε _)]
      rw [integral_sub_right_eq_self (gaussKernel ε : E → ℝ), integral_gaussKernel hε]
    exact (integrable_const (1 : ℝ)).congr (ae_of_all _ fun y ↦ (h1 y).symm)
  exact hb.integral_prod_left

/-- The smoothed measure is square integrable. -/
lemma memLp_gaussSmooth (hε : 0 < ε) : MemLp (gaussSmooth ε μ) 2 := by
  rw [memLp_two_iff_integrable_sq (measurable_gaussSmooth μ).aestronglyMeasurable]
  simp_rw [sq]
  exact (integrable_gaussSmooth μ hε).bdd_mul (measurable_gaussSmooth μ).aestronglyMeasurable
    (ae_of_all _ (abs_gaussSmooth_le μ hε))

/-- The energy is the integral of the doubly smoothed measure against the measure. -/
lemma smoothEnergy_eq_integral (hε : 0 < ε) :
    smoothEnergy ε μ = ∫ᵛ y, gaussSmooth (2 * ε) μ y ∂<•μ := by
  have hsm := measurable_jordanSign μ
  rw [smoothEnergy_eq hsm (abs_jordanSign μ) (integral_eq_jordanSign_smul μ) hε,
    integral_eq_jordanSign_smul, integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [gaussSmooth_eq, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  · refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      ((2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, abs_jordanSign, abs_jordanSign, one_mul,
      one_mul, norm_of_nonneg (gaussKernel_nonneg (by positivity) _)]
    exact gaussKernel_le (by positivity) _

/-- The adjoint of the smoothing. -/
lemma integral_smooth_eq (hε : 0 < ε) {f : E → ℝ} (hf : Integrable f) :
    ∫ᵛ y, (∫ x, gaussKernel ε (x - y) * f x) ∂<•μ = ∫ x, f x * gaussSmooth ε μ x := by
  have hsm := measurable_jordanSign μ
  rw [integral_eq_jordanSign_smul]
  simp_rw [gaussSmooth_eq, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap]
  · exact integral_congr_ae (ae_of_all _ fun x ↦
      integral_congr_ae (ae_of_all _ fun y ↦ by ring))
  · refine ((hf.comp_snd μ.totalVariation).bdd_mul (f := fun q : E × E ↦ jordanSign μ q.1 *
      gaussKernel ε (q.2 - q.1)) (c := (2 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun q ↦ ?_)).congr
      (ae_of_all _ fun q ↦ by simp only [Function.uncurry]; ring)
    rw [norm_mul, norm_eq_abs, abs_jordanSign, one_mul, norm_of_nonneg (gaussKernel_nonneg hε _)]
    exact gaussKernel_le hε _

end smooth

/-- The heat semigroup is an approximate identity. -/
lemma tendsto_integral_gaussKernel_mul {f : E → ℝ} (hf : Continuous f) {D : ℝ}
    (hD : ∀ x, |f x| ≤ D) (y : E) :
    Tendsto (fun ε ↦ ∫ x, gaussKernel ε (x - y) * f x) (𝓝[>] 0) (𝓝 (f y)) := by
  have h1 {ε : ℝ} (hε : 0 < ε) :
      ∫ x, gaussKernel ε (x - y) * f x = ∫ z, gaussKernel 1 z * f (√ε • z + y) := by
    have hs : 0 < √ε := sqrt_pos.2 hε
    have h2 := Measure.integral_comp_smul (volume : Measure E)
      (fun x : E ↦ gaussKernel ε x * f (x + y)) (√ε)
    have h3 : ∫ x, gaussKernel ε (x - y) * f x = ∫ x, gaussKernel ε x * f (x + y) := by
      rw [← integral_sub_right_eq_self (fun x : E ↦ gaussKernel ε x * f (x + y)) y]
      simp
    have h4 (z : E) : gaussKernel ε (√ε • z)
        = (√ε ^ Module.finrank ℝ E)⁻¹ * gaussKernel 1 z := by
      have e1 : (√ε ^ Module.finrank ℝ E)⁻¹ = ε ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
        rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hε.le, ← rpow_neg hε.le]
        congr 1; ring
      have e2 : -(ε * ‖z‖ ^ 2) / (2 * ε) = -‖z‖ ^ 2 / (2 * 1) := by field_simp
      rw [gaussKernel, gaussKernel, e1, norm_smul, norm_of_nonneg hs.le, mul_pow, sq_sqrt hε.le,
        e2, mul_rpow (by positivity) hε.le, mul_one (2 * π)]
      ring
    rw [abs_of_pos (by positivity), smul_eq_mul] at h2
    simp_rw [h4, mul_assoc, integral_const_mul] at h2
    rw [h3]
    exact (mul_left_cancel₀ (by positivity) h2).symm
  have h5 : Tendsto (fun ε : ℝ ↦ ∫ z : E, gaussKernel 1 z * f (√ε • z + y)) (𝓝[>] 0)
      (𝓝 (∫ z : E, gaussKernel 1 z * f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z : E ↦ gaussKernel 1 z * D)
      (Eventually.of_forall fun ε ↦ by fun_prop) (Eventually.of_forall fun ε ↦ ae_of_all _
        fun z ↦ ?_) ((integrable_gaussKernel one_pos).mul_const D) (ae_of_all _ fun z ↦ ?_)
    · rw [norm_mul, norm_of_nonneg (gaussKernel_nonneg one_pos _)]
      exact mul_le_mul_of_nonneg_left (hD _) (gaussKernel_nonneg one_pos _)
    · have hc : Continuous fun ε : ℝ ↦ gaussKernel 1 z * f (√ε • z + y) := by fun_prop
      have h6 := hc.tendsto 0
      simp only [sqrt_zero, zero_smul, zero_add] at h6
      exact h6.mono_left nhdsWithin_le_nhds
  rw [integral_mul_const, integral_gaussKernel one_pos, one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (h1 hε).symm

section duality
variable {μ : SignedMeasure E} {C : ℝ}

/-- Duality for test functions. -/
private lemma abs_integral_le_of_hasCompactSupport (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) {f : E → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    |∫ᵛ y, f y ∂<•μ| ≤ √C * √(∫ x, f x ^ 2) := by
  obtain ⟨D, hD⟩ := hfc.exists_bound_of_continuous hf
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hf2 : MemLp f 2 := hf.memLp_of_hasCompactSupport hfc
  have hlim : Tendsto (fun ε ↦ ∫ᵛ y, (∫ x, gaussKernel ε (x - y) * f x) ∂<•μ) (𝓝[>] 0)
      (𝓝 (∫ᵛ y, f y ∂<•μ)) := by
    have hsm := measurable_jordanSign μ
    simp_rw [integral_eq_jordanSign_smul, smul_eq_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ D)
      (Eventually.of_forall fun ε ↦ ?_) ?_ (integrable_const _) (ae_of_all _ fun y ↦
        (tendsto_integral_gaussKernel_mul hf hD y).const_mul _)
    · exact (hsm.stronglyMeasurable.mul (StronglyMeasurable.integral_prod_right
        (f := fun y x ↦ gaussKernel ε (x - y) * f x)
        (Measurable.stronglyMeasurable
          (by unfold Function.uncurry; fun_prop)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_of_all _ fun y ↦ ?_
      rw [norm_mul, norm_eq_abs, abs_jordanSign, one_mul]
      refine (norm_integral_le_of_norm_le
        (((integrable_gaussKernel hε).comp_sub_right y).mul_const D)
        (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
      · rw [norm_mul, norm_of_nonneg (gaussKernel_nonneg hε _)]
        exact mul_le_mul_of_nonneg_left (hD _) (gaussKernel_nonneg hε _)
      · rw [integral_mul_const, integral_sub_right_eq_self (gaussKernel ε : E → ℝ),
          integral_gaussKernel hε, one_mul]
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_smooth_eq μ hε hfi, mul_comm (√C)]
  refine (abs_integral_mul_le_sqrt_mul_sqrt hf2 (memLp_gaussSmooth μ hε)).trans ?_
  gcongr
  exact hC ε hε

/-- Duality for bounded measurable functions. -/
private lemma abs_integral_le_of_bounded (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) {f : E → ℝ}
    (hf : Measurable f) {D : ℝ} (hD : ∀ x, |f x| ≤ D) (hf2 : MemLp f 2) :
    |∫ᵛ y, f y ∂<•μ| ≤ √C * √(∫ x, f x ^ 2) := by
  have hsm := measurable_jordanSign μ
  set K := √(μ.totalVariation.real univ) with hK
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hb : 0 < √C + K + 1 := by positivity
  set δ := η / (√C + K + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hfκ : MemLp f 2 μ.totalVariation :=
    .of_bound hf.aestronglyMeasurable D (ae_of_all _ hD)
  have hfA : MemLp f (ENNReal.ofReal 2) (volume + μ.totalVariation) := by
    rw [ENNReal.ofReal_ofNat]; exact hf2.add_measure hfκ
  have : IsLocallyFiniteMeasure ((volume : Measure E) + μ.totalVariation) := ⟨fun x ↦ by
    obtain ⟨t, ht, hvt⟩ := (volume : Measure E).finiteAt_nhds x
    exact ⟨t, ht, by rw [add_apply]; exact ENNReal.add_lt_top.2 ⟨hvt, measure_lt_top _ _⟩⟩⟩
  obtain ⟨g, hgc, hfg, hg, hgA⟩ :=
    hfA.exists_hasCompactSupport_integral_rpow_sub_le two_pos (sq_pos_of_pos hδ0)
  rw [ENNReal.ofReal_ofNat] at hfA hgA
  have hg2 : MemLp g 2 volume := hgA.mono_measure (Measure.le_add_right le_rfl)
  have hgκ : MemLp g 2 μ.totalVariation := hgA.mono_measure (Measure.le_add_left le_rfl)
  have hsq (x : E) : ‖f x - g x‖ ^ (2 : ℝ) = (f x - g x) ^ 2 := by
    rw [rpow_two, norm_eq_abs, sq_abs]
  simp_rw [hsq] at hfg
  have i1 : Integrable (fun x ↦ (f x - g x) ^ 2) := (hf2.sub hg2).integrable_sq
  have i2 : Integrable (fun x ↦ (f x - g x) ^ 2) μ.totalVariation := (hfκ.sub hgκ).integrable_sq
  rw [integral_add_measure i1 i2] at hfg
  have h1 : 0 ≤ ∫ x, (f x - g x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x, (f x - g x) ^ 2 ∂μ.totalVariation := integral_nonneg fun _ ↦ sq_nonneg _
  have h3 : √(∫ x, (f x - g x) ^ 2) ≤ δ := sqrt_le_iff.2 ⟨hδ0.le, by linarith⟩
  have h4 : √(∫ x, (f x - g x) ^ 2 ∂μ.totalVariation) ≤ δ := sqrt_le_iff.2 ⟨hδ0.le, by linarith⟩
  have h5 := abs_integral_le_of_hasCompactSupport hC hg hgc
  have h6 := sqrt_integral_sq_le_add hf2 hg2
  have hs2 : MemLp (jordanSign μ) 2 μ.totalVariation :=
    .of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ (abs_jordanSign μ x).le)
  have h7 : |∫ x, jordanSign μ x * (f x - g x) ∂μ.totalVariation| ≤ K * δ := by
    refine (abs_integral_mul_le_sqrt_mul_sqrt hs2 (hfκ.sub hgκ)).trans ?_
    simp_rw [sq, jordanSign_mul_self, ← sq]
    rw [integral_const, smul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left h4 (sqrt_nonneg _)
  have h8 : ∫ᵛ y, f y ∂<•μ = ∫ᵛ y, g y ∂<•μ
      + ∫ x, jordanSign μ x * (f x - g x) ∂μ.totalVariation := by
    rw [integral_eq_jordanSign_smul, integral_eq_jordanSign_smul, ← integral_add]
    · exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
    · exact hs2.integrable_mul hgκ
    · exact hs2.integrable_mul (hfκ.sub hgκ)
  have h9 : √C * √(∫ x, g x ^ 2) ≤ √C * (√(∫ x, f x ^ 2) + δ) := by gcongr; linarith
  have h10 : (√C + K) * δ ≤ η := by
    rw [hδ, mul_div_assoc', div_le_iff₀ hb]; nlinarith
  rw [h8]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The total variation inherits the duality estimate. -/
lemma integral_totalVariation_le (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) {f : E → ℝ}
    (hf : Measurable f) {D : ℝ} (hD : ∀ x, |f x| ≤ D) (hf2 : MemLp f 2) :
    |∫ y, f y ∂μ.totalVariation| ≤ √C * √(∫ x, f x ^ 2) := by
  have hsm := measurable_jordanSign μ
  have hb (x : E) : |jordanSign μ x * f x| ≤ D := by
    rw [abs_mul, abs_jordanSign, one_mul]; exact hD x
  have hsf : MemLp (fun x ↦ jordanSign μ x * f x) 2 :=
    hf2.of_le (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [norm_mul, norm_eq_abs, abs_jordanSign, one_mul])
  have h := abs_integral_le_of_bounded hC (hsm.mul hf) hb hsf
  simp only [Pi.mul_apply, integral_eq_jordanSign_smul, smul_eq_mul, ← mul_assoc,
    jordanSign_mul_self, one_mul, mul_pow] at h
  simpa only [sq (jordanSign μ _), jordanSign_mul_self, one_mul] using h

/-- **The energy of the total variation.** A bound for all smoothings of a signed measure is a
bound for all smoothings of its total variation. -/
theorem smoothEnergy_totalVariation_le (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    smoothEnergy ε μ.totalVariation.toSignedMeasure ≤ C := by
  set ν := μ.totalVariation.toSignedMeasure with hν
  have hC0 : 0 ≤ C := (smoothEnergy_nonneg 1 μ).trans (hC 1 one_pos)
  have h2ε : 0 < 2 * ε := by positivity
  have h1 := integral_totalVariation_le hC (measurable_gaussSmooth ν)
    (abs_gaussSmooth_le ν h2ε) (memLp_gaussSmooth ν h2ε)
  have h2 : ∫ y, gaussSmooth (2 * ε) ν y ∂μ.totalVariation = smoothEnergy ε ν := by
    rw [smoothEnergy_eq_integral ν hε, hν, VectorMeasure.integral_toSignedMeasure]
  have h3 : ∫ x, gaussSmooth (2 * ε) ν x ^ 2 ≤ smoothEnergy ε ν :=
    smoothEnergy_anti ν hε (by linarith)
  rw [h2, abs_of_nonneg (smoothEnergy_nonneg _ _)] at h1
  have h4 : smoothEnergy ε ν ≤ √C * √(smoothEnergy ε ν) := h1.trans (by gcongr)
  exact le_of_le_sqrt_mul_sqrt hC0 h4

/-- A signed measure with bounded energies is absolutely continuous. -/
lemma totalVariation_absolutelyContinuous (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) :
    μ.totalVariation ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 ↦ ?_
  have hae : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] 0 := indicator_meas_zero h0
  have h := integral_totalVariation_le hC (f := B.indicator fun _ ↦ 1)
    (measurable_const.indicator hB) (D := 1) (fun x ↦ by by_cases hx : x ∈ B <;> simp [hx])
    ((memLp_congr_ae hae).2 MemLp.zero)
  have h2 : ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) x ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    simp [hx]
  rw [h2, sqrt_zero, mul_zero, integral_indicator_const _ hB, smul_eq_mul, mul_one,
    abs_of_nonneg measureReal_nonneg] at h
  exact (measureReal_eq_zero_iff).1 (le_antisymm h measureReal_nonneg)

end duality

/-! ### The density of the total variation -/

section density
variable {μ : SignedMeasure E} {C : ℝ}

/-- The density of the total variation. -/
private noncomputable def varDensity (μ : SignedMeasure E) (x : E) : ℝ :=
  (μ.totalVariation.rnDeriv volume x).toReal

private lemma measurable_varDensity (μ : SignedMeasure E) : Measurable (varDensity μ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private lemma varDensity_nonneg (μ : SignedMeasure E) (x : E) : 0 ≤ varDensity μ x :=
  ENNReal.toReal_nonneg

private lemma withDensity_varDensity (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (varDensity μ x)) = μ.totalVariation := by
  rw [← Measure.withDensity_rnDeriv_eq _ _ (totalVariation_absolutelyContinuous hC)]
  refine withDensity_congr_ae ?_
  filter_upwards [μ.totalVariation.rnDeriv_ne_top volume] with x hx
  rw [varDensity, ENNReal.ofReal_toReal hx]

private lemma integral_totalVariation_eq (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) (f : E → ℝ) :
    ∫ x, f x ∂μ.totalVariation = ∫ x, varDensity μ x * f x := by
  conv_lhs => rw [← withDensity_varDensity hC]
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_varDensity μ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [ENNReal.toReal_ofReal (varDensity_nonneg μ x), smul_eq_mul])

/-- The density of the total variation is square-integrable, with the energies as a bound. -/
private lemma memLp_varDensity (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) :
    MemLp (varDensity μ) 2 ∧ ∫ x, varDensity μ x ^ 2 ≤ C := by
  have hC0 : 0 ≤ C := (smoothEnergy_nonneg 1 μ).trans (hC 1 one_pos)
  set q := varDensity μ with hq
  have hqm : Measurable q := measurable_varDensity μ
  have hq0 : ∀ x, 0 ≤ q x := varDensity_nonneg μ
  -- truncation
  set h : ℕ → E → ℝ := fun n ↦ (Metric.closedBall 0 n).indicator fun x ↦ min (q x) n with hh
  have hhm (n : ℕ) : Measurable (h n) :=
    (hqm.min measurable_const).indicator measurableSet_closedBall
  have hh0 (n : ℕ) (x : E) : 0 ≤ h n x :=
    indicator_nonneg (fun x _ ↦ le_min (hq0 x) n.cast_nonneg) x
  have hhn (n : ℕ) (x : E) : h n x ≤ n := by
    by_cases hx : x ∈ Metric.closedBall (0 : E) n
    · simp only [hh, indicator_of_mem hx]; exact min_le_right _ _
    · simp only [hh, indicator_of_notMem hx]; exact n.cast_nonneg
  have hhq (n : ℕ) (x : E) : h n x ≤ q x := by
    by_cases hx : x ∈ Metric.closedBall (0 : E) n
    · simp only [hh, indicator_of_mem hx]; exact min_le_left _ _
    · simp only [hh, indicator_of_notMem hx]; exact hq0 x
  have hh2 (n : ℕ) : MemLp (h n) 2 := by
    have hc : MemLp ((Metric.closedBall (0 : E) n).indicator fun _ ↦ (n : ℝ)) 2 volume :=
      memLp_indicator_const 2 (measurableSet_closedBall (x := (0 : E))).nullMeasurableSet (n : ℝ)
        (Or.inr measure_closedBall_lt_top.ne)
    refine hc.of_le (hhm n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_of_nonneg (hh0 n x)]
    by_cases hx : x ∈ Metric.closedBall (0 : E) n
    · rw [indicator_of_mem hx, Real.norm_natCast]; exact hhn n x
    · simp [hh, hx]
  have hbound (n : ℕ) : ∫ x, h n x ^ 2 ≤ C := by
    refine le_of_le_sqrt_mul_sqrt hC0 ?_
    have h1 := integral_totalVariation_le hC (hhm n) (D := n)
      (fun x ↦ by rw [abs_of_nonneg (hh0 n x)]; exact hhn n x) (hh2 n)
    refine le_trans ?_ ((le_abs_self _).trans h1)
    have hi : Integrable (h n) μ.totalVariation :=
      .of_bound (hhm n).aestronglyMeasurable n (ae_of_all _ fun x ↦ by
        rw [norm_of_nonneg (hh0 n x)]; exact hhn n x)
    rw [integral_totalVariation_eq hC]
    refine integral_mono (hh2 n).integrable_sq ?_ fun x ↦ ?_
    · rw [← withDensity_varDensity hC, integrable_withDensity_iff_integrable_smul'
        hqm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
      exact hi.congr (ae_of_all _ fun x ↦ by
        simp only [ENNReal.toReal_ofReal (varDensity_nonneg μ x), smul_eq_mul, hq])
    · simp only [sq]
      exact mul_le_mul_of_nonneg_right (hhq n x) (hh0 n x)
  -- Fatou
  have hlim (x : E) : Tendsto (fun n ↦ ENNReal.ofReal (h n x ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (q x ^ 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈max ‖x‖ (q x)⌉₊] with n hn
    have hn' : max ‖x‖ (q x) ≤ n := Nat.ceil_le.1 hn
    have hx : x ∈ Metric.closedBall (0 : E) n :=
      mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hn')
    simp only [hh, indicator_of_mem hx, min_eq_left ((le_max_right _ _).trans hn')]
  have hfatou : ∫⁻ x, ENNReal.ofReal (q x ^ 2) ≤ ENNReal.ofReal C := by
    calc _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (h n x ^ 2)) atTop :=
          lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (h n x ^ 2)) atTop :=
          lintegral_liminf_le fun n ↦ ((hhm n).pow_const 2).ennreal_ofReal
      _ ≤ _ := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hh2 n).integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hbound n)
  have hint : Integrable fun x ↦ q x ^ 2 :=
    ⟨(hqm.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact hfatou.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(memLp_two_iff_integrable_sq hqm.aestronglyMeasurable).2 hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hC0).1 hfatou

/-- An integral against the signed measure is an integral against its density. -/
private lemma integral_eq_integral_density (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) (f : E → ℝ) :
    ∫ᵛ x, f x ∂<•μ = ∫ x, f x * (jordanSign μ x * varDensity μ x) := by
  rw [integral_eq_jordanSign_smul, integral_totalVariation_eq hC]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)

/-- The squared norm of the density is the least upper bound of the energies. -/
private lemma isLUB_smoothEnergy (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) :
    IsLUB ((fun ε ↦ smoothEnergy ε μ) '' Ioi 0) (∫ x, varDensity μ x ^ 2) := by
  have hsm := measurable_jordanSign μ
  have hqm := measurable_varDensity μ
  have hp2 : MemLp (fun x ↦ jordanSign μ x * varDensity μ x) 2 :=
    (memLp_varDensity hC).1.of_le (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [norm_mul, norm_eq_abs, abs_jordanSign, one_mul])
  refine ⟨?_, fun C' hC' ↦ (memLp_varDensity fun ε hε ↦ hC' ⟨ε, hε, rfl⟩).2⟩
  rintro _ ⟨ε, hε, rfl⟩
  have h2ε : (0 : ℝ) < 2 * ε := mul_pos two_pos hε
  refine le_of_le_sqrt_mul_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  have h1 := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (memLp_gaussSmooth μ h2ε) hp2)
  simp_rw [mul_pow, sq (jordanSign μ _), jordanSign_mul_self, one_mul] at h1
  rw [← integral_eq_integral_density hC, ← smoothEnergy_eq_integral μ hε, mul_comm (√_)] at h1
  refine h1.trans ?_
  gcongr
  exact smoothEnergy_anti μ hε (by linarith [mem_Ioi.1 hε])

/-! ### Main results -/

/-- **Density of a signed measure with bounded energies.** If `‖T_ε μ‖² ≤ C` for all `ε > 0`, then
`μ` has a density `p` in `L²`, and `‖p‖²` is the least upper bound of the energies. -/
theorem exists_density_of_smoothEnergy_le (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) :
    ∃ p : E → ℝ, Measurable p ∧ Integrable p ∧ MemLp p 2 ∧ μ = volume.withDensityᵥ p ∧
      IsLUB ((fun ε ↦ smoothEnergy ε μ) '' Ioi 0) (∫ x, p x ^ 2) := by
  have hsm := measurable_jordanSign μ
  have hqm := measurable_varDensity μ
  have hpi : Integrable fun x ↦ jordanSign μ x * varDensity μ x :=
    (Measure.integrable_toReal_rnDeriv).bdd_mul (c := 1) hsm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (abs_jordanSign μ x).le)
  refine ⟨fun x ↦ jordanSign μ x * varDensity μ x, hsm.mul hqm, hpi,
    (memLp_varDensity hC).1.of_le (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [norm_mul, norm_eq_abs, abs_jordanSign, one_mul]), ?_, ?_⟩
  · ext B hB
    rw [withDensityᵥ_apply hpi hB]
    have h1 := integral_eq_integral_density hC (B.indicator fun _ ↦ 1)
    have hfin : IsFiniteMeasure μ.variation := by
      rw [← μ.totalVariation_eq_variation]; infer_instance
    rw [VectorMeasure.integral_indicator_const _ hB] at h1
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      mul_one] at h1
    rw [h1, ← integral_indicator hB]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ B <;> simp [hx])
  · simp_rw [mul_pow, sq (jordanSign μ _), jordanSign_mul_self, one_mul]
    exact isLUB_smoothEnergy hC

/-- **Density of a finite measure with bounded energies.** If `‖T_ε ζ‖² ≤ C` for all `ε > 0`, then
`ζ` has a nonnegative density `p` in `L²`, and `‖p‖²` is the least upper bound of the energies. -/
theorem exists_nonneg_density_of_smoothEnergy_le (ζ : Measure E) [IsFiniteMeasure ζ]
    (hC : ∀ ε > 0, smoothEnergy ε ζ.toSignedMeasure ≤ C) :
    ∃ p : E → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧ MemLp p 2 ∧
      ζ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
      IsLUB ((fun ε ↦ smoothEnergy ε ζ.toSignedMeasure) '' Ioi 0) (∫ x, p x ^ 2) := by
  refine ⟨varDensity ζ.toSignedMeasure, measurable_varDensity _, varDensity_nonneg _,
    (memLp_varDensity hC).1, ?_, isLUB_smoothEnergy hC⟩
  rw [withDensity_varDensity hC, totalVariation_toSignedMeasure]

/-- The converse: the energies of a finite measure with a square-integrable density are bounded by
the squared norm of the density. -/
theorem smoothEnergy_withDensity_le {p : E → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hp2 : MemLp p 2) [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))]
    {ε : ℝ} (hε : 0 < ε) :
    smoothEnergy ε (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).toSignedMeasure
      ≤ ∫ x, p x ^ 2 := by
  set ζ := volume.withDensity fun x ↦ ENNReal.ofReal (p x) with hζ
  have h2ε : (0 : ℝ) < 2 * ε := mul_pos two_pos hε
  have hint (f : E → ℝ) : ∫ x, f x ∂ζ = ∫ x, f x * p x := by
    rw [hζ, integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [ENNReal.toReal_ofReal (hp0 x), smul_eq_mul]; ring)
  refine le_of_le_sqrt_mul_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  have h1 := (le_abs_self _).trans
    (abs_integral_mul_le_sqrt_mul_sqrt (memLp_gaussSmooth ζ.toSignedMeasure h2ε) hp2)
  rw [← hint, ← VectorMeasure.integral_toSignedMeasure, ← smoothEnergy_eq_integral _ hε,
    mul_comm (√_)] at h1
  refine h1.trans ?_
  gcongr
  exact smoothEnergy_anti _ hε (by linarith)

end density

/-! ## Families of measures and the supremum -/

section measurability
variable {X : Type*} [MeasurableSpace X]

/-- The smoothed values of a measurable family of finite measures are jointly measurable. -/
private lemma stronglyMeasurable_gaussSmooth {ζ : X → Measure E} (hζ : Measurable ζ)
    [∀ x, IsFiniteMeasure (ζ x)] (ε : ℝ) :
    StronglyMeasurable fun p : X × E ↦ gaussSmooth ε (ζ p.1).toSignedMeasure p.2 := by
  simp_rw [gaussSmooth, VectorMeasure.integral_toSignedMeasure]
  exact stronglyMeasurable_integral_measure (κ := fun p : X × E ↦ ζ p.1) (hζ.comp measurable_fst)
    (f := fun (p : X × E) z ↦ gaussKernel ε (p.2 - z))
    (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))

/-- The energy is measurable along a measurable family of finite measures. -/
lemma measurable_smoothEnergy {ζ : X → Measure E} (hζ : Measurable ζ)
    [∀ x, IsFiniteMeasure (ζ x)] (ε : ℝ) :
    Measurable fun x ↦ smoothEnergy ε (ζ x).toSignedMeasure :=
  (((stronglyMeasurable_gaussSmooth hζ ε).pow 2).integral_prod_right').measurable

end measurability

section difference
variable (ζ η : Measure E) [IsFiniteMeasure ζ] [IsFiniteMeasure η] {ε : ℝ}

omit [FiniteDimensional ℝ E] in
private lemma gaussSmooth_sub (hε : 0 < ε) (x : E) :
    gaussSmooth ε (ζ.toSignedMeasure - η.toSignedMeasure) x
      = gaussSmooth ε ζ.toSignedMeasure x - gaussSmooth ε η.toSignedMeasure x := by
  simp only [gaussSmooth, VectorMeasure.integral_toSignedMeasure]
  exact integral_sub_toSignedMeasure ζ η (Measurable.stronglyMeasurable (by fun_prop)) fun y ↦ by
    rw [norm_of_nonneg (gaussKernel_nonneg hε _)]; exact gaussKernel_le hε _

/-- The energy of a difference of finite measures. -/
private lemma smoothEnergy_sub_le (hε : 0 < ε) :
    smoothEnergy ε (ζ.toSignedMeasure - η.toSignedMeasure)
      ≤ 2 * smoothEnergy ε ζ.toSignedMeasure + 2 * smoothEnergy ε η.toSignedMeasure := by
  have h1 := (memLp_gaussSmooth ζ.toSignedMeasure hε).integrable_sq
  have h2 := (memLp_gaussSmooth η.toSignedMeasure hε).integrable_sq
  rw [smoothEnergy, smoothEnergy, smoothEnergy, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
    ((h1.const_mul 2).add (h2.const_mul 2)) (ae_of_all _ fun x ↦ ?_)
  simp only [gaussSmooth_sub ζ η hε]
  nlinarith [sq_nonneg (gaussSmooth ε ζ.toSignedMeasure x + gaussSmooth ε η.toSignedMeasure x)]

/-- The energy is at most a constant times the squared mass. -/
lemma smoothEnergy_le_mass (hε : 0 < ε) : smoothEnergy ε ζ.toSignedMeasure
    ≤ (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ζ.real univ ^ 2 := by
  rw [smoothEnergy_toSignedMeasure ζ hε]
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (μ := ζ.prod ζ)
    (f := fun p : E × E ↦ gaussKernel (2 * ε) (p.1 - p.2))
    (C := (2 * π * (2 * ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    (ae_of_all _ fun p ↦ ?_)).trans_eq ?_)
  · rw [norm_of_nonneg (gaussKernel_nonneg (by positivity) _)]
    exact gaussKernel_le (by positivity) _
  · rw [← univ_prod_univ, measureReal_prod_prod, sq]

/-- The energy of a difference is measurable along two measurable families. -/
lemma measurable_smoothEnergy_sub {X : Type*} [MeasurableSpace X] {ζ η : X → Measure E}
    (hζ : Measurable ζ) (hη : Measurable η) [∀ x, IsFiniteMeasure (ζ x)]
    [∀ x, IsFiniteMeasure (η x)] {ε : ℝ} (hε : 0 < ε) :
    Measurable fun x ↦ smoothEnergy ε ((ζ x).toSignedMeasure - (η x).toSignedMeasure) := by
  simp_rw [smoothEnergy, gaussSmooth_sub _ _ hε]
  exact ((((stronglyMeasurable_gaussSmooth hζ ε).sub
    (stronglyMeasurable_gaussSmooth hη ε)).pow 2).integral_prod_right').measurable

end difference

/-! ### The supremum -/

/-- The supremum of the energies. It is the squared `L²` norm of the density when it is finite. -/
noncomputable def energySup (μ : SignedMeasure E) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (smoothEnergy (1 / (n + 1)) μ)

/-- Every energy is at most the supremum. -/
lemma ofReal_smoothEnergy_le_energySup (μ : SignedMeasure E) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (smoothEnergy ε μ) ≤ energySup μ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (ENNReal.ofReal_le_ofReal (smoothEnergy_anti μ (by positivity) hn.le)).trans
    (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (smoothEnergy (1 / (n + 1)) μ)) n)

/-- Every energy is at most the supremum, for real numbers. -/
lemma smoothEnergy_le_energySup {μ : SignedMeasure E} (h : energySup μ ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    smoothEnergy ε μ ≤ (energySup μ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_smoothEnergy_le_energySup μ hε)

/-- The energies along `ε = 1 / (n + 1)` increase. -/
lemma monotone_smoothEnergy_nat (μ : SignedMeasure E) :
    Monotone fun n : ℕ ↦ ENNReal.ofReal (smoothEnergy (1 / (n + 1)) μ) := fun n k h ↦ by
  refine ENNReal.ofReal_le_ofReal (smoothEnergy_anti μ (by positivity) ?_)
  gcongr

/-- A common bound of the energies bounds the supremum. -/
lemma energySup_le {μ : SignedMeasure E} {C : ℝ} (hC : ∀ ε > 0, smoothEnergy ε μ ≤ C) :
    energySup μ ≤ ENNReal.ofReal C :=
  iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hC _ (by positivity))

/-- A signed measure whose energies all vanish is zero. -/
lemma eq_zero_of_energySup_eq_zero {μ : SignedMeasure E} (h : energySup μ = 0) : μ = 0 := by
  have hC (ε : ℝ) (hε : ε > 0) : smoothEnergy ε μ ≤ 0 := by
    simpa [h] using smoothEnergy_le_energySup (h.trans_ne ENNReal.zero_ne_top) hε
  obtain ⟨p, -, -, hp2, hμ, hlub⟩ := exists_density_of_smoothEnergy_le hC
  have h1 : ∫ x, p x ^ 2 = 0 := le_antisymm
    (hlub.2 (by rintro _ ⟨ε, hε, rfl⟩; exact hC ε hε)) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hp2.integrable_sq] at h1
  have h2 : p =ᵐ[volume] 0 := h1.mono fun x hx ↦ by simpa using hx
  rw [hμ, WithDensityᵥEq.congr_ae h2, withDensityᵥ_zero]

/-- For a finite positive measure with finite energies, the supremum of the energies is the
squared `L²` norm of the Radon-Nikodym density. -/
lemma absolutelyContinuous_of_energySup {ζ : Measure E} [IsFiniteMeasure ζ]
    (h : energySup ζ.toSignedMeasure ≠ ∞) :
    ζ ≪ volume ∧ ∫⁻ x, ζ.rnDeriv volume x ^ 2 = energySup ζ.toSignedMeasure := by
  obtain ⟨p, hp, hp0, hp2, hζ, hlub⟩ := exists_nonneg_density_of_smoothEnergy_le ζ
    fun ε hε ↦ smoothEnergy_le_energySup h hε
  have h1 : ζ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (p x) := by
    have h := Measure.rnDeriv_withDensity (volume : Measure E) hp.ennreal_ofReal
    rwa [← hζ] at h
  have h2 : ∫⁻ x, ζ.rnDeriv volume x ^ 2 = ENNReal.ofReal (∫ x, p x ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hp2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (h1.mono fun x hx ↦ by simp only [hx, ENNReal.ofReal_pow (hp0 x)])
  refine ⟨hζ ▸ withDensity_absolutelyContinuous _ _, h2.trans (le_antisymm ?_ ?_)⟩
  · refine (ENNReal.ofReal_le_iff_le_toReal h).2 (hlub.2 ?_)
    rintro _ ⟨ε, hε, rfl⟩
    exact smoothEnergy_le_energySup h hε
  · exact energySup_le fun ε hε ↦ hlub.1 ⟨ε, hε, rfl⟩

/-- The energy of a difference. -/
lemma energySup_sub_le (ζ η : Measure E) [IsFiniteMeasure ζ] [IsFiniteMeasure η] :
    energySup (ζ.toSignedMeasure - η.toSignedMeasure)
      ≤ 2 * energySup ζ.toSignedMeasure + 2 * energySup η.toSignedMeasure := by
  refine iSup_le fun n ↦ ?_
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine (ENNReal.ofReal_le_ofReal (smoothEnergy_sub_le ζ η hn)).trans ?_
  rw [ENNReal.ofReal_add (by have := smoothEnergy_nonneg (1 / ((n : ℝ) + 1)) ζ.toSignedMeasure
                             positivity)
    (by have := smoothEnergy_nonneg (1 / ((n : ℝ) + 1)) η.toSignedMeasure; positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  gcongr <;> exact ofReal_smoothEnergy_le_energySup _ hn

end MathFinLib
