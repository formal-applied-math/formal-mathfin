/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.BoundedVariationPath
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableModification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Order.Cadlag

/-!
# Families and paths of finite measures

The file collects what an energy argument for a random path of finite measures needs.

* Integrals against a signed measure `μ`. They are integrals against the total variation of `μ` with
  the weight `jordanSign μ`, so statements about `μ` can be proved with Bochner integrals against a
  finite positive measure. The double integrals `∫∫ s(y) s(z) K(y, z) κ(dy) κ(dz)` with a weight
  `|s| ≤ 1` are then the quadratic forms of a signed measure.
* Measurable families `κ x` of finite measures. Such a family is an s-finite kernel, without a bound
  on the masses. It is measurable as soon as its integrals against bounded continuous functions are.
  This gives measurability of a limit, and joint measurability of a random path of measures that is
  right-continuous against bounded continuous functions.
* Left limits. A real path on `ℝ≥0` with left limits differs from them at countably many times at
  most. The same holds for a path of finite measures, because countably many bounded continuous
  functions determine a finite measure.

## Main definitions

* `jordanSign`: a measurable function with values `±1`, the density of `μ` for its total variation.
* `cosInner`, `sinInner`: `cos ⟪l, ·⟫` and `sin ⟪l, ·⟫` as bounded continuous functions.

## Main results

* `integral_eq_jordanSign_smul`: the change from `μ` to its total variation.
* `integral_prod_cos`, `integral_prod_sin`: for the kernels `cos ⟪l, y - z⟫` and `sin ⟪l, y - z⟫`
  the double integral is a combination of products of single integrals.
* `stronglyMeasurable_integral_measure`: integrals against a measurable family are measurable.
* `measurable_measure_of_forall_integral`: measurability from bounded continuous functions.
* `measurable_uncurry_measure_of_rightContinuous`, `measurable_uncurry_measure_of_leftLimit`: joint
  measurability of a right-continuous path of measures and of its left limits.
* `ae_forall_measure_eq`: agreement at each time gives agreement at all times.
* `countable_setOf_leftLimit_ne`, `countable_setOf_leftLimit_measure_ne`: a path differs from its
  left limits at countably many times at most.

## Tags

signed measure, total variation, quadratic form, random measure, s-finite kernel, joint
measurability, left limits, càdlàg paths, MSC 28A25, MSC 28A33, MSC 28A35, MSC 60G57
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open MathFinLib.FilteredIto (gridPoint gridPoint_lt tendsto_gridPoint)
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace MathFinLib

/-! ## Integrals against a signed measure -/

section SignedMeasureIntegral

variable {X : Type*} [MeasurableSpace X]

section sign
variable (μ : SignedMeasure X)

open Classical in
/-- The density of a signed measure for its total variation: `-1` on a null set of the positive
part that carries the negative part, `1` elsewhere. -/
noncomputable def jordanSign : X → ℝ :=
  μ.toJordanDecomposition.mutuallySingular.nullSet.piecewise (fun _ ↦ -1) fun _ ↦ 1

lemma measurable_jordanSign : Measurable (jordanSign μ) :=
  measurable_const.piecewise μ.toJordanDecomposition.mutuallySingular.measurableSet_nullSet
    measurable_const

lemma abs_jordanSign (x : X) : |jordanSign μ x| = 1 := by
  unfold jordanSign
  by_cases hx : x ∈ μ.toJordanDecomposition.mutuallySingular.nullSet <;> simp [hx]

lemma jordanSign_mul_self (x : X) : jordanSign μ x * jordanSign μ x = 1 := by
  rw [← abs_mul_abs_self, abs_jordanSign, one_mul]

/-- An integral against a signed measure is an integral against its total variation. -/
lemma integral_eq_jordanSign_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X → F) :
    ∫ᵛ x, f x ∂<•μ = ∫ x, jordanSign μ x • f x ∂μ.totalVariation := by
  have hsm := (measurable_jordanSign μ).aestronglyMeasurable (μ := μ.totalVariation)
  have hmul {f : X → F} (hf : Integrable f μ.totalVariation) :
      Integrable (fun x ↦ jordanSign μ x • f x) μ.totalVariation :=
    hf.bdd_smul 1 hsm (ae_of_all _ fun x ↦ (abs_jordanSign μ x).le)
  by_cases hf : Integrable f μ.totalVariation
  · have hsf := hmul hf
    rw [SignedMeasure.totalVariation, integrable_add_measure] at hsf
    rw [integral_signedMeasure_eq_sub μ hf, SignedMeasure.totalVariation,
      integral_add_measure hsf.1 hsf.2, sub_eq_add_neg, ← integral_neg]
    congr 1 <;> refine integral_congr_ae ?_
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        μ.toJordanDecomposition.mutuallySingular.measure_nullSet] with x hx
      simp [jordanSign, hx]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        μ.toJordanDecomposition.mutuallySingular.measure_compl_nullSet] with x hx
      simp [jordanSign, notMem_compl_iff.1 hx]
  · rw [VectorMeasure.integral_undef, integral_undef]
    · refine fun h ↦ hf ((hmul h).congr (ae_of_all _ fun x ↦ ?_))
      simp only [smul_smul, jordanSign_mul_self, one_smul]
    · rwa [VectorMeasure.Integrable, ← μ.totalVariation_eq_variation]

end sign

/-- The total variation of a finite positive measure is the measure. -/
lemma totalVariation_toSignedMeasure (ζ : Measure X) [IsFiniteMeasure ζ] :
    ζ.toSignedMeasure.totalVariation = ζ := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]

section difference
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ζ η : Measure X) [IsFiniteMeasure ζ]
  [IsFiniteMeasure η] {f : X → F} {C : ℝ}

/-- The integral of a bounded function against a difference of finite measures. -/
lemma integral_sub_toSignedMeasure (hf : StronglyMeasurable f) (hC : ∀ y, ‖f y‖ ≤ C) :
    ∫ᵛ y, f y ∂<•(ζ.toSignedMeasure - η.toSignedMeasure) = ∫ y, f y ∂ζ - ∫ y, f y ∂η := by
  have h (κ : Measure X) [IsFiniteMeasure κ] : Integrable f κ :=
    .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  rw [VectorMeasure.integral_sub_vectorMeasure]
  · simp
  · simpa [VectorMeasure.Integrable] using h ζ
  · simpa [VectorMeasure.Integrable] using h η

/-- The norm of an integral against a difference of finite measures is at most the bound of the
integrand times the sum of the masses. -/
lemma norm_integral_sub_toSignedMeasure_le (hf : StronglyMeasurable f) (hC : ∀ y, ‖f y‖ ≤ C) :
    ‖∫ᵛ y, f y ∂<•(ζ.toSignedMeasure - η.toSignedMeasure)‖
      ≤ C * (ζ.real univ + η.real univ) := by
  rw [integral_sub_toSignedMeasure ζ η hf hC, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_integral_le_of_norm_le_const (ae_of_all _ hC))
    (norm_integral_le_of_norm_le_const (ae_of_all _ hC)))

end difference

end SignedMeasureIntegral

/-! ## Double integrals with a bounded weight -/

section WeightedDoubleIntegral

section General
variable {X : Type*} [MeasurableSpace X] {κ : Measure X} [IsFiniteMeasure κ] {s : X → ℝ}

/-- Fubini for a weighted double integral of a kernel given by an integral over a parameter. -/
lemma integral_form_swap {Y : Type*} [MeasurableSpace Y] {m : Measure Y} [SFinite m] {B : Y → ℝ}
    {H : Y → X × X → ℝ} (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1)
    (hH : Measurable (Function.uncurry H)) (hB : Integrable B m) (h : ∀ l p, |H l p| ≤ B l) :
    ∫ p, s p.1 * s p.2 * (∫ l, H l p ∂m) ∂(κ.prod κ)
      = ∫ l, ∫ p, s p.1 * s p.2 * H l p ∂(κ.prod κ) ∂m := by
  simp_rw [← integral_const_mul]
  refine integral_integral_swap ((hB.comp_snd (κ.prod κ)).mono' ?_ (ae_of_all _ fun q ↦ ?_))
  · have h1 : Measurable fun q : (X × X) × Y ↦ H q.2 q.1 := hH.comp measurable_swap
    refine Measurable.aestronglyMeasurable ?_
    unfold Function.uncurry
    fun_prop
  · simp only [Function.uncurry, norm_mul, norm_eq_abs]
    have h1 : |s q.1.1| * |s q.1.2| ≤ 1 :=
      (mul_le_mul (hs1 _) (hs1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc _ ≤ 1 * |H q.2 q.1| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h _ _

/-- Bounded functions are integrable against the weight. -/
lemma integrable_weight_mul {f : X → ℝ} (hs : Measurable s)
    (hs1 : ∀ x, |s x| ≤ 1) (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x ↦ s x * f x) κ :=
  (Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)).bdd_mul (c := 1)
    hs.aestronglyMeasurable (ae_of_all _ hs1)

/-- A quadratic form sees only the symmetric part of its kernel. -/
lemma integral_symm_kernel {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X ↦ s p.1 * s p.2 * K p.1 p.2) (κ.prod κ)) :
    Integrable (fun p : X × X ↦ s p.1 * s p.2 * ((K p.1 p.2 + K p.2 p.1) / 2)) (κ.prod κ) ∧
      ∫ p, s p.1 * s p.2 * K p.1 p.2 ∂(κ.prod κ)
        = ∫ p, s p.1 * s p.2 * ((K p.1 p.2 + K p.2 p.1) / 2) ∂(κ.prod κ) := by
  have hK' : Integrable (fun p : X × X ↦ s p.1 * s p.2 * K p.2 p.1) (κ.prod κ) := by
    refine hK.swap.congr (ae_of_all _ fun p ↦ ?_)
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]; ring
  have h1 : ∫ p, s p.1 * s p.2 * K p.2 p.1 ∂(κ.prod κ)
      = ∫ p, s p.1 * s p.2 * K p.1 p.2 ∂(κ.prod κ) := by
    rw [← integral_prod_swap]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      simp only [Prod.fst_swap, Prod.snd_swap]; ring)
  have h2 (p : X × X) : s p.1 * s p.2 * ((K p.1 p.2 + K p.2 p.1) / 2)
      = (s p.1 * s p.2 * K p.1 p.2 + s p.1 * s p.2 * K p.2 p.1) / 2 := by ring
  simp_rw [h2]
  refine ⟨(hK.add hK').div_const 2, ?_⟩
  rw [integral_div, integral_add hK hK', h1]; ring

end General

section Trigonometric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A double integral of `cos ⟪l, y - z⟫` splits into products of single integrals. -/
lemma integral_prod_cos {κ : Measure E} [IsFiniteMeasure κ] {s f h : E → ℝ}
    (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) (hf : Measurable f) (hh : Measurable h) {C D : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |h x| ≤ D) (l : E) :
    ∫ p, s p.1 * s p.2 * (f p.1 * h p.2 * cos ⟪l, p.1 - p.2⟫) ∂(κ.prod κ)
      = (∫ y, s y * (f y * cos ⟪l, y⟫) ∂κ) * (∫ y, s y * (h y * cos ⟪l, y⟫) ∂κ)
        + (∫ y, s y * (f y * sin ⟪l, y⟫) ∂κ) * (∫ y, s y * (h y * sin ⟪l, y⟫) ∂κ) := by
  have hc {f : E → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
      Integrable (fun y ↦ s y * (f y * cos ⟪l, y⟫)) κ :=
    integrable_weight_mul hs hs1 (by fun_prop) (C := C) fun y ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hC y)
  have hn {f : E → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
      Integrable (fun y ↦ s y * (f y * sin ⟪l, y⟫)) κ :=
    integrable_weight_mul hs hs1 (by fun_prop) (C := C) fun y ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hC y)
  rw [← integral_prod_mul, ← integral_prod_mul, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [inner_sub_right, cos_sub]; ring
  · exact (hc hf hC).mul_prod (hc hh hD)
  · exact (hn hf hC).mul_prod (hn hh hD)

/-- A double integral of `sin ⟪l, y - z⟫` splits into products of single integrals. -/
lemma integral_prod_sin {κ : Measure E} [IsFiniteMeasure κ] {s f h : E → ℝ}
    (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) (hf : Measurable f) (hh : Measurable h) {C D : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |h x| ≤ D) (l : E) :
    ∫ p, s p.1 * s p.2 * (f p.1 * h p.2 * sin ⟪l, p.1 - p.2⟫) ∂(κ.prod κ)
      = (∫ y, s y * (f y * sin ⟪l, y⟫) ∂κ) * (∫ y, s y * (h y * cos ⟪l, y⟫) ∂κ)
        - (∫ y, s y * (f y * cos ⟪l, y⟫) ∂κ) * (∫ y, s y * (h y * sin ⟪l, y⟫) ∂κ) := by
  have hc {f : E → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
      Integrable (fun y ↦ s y * (f y * cos ⟪l, y⟫)) κ :=
    integrable_weight_mul hs hs1 (by fun_prop) (C := C) fun y ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hC y)
  have hn {f : E → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
      Integrable (fun y ↦ s y * (f y * sin ⟪l, y⟫)) κ :=
    integrable_weight_mul hs hs1 (by fun_prop) (C := C) fun y ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hC y)
  rw [← integral_prod_mul, ← integral_prod_mul, ← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [inner_sub_right, sin_sub]; ring
  · exact (hn hf hC).mul_prod (hc hh hD)
  · exact (hc hf hC).mul_prod (hn hh hD)

end Trigonometric

end WeightedDoubleIntegral

/-! ## Measurable families of finite measures -/

section Families

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]

/-- A measurable family of finite measures is an s-finite kernel. -/
lemma isSFiniteKernel_of_isFiniteMeasure (κ : Kernel X E) [∀ x, IsFiniteMeasure (κ x)] :
    IsSFiniteKernel κ := by
  classical
  have hm : Measurable fun x ↦ κ x univ := κ.measurable_coe MeasurableSet.univ
  set A : ℕ → Set X := fun n ↦ {x | ⌊(κ x univ).toNNReal⌋₊ = n} with hA
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (Nat.measurable_floor.comp hm.ennreal_toNNReal) (measurableSet_singleton n)
  have hfin (n : ℕ) : IsFiniteKernel (Kernel.piecewise (hAm n) κ 0) := by
    refine ⟨n + 1, by finiteness, fun x ↦ ?_⟩
    rw [Kernel.piecewise_apply]
    split_ifs with hx
    · rw [← ENNReal.coe_toNNReal (measure_ne_top (κ x) univ)]
      have h1 : (κ x univ).toNNReal ≤ n + 1 := by
        have := Nat.lt_floor_add_one (κ x univ).toNNReal
        rw [show ⌊(κ x univ).toNNReal⌋₊ = n from hx] at this
        exact this.le
      exact_mod_cast h1
    · simp
  have hsum : κ = Kernel.sum fun n ↦ Kernel.piecewise (hAm n) κ 0 := by
    ext x s hs
    rw [Kernel.sum_apply' _ _ hs, tsum_eq_single ⌊(κ x univ).toNNReal⌋₊]
    · rw [Kernel.piecewise_apply, ite_eq_left (show x ∈ A _ from rfl)]
    · intro n hn
      rw [Kernel.piecewise_apply, ite_eq_right (fun h : x ∈ A n ↦ hn h.symm)]
      simp
  rw [hsum]
  infer_instance

/-- The integral of a jointly measurable function against a measurable family of finite measures is
measurable. The `σ`-algebra on the parameters is arbitrary, so the lemma also gives adaptedness. -/
lemma stronglyMeasurable_integral_measure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : X → Measure E} (hκ : Measurable κ) [∀ x, IsFiniteMeasure (κ x)] {f : X → E → F}
    (hf : StronglyMeasurable (Function.uncurry f)) :
    StronglyMeasurable fun x ↦ ∫ z, f x z ∂κ x := by
  let k : Kernel X E := ⟨κ, hκ⟩
  have h (x : X) : IsFiniteMeasure (k x) := inferInstanceAs (IsFiniteMeasure (κ x))
  have := isSFiniteKernel_of_isFiniteMeasure k
  exact hf.integral_kernel_prod_right (κ := k)

/-- The integral of a jointly measurable function against the difference of two measurable families
of finite measures is measurable. -/
lemma stronglyMeasurable_integral_sub_toSignedMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ζ η : X → Measure E} (hζ : Measurable ζ) (hη : Measurable η)
    [∀ x, IsFiniteMeasure (ζ x)] [∀ x, IsFiniteMeasure (η x)] {f : X → E → F}
    (hf : StronglyMeasurable (Function.uncurry f)) {C : X → ℝ} (hC : ∀ x z, ‖f x z‖ ≤ C x) :
    StronglyMeasurable fun x ↦
      ∫ᵛ z, f x z ∂<•((ζ x).toSignedMeasure - (η x).toSignedMeasure) := by
  have h (x : X) := integral_sub_toSignedMeasure (ζ x) (η x)
    (hf.comp_measurable measurable_prodMk_left) (hC x)
  simp only [Function.comp_def, Function.uncurry] at h
  simp_rw [h]
  exact (stronglyMeasurable_integral_measure hζ hf).sub (stronglyMeasurable_integral_measure hη hf)

section Topology
variable [NormedAddCommGroup E] [BorelSpace E]

/-- The integrals of a bounded continuous function against a measurable family of finite measures
are measurable. -/
lemma measurable_integral_boundedContinuous {κ : X → Measure E} [∀ x, IsFiniteMeasure (κ x)]
    (hκ : Measurable κ) (f : E →ᵇ ℝ) : Measurable fun x ↦ ∫ y, f y ∂κ x :=
  (stronglyMeasurable_integral_measure hκ (f := fun _ y ↦ f y)
    (f.continuous.stronglyMeasurable.comp_measurable measurable_snd)).measurable

/-- A family of finite measures is measurable when its integrals against bounded continuous
functions are measurable. -/
lemma measurable_measure_of_forall_integral {κ : X → Measure E} [∀ x, IsFiniteMeasure (κ x)]
    (h : ∀ f : E →ᵇ ℝ, Measurable fun x ↦ ∫ y, f y ∂κ x) : Measurable κ := by
  have h2 {F : Set E} (hF : IsClosed F) : Measurable fun x ↦ κ x F := by
    have hb (n : ℕ) (y : E) : ‖((hF.apprSeq n y : ℝ≥0) : ℝ)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n y
    have h3 (n : ℕ) : Measurable fun x ↦ ∫⁻ y, hF.apprSeq n y ∂κ x := by
      have h4 (x : X) : ∫⁻ y, hF.apprSeq n y ∂κ x
          = ENNReal.ofReal (∫ y, ((hF.apprSeq n y : ℝ≥0) : ℝ) ∂κ x) := by
        rw [ofReal_integral_eq_lintegral_ofReal (.of_bound (by fun_prop) 1 (ae_of_all _ (hb n)))
          (ae_of_all _ fun y ↦ NNReal.coe_nonneg _)]
        simp
      simp_rw [h4]
      exact (h (.ofNormedAddCommGroup (fun y ↦ ((hF.apprSeq n y : ℝ≥0) : ℝ)) (by fun_prop) 1
        (hb n))).ennreal_ofReal
    exact measurable_of_tendsto_metrizable h3 (tendsto_pi_nhds.2 fun x ↦
      HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (κ x))
  exact Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (fun F hF ↦ h2 hF) (h2 isClosed_univ)

/-- A limit of measurable families of finite measures, against bounded continuous functions, is
measurable. -/
lemma measurable_measure_of_tendsto {κn : ℕ → X → Measure E} {κ : X → Measure E}
    [∀ n x, IsFiniteMeasure (κn n x)] [∀ x, IsFiniteMeasure (κ x)] (hκ : ∀ n, Measurable (κn n))
    (h : ∀ (f : E →ᵇ ℝ) x, Tendsto (fun n ↦ ∫ y, f y ∂κn n x) atTop (𝓝 (∫ y, f y ∂κ x))) :
    Measurable κ :=
  measurable_measure_of_forall_integral fun f ↦ measurable_of_tendsto_metrizable
    (fun n ↦ measurable_integral_boundedContinuous (hκ n) f) (tendsto_pi_nhds.2 (h f))

end Topology

/-! ### Right-continuous paths -/

/-- A family of finite measures that is right-continuous against bounded continuous functions and
measurable at each time is jointly measurable. -/
lemma measurable_uncurry_measure_of_rightContinuous [NormedAddCommGroup E] [BorelSpace E]
    {ζ : ℝ≥0 → X → Measure E} [∀ t x, IsFiniteMeasure (ζ t x)] (hζ : ∀ t, Measurable (ζ t))
    (hc : ∀ x, ∀ f : E →ᵇ ℝ, ∀ t, ContinuousWithinAt (fun s ↦ ∫ y, f y ∂ζ s x) (Ici t) t) :
    Measurable fun p : ℝ≥0 × X ↦ ζ p.1 p.2 :=
  measurable_measure_of_forall_integral fun f ↦ measurable_uncurry_of_rightContinuous
    (Y := fun t x ↦ ∫ y, f y ∂ζ t x) (fun t ↦ measurable_integral_boundedContinuous (hζ t) f)
    fun x t ↦ hc x f t

/-- **From each time to all times.** Two families of finite measures that are right-continuous
against bounded continuous functions and agree almost surely at each time of `[0, T]` agree almost
surely at all these times. -/
lemma ae_forall_measure_eq [NormedAddCommGroup E] [BorelSpace E] {μ : Measure X}
    {κ η : ℝ≥0 → X → Measure E} [∀ t x, IsFiniteMeasure (κ t x)] [∀ t x, IsFiniteMeasure (η t x)]
    (hκ : ∀ x, ∀ f : E →ᵇ ℝ, ∀ t, ContinuousWithinAt (fun s ↦ ∫ y, f y ∂κ s x) (Ici t) t)
    (hη : ∀ x, ∀ f : E →ᵇ ℝ, ∀ t, ContinuousWithinAt (fun s ↦ ∫ y, f y ∂η s x) (Ici t) t)
    {T : ℝ≥0} (h : ∀ t ≤ T, ∀ᵐ x ∂μ, κ t x = η t x) : ∀ᵐ x ∂μ, ∀ t ≤ T, κ t x = η t x := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hS : ∀ᵐ x ∂μ, ∀ s ∈ S, κ (min s T) x = η (min s T) x :=
    (ae_ball_iff hSc).2 fun s _ ↦ h _ (min_le_right _ _)
  filter_upwards [hS] with x hx t ht
  obtain ⟨u, -, hu, hlim⟩ := hSd.exists_seq_strictAnti_tendsto t
  have hu' : Tendsto (fun n ↦ min (u n) T) atTop (𝓝[≥] t) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [min_eq_left ht] using hlim.min (tendsto_const_nhds (x := T)),
      .of_forall fun n ↦ le_min (hu n).1.le ht⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ tendsto_nhds_unique
    ((hκ x f t).tendsto.comp hu') (((hη x f t).tendsto.comp hu').congr fun n ↦ ?_)
  simp only [Function.comp_apply, hx _ (hu n).2]

/-- If the second moment of the total mass of a random finite measure is finite, then the mass is in
`L²`. -/
lemma memLp_two_real_univ {μ : Measure X} {κ : X → Measure E} [∀ x, IsFiniteMeasure (κ x)]
    (hκ : Measurable κ) (h : ∫⁻ x, κ x univ ^ 2 ∂μ ≠ ∞) :
    MemLp (fun x ↦ (κ x).real univ) 2 μ := by
  have hm : Measurable fun x ↦ (κ x).real univ :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hκ).ennreal_toReal
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine (lintegral_congr fun x ↦ ?_).trans_lt h.lt_top
  rw [ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Families

/-! ## Left limits -/

section LeftLimits

/-! ### Left limits of real paths -/

/-- A point where the values stay on one side of a level and the left limit lies strictly on the
other side is isolated from the left among such points. -/
lemma countable_setOf_leftLimit_lt_lt {f fm : ℝ≥0 → ℝ}
    (h : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (fm t))) (q : ℝ) :
    {t | 0 < t ∧ fm t < q ∧ q < f t}.Countable := by
  set A := {t | 0 < t ∧ fm t < q ∧ q < f t} with hA
  refine (countable_setOfPred_isolated_left_within (s := A)).mono fun t ht ↦ ?_
  refine show t ∈ A ∧ 𝓝[A ∩ Iio t] t = ⊥ from ⟨ht, ?_⟩
  have h1 : ∀ᶠ r in 𝓝[A ∩ Iio t] t, f r < q :=
    ((h t ht.1).eventually (gt_mem_nhds ht.2.1)).filter_mono (nhdsWithin_mono t inter_subset_right)
  have h2 : ∀ᶠ r in 𝓝[A ∩ Iio t] t, r ∈ A ∩ Iio t := self_mem_nhdsWithin
  refine eventually_false_iff_eq_bot.1 ?_
  filter_upwards [h1, h2] with r h1 h2
  exact lt_asymm h1 h2.1.2.2

/-- A function with left limits differs from them at countably many points at most. -/
lemma countable_setOf_leftLimit_ne {f fm : ℝ≥0 → ℝ}
    (h : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (fm t))) : {t | 0 < t ∧ fm t ≠ f t}.Countable := by
  have h1 := countable_iUnion fun q : ℚ ↦ countable_setOf_leftLimit_lt_lt h (q : ℝ)
  have h2 := countable_iUnion fun q : ℚ ↦ countable_setOf_leftLimit_lt_lt (f := fun t ↦ -f t)
    (fm := fun t ↦ -fm t) (fun t ht ↦ (h t ht).neg) (q : ℝ)
  refine (h1.union h2).mono fun t ⟨ht, hne⟩ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hq⟩ := exists_rat_btwn hlt
    exact Or.inl (mem_iUnion.2 ⟨q, ht, hq⟩)
  · obtain ⟨q, hq⟩ := exists_rat_btwn (neg_lt_neg hlt)
    exact Or.inr (mem_iUnion.2 ⟨q, ht, hq⟩)

/-- The left limits of a right-continuous path agree on `(0, T]` with a bounded measurable
function. -/
lemma exists_bounded_leftLimit {G : Type*} [NormedAddCommGroup G] {u um : ℝ≥0 → G}
    (hur : ∀ t, ContinuousWithinAt u (Ici t) t)
    (hul : ∀ t, 0 < t → Tendsto u (𝓝[<] t) (𝓝 (um t))) (T : ℝ≥0) :
    ∃ (w : ℝ≥0 → G) (M : ℝ), StronglyMeasurable w ∧ (∀ s, ‖w s‖ ≤ M) ∧ (∀ s ≤ T, ‖u s‖ ≤ M) ∧
      EqOn um w (Ioc 0 T) := by
  have hcad : IsCadlag u := by
    refine ⟨fun s ↦ (hur s).mono Ioi_subset_Ici_self, fun s ↦ ?_⟩
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨0, by simp⟩
    · exact ⟨_, hul s (pos_iff_ne_zero.2 hs)⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ s ≤ T, ‖u s‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))).exists_norm_le
    exact ⟨M, fun s hs ↦ hM _ ⟨s, ⟨zero_le, hs⟩, rfl⟩⟩
  have hum : StronglyMeasurable u.leftLim := by
    refine IsLeftContinuous.stronglyMeasurable fun s ↦ ?_
    exact (continuousWithinAt_leftLim_Iic (hcad.tendsto_nhdsLT_leftLim s)).mono
      Iio_subset_Iic_self
  refine ⟨(Ioc 0 T).indicator u.leftLim, M, hum.indicator measurableSet_Ioc, fun s ↦ ?_, hM,
    fun s hs ↦ ?_⟩
  · by_cases hs : s ∈ Ioc 0 T
    · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
      rw [indicator_of_mem hs]
      refine le_of_tendsto (hcad.tendsto_nhdsLT_leftLim s).norm ?_
      filter_upwards [self_mem_nhdsWithin] with r hr using hM r ((le_of_lt hr).trans hs.2)
    · rw [indicator_of_notMem hs, norm_zero]
      exact (norm_nonneg _).trans (hM 0 zero_le)
  · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
    rw [indicator_of_mem hs, leftLim_eq_of_tendsto (hul s hs.1)]

/-- A right-continuous function with left limits is bounded above on bounded intervals. -/
lemma exists_forall_le_of_leftLimit {f fm : ℝ≥0 → ℝ}
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hl : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (fm t))) (t : ℝ≥0) :
    ∃ K, ∀ s ∈ Icc 0 t, f s ≤ K := by
  obtain ⟨-, M, -, -, hM, -⟩ := exists_bounded_leftLimit hr hl t
  exact ⟨M, fun s hs ↦ (le_abs_self _).trans (hM s hs.2)⟩

/-! ### Left limits of paths of finite measures -/

/-- The grid points strictly below `t` tend to `t` from the left. -/
private lemma tendsto_gridPoint_left {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n ↦ gridPoint n t) atTop (𝓝[<] t) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_gridPoint t, .of_forall fun n ↦ gridPoint_lt n ht⟩

private lemma measurable_gridPoint (n : ℕ) : Measurable (gridPoint n) := by
  have h : Measurable fun t : ℝ≥0 ↦ ⌈t * ((n : ℝ≥0) + 1)⌉₊ - 1 :=
    (measurable_from_top (f := fun k : ℕ ↦ k - 1)).comp
      (Nat.measurable_ceil.comp (measurable_id.mul measurable_const))
  exact ((measurable_from_top (f := fun k : ℕ ↦ (k : ℝ≥0))).comp h).div_const _

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

open scoped Classical in
/-- The left limits of a jointly measurable path of measures are jointly measurable, once the value
at time zero is removed. -/
lemma measurable_uncurry_measure_of_leftLimit {X : Type*} [MeasurableSpace X]
    {ζ ζm : ℝ≥0 → X → Measure E} [∀ s x, IsFiniteMeasure (ζ s x)] [∀ s x, IsFiniteMeasure (ζm s x)]
    (hζ : Measurable fun p : ℝ≥0 × X ↦ ζ p.1 p.2) (h : ∀ x, ∀ f : E →ᵇ ℝ, ∀ t, 0 < t →
      Tendsto (fun s ↦ ∫ y, f y ∂ζ s x) (𝓝[<] t) (𝓝 (∫ y, f y ∂ζm t x))) :
    Measurable fun p : ℝ≥0 × X ↦ if p.1 = 0 then 0 else ζm p.1 p.2 := by
  have hS : MeasurableSet {p : ℝ≥0 × X | p.1 = 0} :=
    measurable_fst (measurableSet_singleton (0 : ℝ≥0))
  have hfin (p : ℝ≥0 × X) : IsFiniteMeasure (if p.1 = 0 then 0 else ζm p.1 p.2) := by
    split_ifs <;> infer_instance
  have hfin' (n : ℕ) (p : ℝ≥0 × X) :
      IsFiniteMeasure (if p.1 = 0 then 0 else ζ (gridPoint n p.1) p.2) := by
    split_ifs <;> infer_instance
  refine measurable_measure_of_tendsto
    (κn := fun n (p : ℝ≥0 × X) ↦ if p.1 = 0 then 0 else ζ (gridPoint n p.1) p.2)
    (fun n ↦ Measurable.ite hS measurable_const (hζ.comp
      (((measurable_gridPoint n).comp measurable_fst).prodMk measurable_snd))) fun f p ↦ ?_
  by_cases hp : p.1 = 0
  · simp [hp]
  · simp only [hp, ite_false]
    have hp' := pos_iff_ne_zero.2 hp
    exact (h p.2 f p.1 hp').comp (tendsto_gridPoint_left hp')

section Determining

variable [InnerProductSpace ℝ E]

/-- The function `cos ⟪l, ·⟫` as a bounded continuous function. -/
noncomputable def cosInner (l : E) : E →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ cos ⟪l, x⟫) (by fun_prop) 1 fun _ ↦ abs_cos_le_one _

/-- The function `sin ⟪l, ·⟫` as a bounded continuous function. -/
noncomputable def sinInner (l : E) : E →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ sin ⟪l, x⟫) (by fun_prop) 1 fun _ ↦ abs_sin_le_one _

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma cosInner_apply (l x : E) : cosInner l x = cos ⟪l, x⟫ := rfl

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma sinInner_apply (l x : E) : sinInner l x = sin ⟪l, x⟫ := rfl

/-- The characteristic function in terms of the integrals of `cosInner` and `sinInner`. -/
lemma charFun_eq_cos_add_sin (μ : Measure E) [IsFiniteMeasure μ] (l : E) :
    charFun μ l
      = ((∫ x, cosInner l x ∂μ : ℝ) : ℂ) + ((∫ x, sinInner l x ∂μ : ℝ) : ℂ) * Complex.I := by
  have h (f : E →ᵇ ℝ) : Integrable (fun x ↦ (f x : ℂ)) μ := (f.integrable μ).ofReal
  rw [charFun_apply, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add (h _) ((h _).mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Complex.exp_mul_I, real_inner_comm]

/-- **Countably many test functions are enough.** There are countably many bounded continuous
functions whose integrals determine a finite measure: the real and imaginary parts of the
characteristic function at a dense sequence. -/
lemma exists_countable_determining (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ F : ℕ ⊕ ℕ → E →ᵇ ℝ, ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ i, ∫ x, F i x ∂μ = ∫ x, F i x ∂ν) → μ = ν := by
  refine ⟨Sum.elim (fun n ↦ cosInner (TopologicalSpace.denseSeq E n))
    fun n ↦ sinInner (TopologicalSpace.denseSeq E n), fun μ ν _ _ h ↦ ?_⟩
  refine Measure.ext_of_charFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq E)
    continuous_charFun continuous_charFun ?_)
  rintro _ ⟨n, rfl⟩
  have hc := h (.inl n)
  have hs := h (.inr n)
  simp only [Sum.elim_inl, Sum.elim_inr] at hc hs
  rw [charFun_eq_cos_add_sin, charFun_eq_cos_add_sin, hc, hs]

/-- A path of finite measures with left limits against bounded continuous functions differs from
them at countably many times at most. -/
lemma countable_setOf_leftLimit_measure_ne [FiniteDimensional ℝ E] {κ κm : ℝ≥0 → Measure E}
    [∀ t, IsFiniteMeasure (κ t)] [∀ t, IsFiniteMeasure (κm t)] (h : ∀ f : E →ᵇ ℝ, ∀ t, 0 < t →
      Tendsto (fun s ↦ ∫ x, f x ∂κ s) (𝓝[<] t) (𝓝 (∫ x, f x ∂κm t))) :
    {t | 0 < t ∧ κm t ≠ κ t}.Countable := by
  obtain ⟨F, hF⟩ := exists_countable_determining E
  refine (countable_iUnion fun i ↦ countable_setOf_leftLimit_ne (h (F i))).mono
    fun t ⟨ht, hne⟩ ↦ ?_
  by_contra hcon
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_not] at hcon
  exact hne (hF _ _ fun i ↦ hcon i ht)

end Determining

end LeftLimits

end MathFinLib
