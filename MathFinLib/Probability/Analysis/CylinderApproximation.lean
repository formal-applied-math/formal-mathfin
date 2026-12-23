/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Functions of finitely many coordinates

A measure on a product `ι → E`, possibly with uncountably many factors, is known through the
functions of finitely many coordinates. For a finite measure every bounded measurable function is
a limit in mean of bounded continuous functions of finitely many coordinates, and on a metric space
of bounded Lipschitz functions. On a finite product the products of bounded continuous functions of
one coordinate separate the finite measures, and on a countable product tightness can be checked one
coordinate at a time.

## Main results

* `exists_lipschitz_approx`: bounded Lipschitz functions approximate a bounded measurable function
  in mean.
* `exists_cylinder_approx`: so do, on a product, bounded continuous functions of finitely many
  coordinates.
* `ext_of_integral_prod_boundedContinuousFunction`: products of bounded continuous functions of
  one coordinate determine a finite measure on a finite product.
* `isTightMeasureSet_pi`: tight marginals give tightness on a countable product.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995]

## Tags

cylinder functions, density in mean, Lipschitz functions, tightness, product measure, MSC 28A33,
MSC 60B10
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace MathFinLib

/-! ### Products of functions of one coordinate -/

/-- The indicator of a set is at most `1` in absolute value. -/
lemma abs_indicator_one_le {X : Type*} (A : Set X) (x : X) : |A.indicator (1 : X → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ A <;> simp [h]

/-- The indicator of an event is measurable for any σ-algebra that contains the event. -/
lemma measurable_indicator_one {X : Type*} {m : MeasurableSpace X} {A : Set X}
    (hA : MeasurableSet[m] A) : Measurable[m] (A.indicator (1 : X → ℝ)) :=
  measurable_one.indicator hA

section Products

variable {T E : Type*} [TopologicalSpace E]

/-- A product of bounded continuous functions is bounded by the product of their norms. -/
lemma abs_prod_le (F : Finset T) (g : T → E →ᵇ ℝ) (ω : T → E) :
    |∏ t ∈ F, g t (ω t)| ≤ ∏ t ∈ F, ‖g t‖ := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ (g t).norm_coe_le_norm _

/-- A finite product of bounded continuous functions of one coordinate is a bounded continuous
function of finitely many coordinates. -/
lemma exists_cylinder_eq_prod (F : Finset T) (g : T → E →ᵇ ℝ) :
    ∃ G : (F → E) →ᵇ ℝ, ∀ ω : T → E, G (F.restrict ω) = ∏ t ∈ F, g t (ω t) := by
  refine ⟨∏ t : F, (g t).compContinuous ⟨fun y ↦ y t, continuous_apply t⟩, fun ω ↦ ?_⟩
  rw [FunLike.coe_prod, Finset.prod_apply]
  exact Finset.prod_coe_sort F fun t ↦ g t (ω t)

end Products

/-! ### Finite and countable products of spaces -/

/-- A set of measures on a countable product is tight if all its marginals are tight. -/
lemma isTightMeasureSet_pi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] {S : Set (Measure (∀ i, X i))}
    (h : ∀ i, IsTightMeasureSet (Measure.map (fun x ↦ x i) '' S)) : IsTightMeasureSet S := by
  simp only [isTightMeasureSet_iff_exists_isCompact_measure_compl_le, forall_mem_image] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK hKS using fun i ↦ h i (δ i) (hδ i)
  refine ⟨univ.pi K, isCompact_univ_pi hK, fun p hp ↦ ?_⟩
  calc p (univ.pi K)ᶜ = p (⋃ i, (fun x ↦ x i) ⁻¹' (K i)ᶜ) := by congr 1; ext; simp
    _ ≤ ∑' i, p ((fun x ↦ x i) ⁻¹' (K i)ᶜ) := measure_iUnion_le _
    _ ≤ ∑' i, δ i := tsum_le_tsum fun i ↦
      (Measure.le_map_apply (measurable_pi_apply i).aemeasurable _).trans (hKS i hp)
    _ ≤ ε := hδε.le

/-- A finite measure on a finite product is determined by the integrals of products of bounded
continuous functions of single coordinates. -/
lemma ext_of_integral_prod_boundedContinuousFunction {ι E : Type*} [Fintype ι]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {p q : Measure (ι → E)} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (h : ∀ f : ι → E →ᵇ ℝ, ∫ x, ∏ i, f i (x i) ∂p = ∫ x, ∏ i, f i (x i) ∂q) : p = q := by
  refine (MeasurableEquiv.prodPUnit (α := ι → E)).symm.map_measurableEquiv_injective <|
    Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g ↦ ?_
  rw [integral_map_equiv, integral_map_equiv]
  change ∫ x, (∏ i, f i (x i)) * g () ∂p = ∫ x, (∏ i, f i (x i)) * g () ∂q
  rw [integral_mul_const, integral_mul_const, h f]

/-! ### Density in mean -/

/-- Clip a real number to `[-1, 1]`. -/
private noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma lipschitzWith_clip : LipschitzWith 1 clip :=
  (LipschitzWith.id.const_min 1).const_max (-1)

private lemma abs_clip_le_one (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clip_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  rw [abs_le] at hx
  rw [clip, min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_sub_clip_le {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) : |x - clip y| ≤ |x - y| := by
  simpa [Real.dist_eq, clip_of_abs_le_one hx] using lipschitzWith_clip.dist_le_mul x y

/-- Clipping an approximation in mean of a function with values in `[-1, 1]` does no harm. -/
private lemma integral_abs_sub_clip_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {φ g : X → ℝ} (hb : ∀ x, |φ x| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm (φ - g) 1 ν ≤ ENNReal.ofReal ε) : ∫ x, |φ x - clip (g x)| ∂ν ≤ ε := by
  have hi : Integrable (φ - g) ν := memLp_one_iff_integrable.1 (h.trans_lt ENNReal.ofReal_lt_top)
  calc ∫ x, |φ x - clip (g x)| ∂ν ≤ ∫ x, ‖(φ - g) x‖ ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hi.norm
          (ae_of_all _ fun x ↦ abs_sub_clip_le (hb x) (g x))
    _ ≤ ε := by
        rw [integral_norm_eq_lintegral_eNorm hi.1, ← eLpNorm_one_eq_lintegral_eNorm hi.1]
        exact ENNReal.toReal_le_of_le_ofReal hε h

/-- To approximate `c 1_s` in mean, approximate `1_s`. -/
lemma eLpNorm_mul_sub_indicator_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {a k : X → ℝ} {s : Set X} (hs : MeasurableSet s) (ha : Measurable a) (hk : Integrable k ν)
    (hak : ∀ x, |a x - s.indicator 1 x| ≤ k x) {c : ℝ} {δ : NNReal}
    (h : ∫ x, k x ∂ν ≤ δ / (|c| + 1)) :
    eLpNorm ((fun x ↦ c * a x) - s.indicator fun _ ↦ c) 1 ν ≤ δ := by
  have hfk (x : X) : ‖((fun x ↦ c * a x) - s.indicator fun _ ↦ c) x‖ ≤ |c| * k x := by
    have e : ((fun x ↦ c * a x) - s.indicator fun _ ↦ c) x = c * (a x - s.indicator 1 x) := by
      by_cases hx : x ∈ s <;> simp [hx, mul_sub]
    rw [e, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hak x) (abs_nonneg c)
  have hi : Integrable ((fun x ↦ c * a x) - s.indicator fun _ ↦ c) ν :=
    (hk.const_mul |c|).mono' ((ha.const_mul c).sub
      (measurable_const.indicator hs)).aestronglyMeasurable (ae_of_all _ hfk)
  rw [eLpNorm_one_eq_lintegral_eNorm hi.1, ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  calc ∫ x, ‖((fun x ↦ c * a x) - s.indicator fun _ ↦ c) x‖ ∂ν ≤ |c| * ∫ x, k x ∂ν := by
        rw [← integral_const_mul]
        exact integral_mono hi.norm (hk.const_mul _) hfk
    _ ≤ |c| * (δ / (|c| + 1)) := by gcongr
    _ ≤ (|c| + 1) * (δ / (|c| + 1)) := by gcongr; linarith
    _ = δ := mul_div_cancel₀ _ (by positivity)

/-- Indicators are integrable against a finite measure. -/
lemma integrable_indicator_one {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    Integrable (s.indicator (1 : X → ℝ)) ν :=
  (integrable_const (1 : ℝ)).indicator hs

/-- Multiples of indicators are limits in mean of Lipschitz functions. -/
lemma exists_lipschitz_approx_indicator {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {s : Set X}
    (hs : MeasurableSet s) (c : ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → ℝ, eLpNorm (g - s.indicator fun _ ↦ c) 1 ν ≤ ε ∧ ∃ K, LipschitzWith K g := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hε)
  rw [ENNReal.coe_pos] at hδ
  have hr : 0 < δ / (|c| + 1) / 2 := by positivity
  obtain ⟨F, hFs, hF, hνF⟩ := hs.exists_isClosed_sdiff_lt (measure_ne_top ν s)
    (ENNReal.ofReal_pos.2 hr).ne'
  obtain ⟨k, K, hkL, hki, hk0, hk1, h1, hn⟩ : ∃ (k : X → ℝ) (K : NNReal), LipschitzWith K k ∧
      Integrable k ν ∧ (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≤ 1) ∧ (∀ x ∈ F, k x = 1) ∧
      ∫ x, k x ∂ν ≤ ν.real F + δ / (|c| + 1) / 2 := by
    have hpos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨n, hn⟩ := ((tendsto_integral_thickenedIndicator_of_isClosed ν hF hpos
      tendsto_one_div_add_atTop_nhds_zero_nat).eventually_le_const
        (lt_add_of_pos_right (ν.real F) hr)).exists
    exact ⟨_, _, NNReal.isometry_coe.lipschitzWith.comp
      (lipschitzWith_thickenedIndicator (hpos n) F), integrable_thickenedIndicator F (hpos n),
      fun x ↦ NNReal.coe_nonneg _, fun x ↦ thickenedIndicator_le_one (hpos n) F x,
      fun x hx ↦ congr_arg NNReal.toReal (thickenedIndicator_one (hpos n) F hx), hn⟩
  have hsF := hs.diff hF.measurableSet
  have hF1 := integrable_indicator_one (ν := ν) hF.measurableSet
  have hi : Integrable (fun x ↦ k x - F.indicator 1 x) ν := hki.sub hF1
  refine ⟨fun x ↦ c * k x, (eLpNorm_mul_sub_indicator_le hs hkL.continuous.measurable
    (k := fun x ↦ (k x - F.indicator 1 x) + (s \ F).indicator 1 x)
    (hi.add (integrable_indicator_one hsF)) (fun x ↦ ?_) ?_).trans hδε.le,
    _, (lipschitzWith_smul c).comp hkL⟩
  · have := hk0 x
    have := hk1 x
    by_cases hxF : x ∈ F
    · simp [hxF, hFs hxF, h1 x hxF]
    by_cases hxs : x ∈ s
    · have : x ∈ s \ F := ⟨hxs, hxF⟩
      simp only [hxs, indicator_of_mem, hxF, not_false_eq_true, indicator_of_notMem, this,
        Pi.one_apply, abs_le]
      constructor <;> linarith
    · simp [hxs, hxF, abs_of_nonneg (hk0 x)]
  · have h2 : ν.real (s \ F) ≤ δ / (|c| + 1) / 2 := ENNReal.toReal_le_of_le_ofReal hr.le hνF.le
    rw [integral_add hi (integrable_indicator_one hsF), integral_sub hki hF1,
      integral_indicator_one hF.measurableSet, integral_indicator_one hsF]
    linarith

/-- Bounded Lipschitz functions are dense in mean. -/
lemma exists_lipschitz_approx {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {φ : X → ℝ} (hφ : Measurable φ)
    (hb : ∀ x, |φ x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : NNReal) (g : X → ℝ), LipschitzWith K g ∧ (∀ x, |g x| ≤ 1) ∧
      ∫ x, |φ x - g x| ∂ν ≤ ε := by
  obtain ⟨g, hg, K, hK⟩ := MemLp.induction_dense (μ := ν) (p := 1) ENNReal.one_ne_top
    (fun g ↦ ∃ K, LipschitzWith K g)
    (fun c s hs _ ε hε ↦ exists_lipschitz_approx_indicator ν hs c hε)
    (fun f g ⟨K, hf⟩ ⟨L, hg⟩ ↦ ⟨K + L, hf.add hg⟩)
    (MemLp.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hb)) (ENNReal.ofReal_pos.2 hε).ne'
  exact ⟨_, _, lipschitzWith_clip.comp hK, fun x ↦ abs_clip_le_one _,
    integral_abs_sub_clip_le hb hε.le hg⟩

/-- Multiples of indicators are limits in mean of bounded continuous functions of finitely many
values. -/
lemma exists_cylinder_approx_indicator {ι E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (ν : Measure (ι → E))
    [IsFiniteMeasure ν] {s : Set (ι → E)} (hs : MeasurableSet s) (c : ℝ) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ h : (ι → E) → ℝ, eLpNorm (h - s.indicator fun _ ↦ c) 1 ν ≤ ε ∧
      ∃ (F : Finset ι) (g : (F → E) →ᵇ ℝ), h = fun x ↦ g (F.restrict x) := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hε)
  rw [ENNReal.coe_pos] at hδ
  have hr : 0 < δ / (|c| + 1) / 2 := by positivity
  obtain ⟨t, ht, hst⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν
    isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm).approx s hs
    (measure_ne_top _ _) _ hr
  obtain ⟨F, A, hA, rfl⟩ := (mem_measurableCylinders t).1 ht
  have hFm : Measurable (F.restrict : (ι → E) → F → E) := Finset.measurable_restrict F
  have hA1 := abs_indicator_one_le A
  obtain ⟨K, g, hgL, hgb, hg⟩ := exists_lipschitz_approx (ν.map F.restrict)
    (measurable_one.indicator hA) hA1 hr
  have hgm := hgL.continuous.measurable
  have hdm : Measurable fun y ↦ |A.indicator (1 : (F → E) → ℝ) y - g y| :=
    continuous_abs.measurable.comp ((measurable_one.indicator hA).sub hgm)
  rw [integral_map hFm.aemeasurable hdm.aestronglyMeasurable] at hg
  have hD := hs.symmDiff (hA.cylinder F)
  have hi : Integrable (fun x ↦ |A.indicator (1 : (F → E) → ℝ) (F.restrict x) -
      g (F.restrict x)|) ν := by
    refine .of_bound (hdm.comp hFm).aestronglyMeasurable (1 + 1) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hA1 _) (hgb _))
  refine ⟨_, (eLpNorm_mul_sub_indicator_le (c := c) hs (hgm.comp hFm)
    (hi.add (integrable_indicator_one hD)) (fun x ↦ ?_) ?_).trans hδε.le,
    F, .ofNormedAddCommGroup (fun y ↦ c * g y) (hgL.continuous.const_mul c) (|c| * 1)
      (fun y ↦ by rw [Real.norm_eq_abs, abs_mul]; gcongr; exact hgb y), rfl⟩
  · have h1 : |A.indicator (1 : (F → E) → ℝ) (F.restrict x) - s.indicator 1 x| ≤
        (symmDiff s (cylinder F A)).indicator 1 x := by
      by_cases hxs : x ∈ s <;> by_cases hxA : F.restrict x ∈ A <;>
        simp [hxs, hxA, Set.mem_symmDiff]
    refine (abs_sub_le _ (A.indicator (1 : (F → E) → ℝ) (F.restrict x)) _).trans ?_
    exact add_le_add (abs_sub_comm _ _).le h1
  · have h2 : ν.real (symmDiff s (cylinder F A)) ≤ δ / (|c| + 1) / 2 :=
      ENNReal.toReal_le_of_le_ofReal hr.le hst.le
    simp only [Pi.add_apply]
    rw [integral_add hi (integrable_indicator_one hD), integral_indicator_one hD]
    linarith

/-- Bounded continuous functions of finitely many values are dense in mean. -/
lemma exists_cylinder_approx {ι E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure (ι → E)) [IsFiniteMeasure ν]
    {φ : (ι → E) → ℝ} (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ι) (g : (F → E) →ᵇ ℝ), (∀ x, |g x| ≤ 1) ∧
      ∫ x, |φ x - g (F.restrict x)| ∂ν ≤ ε := by
  classical
  have hadd (h k : (ι → E) → ℝ) : (∃ (F : Finset ι) (g : (F → E) →ᵇ ℝ),
      h = fun x ↦ g (F.restrict x)) → (∃ (F : Finset ι) (g : (F → E) →ᵇ ℝ),
      k = fun x ↦ g (F.restrict x)) → ∃ (F : Finset ι) (g : (F → E) →ᵇ ℝ),
      h + k = fun x ↦ g (F.restrict x) := by
    rintro ⟨F, f, rfl⟩ ⟨G, g, rfl⟩
    refine ⟨F ∪ G, f.compContinuous ⟨Finset.restrict₂ (π := fun _ ↦ E) Finset.subset_union_left,
      Finset.continuous_restrict₂ _⟩ + g.compContinuous
        ⟨Finset.restrict₂ (π := fun _ ↦ E) Finset.subset_union_right,
          Finset.continuous_restrict₂ _⟩, ?_⟩
    ext x
    simp only [Pi.add_apply, FunLike.coe_add,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rfl
  obtain ⟨_, hg, F, g, rfl⟩ := MemLp.induction_dense (μ := ν) (p := 1) ENNReal.one_ne_top
    (fun h ↦ ∃ (F : Finset ι) (g : (F → E) →ᵇ ℝ), h = fun x ↦ g (F.restrict x))
    (fun c s hs _ ε hε ↦ exists_cylinder_approx_indicator ν hs c hε) hadd
    (MemLp.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hb)) (ENNReal.ofReal_pos.2 hε).ne'
  exact ⟨F, .ofNormedAddCommGroup (fun x ↦ clip (g x))
    (lipschitzWith_clip.continuous.comp g.continuous) 1 (fun x ↦ abs_clip_le_one _),
    fun x ↦ abs_clip_le_one _, integral_abs_sub_clip_le hb hε.le hg⟩

end MathFinLib
