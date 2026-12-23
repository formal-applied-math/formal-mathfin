/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Integrals against vector measures: densities, linear images, primitives

Three facts about the integral `∫ᵛ` that the calculus of paths of finite variation needs. The
measure `μ.withDensity d C` has a density with respect to `μ`, and an integral against it is an
integral against `μ`. If `κ` is the image of `μ` under a continuous linear map, then the map can be
moved into the pairing. On `ℝ≥0`, a vector measure `κ` of finite variation without an atom at zero
is the Stieltjes measure of its primitive `t ↦ κ (0, t]`.

The file also writes an integral against a signed measure as a difference of two integrals against
finite measures.

## Main results

* `integral_withDensity_vectorMeasure`: change of density, for a bounded integrand.
* `vectorMeasure_integral_of_forall_apply_eq`: the image under a continuous linear map.
* `vectorMeasure_ext_of_Ioc`: a vector measure on `ℝ≥0` is determined by its atoms and by the
  intervals `(0, t]`.
* `boundedVariationOn_primitive`, `vectorMeasure_primitive`: the primitive has bounded variation,
  and its measure is `κ`.
* `integral_signedMeasure_eq_sub`: the integral against a signed measure and its Jordan
  decomposition.

## Tags

vector measure, density, Stieltjes integral, bounded variation, MSC 28B05, MSC 26A45
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MathFinLib

section Density

variable {X E D F F' G H : Type*} {mX : MeasurableSpace X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A vector measure with an integrable density has finite variation. -/
lemma isFiniteMeasure_variation_withDensity (μ : VectorMeasure X F') {d : X → D}
    (hd : μ.Integrable d) (C : D →L[ℝ] F' →L[ℝ] F) :
    IsFiniteMeasure (μ.withDensity d C).variation := by
  have h {m₁ m₂ : Measure X} {c : ℝ≥0} (h : m₁ ≤ c • m₂) (hd : Integrable d m₂) :
      IsFiniteMeasure (m₁.withDensity fun x ↦ ‖d x‖ₑ) :=
    isFiniteMeasure_withDensity (hd.smul_measure_nnreal.mono_measure h).2.ne
  have := h (VectorMeasure.variation_transpose_le μ C) hd
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_WithDensity_le

/-- **Integration against a vector measure with a density.** For a bounded integrand `φ` the
integral of `φ` against `d μ` is the integral of `φ d` against `μ`. The pairings `B`, `C` and `B'`,
`ψ` are the two ways to bracket the triple product. -/
theorem integral_withDensity_vectorMeasure [CompleteSpace F] [CompleteSpace G]
    (μ : VectorMeasure X F') {d : X → D} (hd : μ.Integrable d)
    {C : D →L[ℝ] F' →L[ℝ] F} {B : E →L[ℝ] F →L[ℝ] G} {ψ : E →L[ℝ] D →L[ℝ] H}
    {B' : H →L[ℝ] F' →L[ℝ] G} (h : ∀ e x f, B e (C x f) = B' (ψ e x) f)
    {φ : X → E} (hφ : StronglyMeasurable φ) {K : ℝ} (hK : ∀ x, ‖φ x‖ ≤ K) :
    ∫ᵛ x, φ x ∂[B; μ.withDensity d C] = ∫ᵛ x, ψ (φ x) (d x) ∂[B'; μ] := by
  have := isFiniteMeasure_variation_withDensity μ hd C
  have hψ {φ : X → E} (hφ : AEStronglyMeasurable φ μ.variation) :
      AEStronglyMeasurable (fun x ↦ ψ (φ x) (d x)) μ.variation :=
    ψ.aestronglyMeasurable_comp₂ hφ hd.1
  have hle (φ : X → E) {K : ℝ} (hK : ∀ x, ‖φ x‖ ≤ K) (x : X) :
      ‖ψ (φ x) (d x)‖ ≤ ‖ψ‖ * K * ‖d x‖ :=
    (ψ.le_opNorm₂ _ _).trans (by gcongr; exact hK x)
  have hsimple (φ : SimpleFunc X E) :
      ∫ᵛ x, φ x ∂[B; μ.withDensity d C] = ∫ᵛ x, ψ (φ x) (d x) ∂[B'; μ] := by
    have hint (φ : SimpleFunc X E) : μ.Integrable fun x ↦ ψ (φ x) (d x) := by
      obtain ⟨K, hK⟩ := φ.exists_forall_norm_le
      exact (hd.norm.const_mul (‖ψ‖ * K)).mono' (hψ φ.aestronglyMeasurable)
        (ae_of_all _ (hle φ hK))
    induction φ using SimpleFunc.induction with
    | @const c s hs =>
      have h1 : B' ∘L ψ c = (ContinuousLinearMap.compL ℝ F' F G (B c)) ∘L C := by
        ext x f; simp [h]
      have h2 (x : X) : ψ (s.indicator (fun _ ↦ c) x) (d x)
          = s.indicator (fun x ↦ ψ c (d x)) x := by
        by_cases hx : x ∈ s <;> simp [hx]
      have h0 (x : X) : SimpleFunc.piecewise s hs (.const X c) (.const X 0) x
          = s.indicator (fun _ ↦ c) x := by
        by_cases hx : x ∈ s <;> simp [hx]
      simp only [h0, h2]
      rw [VectorMeasure.integral_indicator hs, VectorMeasure.integral_indicator hs,
        VectorMeasure.setIntegral_const, VectorMeasure.withDensity_apply hd,
        VectorMeasure.integral_continuousLinearMap_comp hd.restrict, h1,
        VectorMeasure.continuousLinearMap_apply_integral hd.restrict]
    | @add f g hfg hf hg =>
      have h0 (x : X) : (f + g) x = f x + g x := rfl
      simp only [h0, map_add, add_apply]
      rw [VectorMeasure.integral_fun_add (f.integrable_of_isFiniteMeasure)
        (g.integrable_of_isFiniteMeasure), VectorMeasure.integral_fun_add (hint f) (hint g), hf, hg]
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [VectorMeasure.integral_of_isEmpty]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x₀)
  have hlim (x : X) := hφ.tendsto_approxBounded_of_norm_le (hK x)
  have hbd (n : ℕ) (x : X) : ‖hφ.approxBounded K n x‖ ≤ K := hφ.norm_approxBounded_le hK0 n x
  refine tendsto_nhds_unique (VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ K)
    (fun n ↦ (hφ.approxBounded K n).aestronglyMeasurable) (integrable_const K)
    (fun n ↦ ae_of_all _ (hbd n)) (ae_of_all _ hlim)) ?_
  simp only [hsimple]
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ‖ * K * ‖d x‖)
    (fun n ↦ hψ (hφ.approxBounded K n).aestronglyMeasurable) (hd.norm.const_mul _)
    (fun n ↦ ae_of_all _ (hle _ (hbd n))) (ae_of_all _ fun x ↦ ?_)
  exact ((ψ.flip (d x)).continuous.tendsto _).comp (hlim x)

/-- If `κ` is the image of `μ` under a continuous linear map, then the map can be moved into the
pairing. -/
theorem vectorMeasure_integral_of_forall_apply_eq {μ : VectorMeasure X F'}
    {κ : VectorMeasure X F} {L : F' →L[ℝ] F} (h : ∀ s, MeasurableSet s → κ s = L (μ s))
    (B : E →L[ℝ] F →L[ℝ] G) {φ : X → E} (hφ : μ.Integrable φ) :
    ∫ᵛ x, φ x ∂[B; κ] = ∫ᵛ x, φ x ∂[(B.flip ∘L L).flip; μ] := by
  have h1 : κ.transpose B = μ.transpose (B.flip ∘L L).flip := by
    ext s hs x
    rw [congrFun (transpose_eq_cbmApplyMeasure _ _) s,
      congrFun (transpose_eq_cbmApplyMeasure _ _) s, cbmApplyMeasure_apply,
      cbmApplyMeasure_apply, h s hs]
    rfl
  have h2 : κ.variation ≤ ‖L‖₊ • μ.variation := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s hs ↦ ?_
    rw [h s hs]
    refine (L.le_opENorm (μ s)).trans ?_
    simp only [smul_apply]
    exact mul_le_mul_right (VectorMeasure.eNorm_measure_le_variation μ s) _
  have h3 := dominatedFinMeasAdditive_cbmApplyMeasure κ B
  rw [VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun]
  simp only [h1] at h3 ⊢
  exact (setToFun_congr_measure_of_integrable ((‖L‖₊ : ℝ≥0) : ℝ≥0∞) (by simp) h2 _ _ _ hφ).symm

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A bounded measurable function is integrable against a vector measure of finite variation. -/
lemma vectorMeasure_integrable_of_bound {μ : VectorMeasure X F} [IsFiniteMeasure μ.variation]
    {φ : X → E} (hφ : StronglyMeasurable φ) {K : ℝ} (hK : ∀ x, ‖φ x‖ ≤ K) : μ.Integrable φ :=
  Integrable.of_bound hφ.aestronglyMeasurable K (ae_of_all _ hK)

end Density

section Primitive

variable {G : Type*} [NormedAddCommGroup G]

/-- A vector measure on `ℝ≥0` is determined by its atoms and by the intervals `(0, t]`. -/
lemma vectorMeasure_ext_of_Ioc {μ κ : VectorMeasure ℝ≥0 G}
    (h : ∀ t, μ (Ioc 0 t) = κ (Ioc 0 t)) (h' : ∀ s, μ {s} = κ {s}) : μ = κ := by
  refine VectorMeasure.ext_of_Icc _ _ fun s t hst ↦ ?_
  have hd : Disjoint {s} (Ioc 0 t \ Ioc 0 s) := by
    rw [disjoint_singleton_left]
    rintro ⟨h1, h2⟩
    exact h2 ⟨h1.1, le_rfl⟩
  have hU : Icc s t = {s} ∪ (Ioc 0 t \ Ioc 0 s) := by
    ext x
    simp only [mem_Icc, mem_union, mem_singleton_iff, Set.mem_sdiff, mem_Ioc, not_and, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1.eq_or_lt with rfl | h3
      · exact .inl rfl
      · exact .inr ⟨⟨zero_le.trans_lt h3, h2⟩, fun _ ↦ h3⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hst⟩
      · exact ⟨(h2 h1.1).le, h1.2⟩
  have hsub : Ioc (0 : ℝ≥0) s ⊆ Ioc 0 t := Ioc_subset_Ioc_right hst
  rw [hU, VectorMeasure.of_union hd (measurableSet_singleton s)
      (measurableSet_Ioc.diff measurableSet_Ioc), VectorMeasure.of_union hd
      (measurableSet_singleton s) (measurableSet_Ioc.diff measurableSet_Ioc),
    VectorMeasure.of_sdiff measurableSet_Ioc measurableSet_Ioc hsub,
    VectorMeasure.of_sdiff measurableSet_Ioc measurableSet_Ioc hsub, h, h, h']

/-- The primitive `t ↦ κ (0, t]` of a vector measure of finite variation has bounded variation. -/
lemma boundedVariationOn_primitive (κ : VectorMeasure ℝ≥0 G) [IsFiniteMeasure κ.variation] :
    BoundedVariationOn (fun t ↦ κ (Ioc 0 t)) univ := by
  refine ((iSup_le ?_).trans_lt (measure_lt_top κ.variation univ)).ne
  rintro ⟨n, u, hu, -⟩
  have h (i : ℕ) : edist (κ (Ioc 0 (u (i + 1)))) (κ (Ioc 0 (u i)))
      ≤ κ.variation (Ioc (u i) (u (i + 1))) := by
    have h1 := VectorMeasure.of_sdiff (v := κ) measurableSet_Ioc measurableSet_Ioc
      (Ioc_subset_Ioc_right (hu (Nat.le_succ i)) : Ioc 0 (u i) ⊆ Ioc 0 (u (i + 1)))
    have h2 : Ioc 0 (u (i + 1)) \ Ioc 0 (u i) = Ioc (u i) (u (i + 1)) := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioc, not_and, not_le]
      exact ⟨fun h ↦ ⟨h.2 h.1.1, h.1.2⟩, fun h ↦ ⟨⟨zero_le.trans_lt h.1, h.2⟩, fun _ ↦ h.1⟩⟩
    rw [eDist_eq_eNorm_sub, ← h1, h2]
    exact VectorMeasure.eNorm_measure_le_variation _ _
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  have hd : Pairwise (Function.onFun Disjoint fun i ↦ Ioc (u i) (u (i + 1))) :=
    Monotone.pairwise_disjoint_on_Ioc_succ hu
  rw [← measure_biUnion_finset (hd.set_pairwise _) fun _ _ ↦ measurableSet_Ioc]
  exact measure_mono (subset_univ _)

variable [NormedSpace ℝ G] [CompleteSpace G]

/-- Continuity of a vector measure of finite variation along a family of sets that converges
pointwise. -/
lemma tendsto_vectorMeasure_of_indicator (κ : VectorMeasure ℝ≥0 G)
    [IsFiniteMeasure κ.variation] {l : Filter ℝ≥0} [l.IsCountablyGenerated] {A : ℝ≥0 → Set ℝ≥0}
    {S : Set ℝ≥0} (hA : ∀ r, MeasurableSet (A r)) (hS : MeasurableSet S)
    (h : ∀ x, ∀ᶠ r in l, x ∈ A r ↔ x ∈ S) : Tendsto (fun r ↦ κ (A r)) l (𝓝 (κ S)) := by
  have h1 {S : Set ℝ≥0} (hS : MeasurableSet S) :
      ∫ᵛ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂•κ = κ S := by
    rw [VectorMeasure.integral_indicator_const _ hS]; simp
  have h2 : Tendsto (fun r ↦ ∫ᵛ x, (A r).indicator (fun _ ↦ (1 : ℝ)) x ∂•κ) l
      (𝓝 (∫ᵛ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂•κ)) := by
    refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (.of_forall fun r ↦ (measurable_const.indicator (hA r)).aestronglyMeasurable)
      ⟨1, .of_forall fun r ↦ ae_of_all _ fun x ↦ ?_⟩ (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ A r <;> simp [hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h x] with r hr
      by_cases hx : x ∈ S <;> simp [hx, hr]
  rw [h1 hS] at h2
  exact h2.congr fun r ↦ h1 (hA r)

/-- The primitive `t ↦ κ (0, t]` is right-continuous. -/
lemma continuousWithinAt_primitive (κ : VectorMeasure ℝ≥0 G) [IsFiniteMeasure κ.variation]
    (s : ℝ≥0) : ContinuousWithinAt (fun t ↦ κ (Ioc 0 t)) (Ici s) s := by
  refine tendsto_vectorMeasure_of_indicator κ (fun _ ↦ measurableSet_Ioc) measurableSet_Ioc
    fun x ↦ ?_
  rcases le_or_gt x s with hx | hx
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp [hx, hx.trans hr]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with r hr
    simp [hx.not_ge, (mem_Iio.1 hr).not_ge]

/-- The left limit of the primitive at `s` is `κ (0, s)`. -/
lemma tendsto_primitive_left (κ : VectorMeasure ℝ≥0 G) [IsFiniteMeasure κ.variation] (s : ℝ≥0) :
    Tendsto (fun t ↦ κ (Ioc 0 t)) (𝓝[<] s) (𝓝 (κ (Ioo 0 s))) := by
  refine tendsto_vectorMeasure_of_indicator κ (fun _ ↦ measurableSet_Ioc) measurableSet_Ioo
    fun x ↦ ?_
  rcases lt_or_ge x s with hx | hx
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with r hr
    simp [hx, (mem_Ioi.1 hr).le]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp [hx.not_gt, lt_of_lt_of_le (mem_Iio.1 hr) hx]

/-- The jump of the primitive at `s` is the atom of `κ`. -/
lemma leftLim_primitive (κ : VectorMeasure ℝ≥0 G) [IsFiniteMeasure κ.variation] {s : ℝ≥0}
    (hs : 0 < s) : (fun t ↦ κ (Ioc 0 t)).leftLim s = κ (Ioc 0 s) - κ {s} := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  rw [leftLim_eq_of_tendsto (tendsto_primitive_left κ s), eq_sub_iff_add_eq,
    ← VectorMeasure.of_union (by simp) measurableSet_Ioo (measurableSet_singleton s),
    Ioo_union_right hs]

/-- The measure of the primitive of `κ` is `κ`, if `κ` has no atom at zero. -/
lemma vectorMeasure_primitive (κ : VectorMeasure ℝ≥0 G) [IsFiniteMeasure κ.variation]
    (h0 : κ {0} = 0) : (boundedVariationOn_primitive κ).vectorMeasure = κ := by
  have hr (t : ℝ≥0) := (continuousWithinAt_primitive κ t).rightLim_eq
  refine vectorMeasure_ext_of_Ioc (fun t ↦ ?_) fun s ↦ ?_
  · rw [BoundedVariationOn.vectorMeasure_Ioc _ zero_le, hr, hr]; simp
  · rw [BoundedVariationOn.vectorMeasure_singleton, hr]
    rcases eq_or_ne s 0 with rfl | hs
    · rw [leftLim_eq_of_isBot (fun _ ↦ zero_le), h0, sub_self]
    · rw [leftLim_primitive κ (pos_iff_ne_zero.2 hs), sub_sub_cancel]

end Primitive

section SignedMeasure

variable {X F : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of an integrable function against a signed measure is the difference of its
integrals against the two parts of the Jordan decomposition. -/
theorem integral_signedMeasure_eq_sub (μ : SignedMeasure X) {f : X → F}
    (hf : Integrable f μ.totalVariation) :
    ∫ᵛ x, f x ∂<•μ = ∫ x, f x ∂μ.toJordanDecomposition.posPart
      - ∫ x, f x ∂μ.toJordanDecomposition.negPart := by
  rw [SignedMeasure.totalVariation, integrable_add_measure] at hf
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure]
  · simp
  · simpa [VectorMeasure.Integrable] using hf.1
  · simpa [VectorMeasure.Integrable] using hf.2

end SignedMeasure

end MathFinLib
