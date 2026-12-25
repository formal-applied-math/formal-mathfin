/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictable
public import MathFinLib.Probability.Jumps.MarkIntegral
public import MathFinLib.Probability.Jumps.PoissonRandomMeasure
public import MathFinLib.Probability.Martingales.CompletedFiltration
public import MathFinLib.Probability.Martingales.ContinuousExit
public import MathFinLib.Probability.Martingales.LocalBracket
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral
public import MathFinLib.Probability.Martingales.StochasticInterval

/-!
# Random measures with a deterministic intensity: compensation and martingales

Let `m` be a random measure on `ℝ × E`, where `(s, x)` stands for a mark `x` at the time `s`. It has
the intensity `dt ⊗ ν` for a filtration if the count `m((s, t] × B)` is known at `t`, with the mean
`(t - s) ν(B)` given the past at `s`, for every set `B` of marks with `ν(B) < ∞`. This is the
martingale property of the compensated counts, and it is all that is assumed: independence of the
increments is not needed. The two main examples are a Poisson random measure with its history
(`PoissonRandomMeasure.hasJumpIntensity`) and the jumps of a compound Poisson process
(`JumpDiffusionDrivers.hasJumpIntensity`). Independent information, such as a Brownian motion, and
the null sets may be added to the filtration.

From the counts one gets the **compensation formula** for predictable fields `G ((s, ω), x) ≥ 0`,
`E ∫_{(0, t]} ∫ G dm = E ∫₀ᵗ ∫ G dν ds`, by a monotone class argument over predictable rectangles.
For a field with a sign the compensated integral `∫ ∫ G (dm - dν ds)` is a martingale if
`E ∫₀ᵗ ∫ |G| dν ds` is finite, and a local martingale if `∫₀ᵗ ∫ |G| dν ds` is almost surely finite.
Here `P` is a finite measure and `ν` is `σ`-finite, and for the martingales the filtration is
complete.

The integrals are Lebesgue integrals in each scenario. The `L²` theory of the compensated Poisson
integral, for fields which are square integrable only, is in the modules `PoissonCompensated…`.

## Main definitions

* `HasJumpIntensity`: random measures with the intensity `dt ⊗ ν` for a filtration.
* `compensatedMarkIntegral`: the integral over `(0, t] × E` against `m - dt ⊗ ν` as a process.

## Main results

* `HasJumpIntensity.of_indep`: counts which are independent of the past, with the right means.
* `HasJumpIntensity.sup`, `HasJumpIntensity.nullAugmentation`: larger filtrations with the same
  intensity.
* `HasJumpIntensity.aestronglyMeasurable_lintegral_and_eq`: the compensation formula.
* `HasJumpIntensity.stronglyAdapted_markIntegral`, `IsMarkIntegrable.continuous`: the integrals are
  adapted, and the compensator is continuous.
* `HasJumpIntensity.integrable_and_integral_eq`: the means of the integrals.
* `HasJumpIntensity.martingale_compensatedMarkIntegral`: the compensated integral as a martingale.
* `HasJumpIntensity.exists_isLocalMartingale_compensatedMarkIntegral`: the compensated integral as
  a local martingale.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003]
* [N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion
  Processes*][IkedaWatanabe1989]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

random measure, intensity, compensator, compensation formula, marked point process, martingale,
local martingale, MSC 60G57, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open FilteredIto.CommonPredictable (generateFrom_predictableRectangles)
open scoped NNReal ENNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : Ω → Measure (ℝ × E)} {ν : Measure E}

/-- The random measure `m` on `ℝ × E` has the **intensity** `dt ⊗ ν` for the filtration `𝓕`: the
count `m((s, t] × B)` of a set `B` of marks with `ν B < ∞` is `𝓕 t`-measurable, and its mean given
`𝓕 s` is `(t - s) ν(B)`. Nothing says that the counts are integers: the measure `dt ⊗ ν` itself is
an example (`hasJumpIntensity_referenceIntensity`). That `m` is a sum of unit masses is the property
`IsJumpMeasure`. -/
structure HasJumpIntensity (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (m : Ω → Measure (ℝ × E))
    (ν : Measure E) : Prop where
  /-- The counts are adapted. -/
  measurable_count : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃B : Set E⦄, MeasurableSet B → ν B ≠ ∞ →
    Measurable[𝓕 t] fun ω ↦ m ω (Ioc (s : ℝ) t ×ˢ B)
  /-- The conditional mean of a count is the intensity. -/
  setLIntegral_count : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃A : Set Ω⦄, MeasurableSet[𝓕 s] A →
    ∀ ⦃B : Set E⦄, MeasurableSet B → ν B ≠ ∞ →
      ∫⁻ ω in A, m ω (Ioc (s : ℝ) t ×ˢ B) ∂P = ENNReal.ofReal (t - s) * ν B * P A

/-- The deterministic measure `dt ⊗ ν` has the intensity `dt ⊗ ν`. -/
theorem hasJumpIntensity_referenceIntensity [SigmaFinite ν] (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : HasJumpIntensity 𝓕 P (fun _ ↦ referenceIntensity ν) ν where
  measurable_count _ _ _ _ _ _ := measurable_const
  setLIntegral_count s t _ A _ B _ _ := by
    rw [setLIntegral_const, referenceIntensity_box (NNReal.coe_nonneg s)]

/-- **Independent increments.** Let the count `m((s, t] × B)` of a set of marks with `ν B < ∞` be
known at `t`, be independent of the past at `s < t` and have the mean `(t - s) ν(B)`. Then `m` has
the intensity `dt ⊗ ν`. -/
theorem HasJumpIntensity.of_indep
    (hm : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃B : Set E⦄, MeasurableSet B → ν B ≠ ∞ →
      Measurable[𝓕 t] fun ω ↦ m ω (Ioc (s : ℝ) t ×ˢ B))
    (hind : ∀ ⦃s t : ℝ≥0⦄, s < t → ∀ ⦃B : Set E⦄, MeasurableSet B → ν B ≠ ∞ →
      Indep (𝓕 s) (MeasurableSpace.comap (fun ω ↦ m ω (Ioc (s : ℝ) t ×ˢ B)) inferInstance) P)
    (hmean : ∀ ⦃s t : ℝ≥0⦄, s < t → ∀ ⦃B : Set E⦄, MeasurableSet B → ν B ≠ ∞ →
      ∫⁻ ω, m ω (Ioc (s : ℝ) t ×ˢ B) ∂P = ENNReal.ofReal (t - s) * ν B) :
    HasJumpIntensity 𝓕 P m ν where
  measurable_count := hm
  setLIntegral_count s t hst A hA B hB hν := by
    obtain rfl | hst' := hst.eq_or_lt
    · simp
    have hA' : MeasurableSet A := 𝓕.le s A hA
    have h := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (f := A.indicator 1) (𝓕.le s) ((hm hst hB hν).mono (𝓕.le t) le_rfl).comap_le
      (hind hst' hB hν) (measurable_const.indicator hA) (comap_measurable _)
    rw [lintegral_indicator_one hA', hmean hst' hB hν] at h
    rw [← lintegral_indicator hA']
    refine (lintegral_congr fun ω ↦ ?_).trans (h.trans (mul_comm _ _))
    by_cases hω : ω ∈ A <;> simp [hω]

theorem prod_predictable_le (𝓕 : Filtration ℝ≥0 mΩ) :
    𝓕.predictable.prod mE ≤ (Prod.instMeasurableSpace : MeasurableSpace ((ℝ≥0 × Ω) × E)) :=
  sup_le_sup (MeasurableSpace.comap_mono 𝓕.predictable_le_prod) le_rfl

theorem measurable_markPoint (𝓕 : Filtration ℝ≥0 mΩ) (ω : Ω) :
    Measurable[_, 𝓕.predictable.prod mE] (markPoint ω : ℝ × E → (ℝ≥0 × Ω) × E) :=
  ((measurable_markPoint_uncurry (mΩ := mΩ)).comp measurable_prodMk_left).mono le_rfl
    (prod_predictable_le 𝓕)

/-- Countably many predictable rectangles cover `[0, ∞) × Ω`. -/
theorem isCountablySpanning_predictableRectangles (𝓕 : Filtration ℝ≥0 mΩ) :
    IsCountablySpanning 𝓕.predictableRectangles := by
  refine ⟨fun n ↦ Nat.casesOn n ({⊥} ×ˢ univ) fun k ↦ Ioc 0 ((k : ℝ≥0) + 1) ×ˢ univ, ?_, ?_⟩
  · rintro (_ | k)
    · exact .inl ⟨univ, MeasurableSet.univ, rfl⟩
    · exact .inr ⟨0, k + 1, by positivity, univ, MeasurableSet.univ, rfl⟩
  · refine eq_univ_of_forall fun ⟨t, ω⟩ ↦ mem_iUnion.2 ?_
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨0, by simp⟩
    · obtain ⟨k, hk⟩ := exists_nat_ge t
      exact ⟨k + 1, ⟨pos_iff_ne_zero.2 ht, hk.trans (by simp)⟩, trivial⟩

/-- For the predictable σ-algebra `𝓟`, the σ-algebra `𝓟 ⊗ 𝓔` on `([0, ∞) × Ω) × E` is generated by
the products of a predictable rectangle and a measurable set of marks. -/
theorem predictable_prod_eq_generateFrom (𝓕 : Filtration ℝ≥0 mΩ) :
    𝓕.predictable.prod mE = MeasurableSpace.generateFrom
      (image2 (· ×ˢ ·) 𝓕.predictableRectangles {B : Set E | MeasurableSet B}) :=
  (@generateFrom_eq_prod _ _ 𝓕.predictable mE _ _ (generateFrom_predictableRectangles 𝓕)
    MeasurableSpace.generateFrom_measurableSet (isCountablySpanning_predictableRectangles 𝓕)
    isCountablySpanning_measurableSet).symm

/-- The part of a predictable rectangle which lies in `(0, t] × K`. -/
private theorem markPoint_preimage_inter {i j t : ℝ≥0} {A : Set Ω} {B K : Set E} (ω : Ω) :
    markPoint ω ⁻¹' ((Ioc i j ×ˢ A) ×ˢ B) ∩ Ioc (0 : ℝ) t ×ˢ K =
      {z | ω ∈ A ∧ z ∈ Ioc (i : ℝ) (min j t : ℝ≥0) ×ˢ (K ∩ B)} := by
  ext ⟨s, x⟩
  simp only [markPoint, mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_ofPred_eq,
    NNReal.coe_min, le_min_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, hA⟩, hB⟩, ⟨h0, ht⟩, hK⟩
    have hs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ h0.le
    rw [← NNReal.coe_lt_coe, hs] at h1
    rw [← NNReal.coe_le_coe, hs] at h2
    exact ⟨hA, ⟨h1, h2, ht⟩, hK, hB⟩
  · rintro ⟨hA, ⟨h1, h2, ht⟩, hK, hB⟩
    have h0 : 0 < s := i.2.trans_lt h1
    have hs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ h0.le
    refine ⟨⟨⟨⟨?_, ?_⟩, hA⟩, hB⟩, ⟨h0, ht⟩, hK⟩
    · rwa [← NNReal.coe_lt_coe, hs]
    · rwa [← NNReal.coe_le_coe, hs]

namespace HasJumpIntensity

/-- The count of a predictable rectangle. -/
private theorem count_rect (h : HasJumpIntensity 𝓕 P m ν) {t : ℝ≥0} {K : Set E}
    (hK : MeasurableSet K) (hKν : ν K ≠ ∞) {C : Set ((ℝ≥0 × Ω) × E)}
    (hC : C ∈ image2 (· ×ˢ ·) 𝓕.predictableRectangles {B : Set E | MeasurableSet B}) :
    Measurable[𝓕 t] (fun ω ↦ m ω (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K)) ∧
      ∃ c : ℝ≥0∞, ∀ m' : Ω → Measure (ℝ × E), HasJumpIntensity 𝓕 P m' ν →
        ∫⁻ ω, m' ω (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) ∂P = c := by
  obtain ⟨D, hD, B, hB, rfl⟩ := hC
  rcases hD with ⟨A, -, rfl⟩ | ⟨i, j, hij, A, hA, rfl⟩
  · have h0 (ω : Ω) : markPoint ω ⁻¹' (({⊥} ×ˢ A) ×ˢ B) ∩ Ioc (0 : ℝ) t ×ˢ K = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ⟨s, x⟩ ⟨⟨⟨h1, -⟩, -⟩, ⟨h2, -⟩, -⟩
      exact (Real.toNNReal_pos.2 h2).ne' h1
    simp only [h0, measure_empty, lintegral_zero]
    exact ⟨measurable_const, 0, fun _ _ ↦ rfl⟩
  · simp only [markPoint_preimage_inter]
    have hKB : ν (K ∩ B) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hKν
    rcases le_total i (min j t) with hi | hi
    · have key (m' : Ω → Measure (ℝ × E)) :
          (fun ω ↦ m' ω {z | ω ∈ A ∧ z ∈ Ioc (i : ℝ) (min j t : ℝ≥0) ×ˢ (K ∩ B)}) =
            A.indicator fun ω ↦ m' ω (Ioc (i : ℝ) (min j t : ℝ≥0) ×ˢ (K ∩ B)) := by
        ext ω
        by_cases hω : ω ∈ A
        · simp only [hω, true_and, indicator_of_mem]
          rfl
        · simp [hω]
      rw [key]
      refine ⟨((h.measurable_count hi (hK.inter hB) hKB).mono (𝓕.mono (min_le_right _ _))
        le_rfl).indicator (𝓕.mono (hi.trans (min_le_right _ _)) _ hA),
        ENNReal.ofReal ((min j t : ℝ≥0) - i) * ν (K ∩ B) * P A, fun m' h' ↦ ?_⟩
      · rw [key, lintegral_indicator (𝓕.le i _ hA)]
        exact h'.setLIntegral_count hi hA (hK.inter hB) hKB
    · have h0 : Ioc (i : ℝ) (min j t : ℝ≥0) = ∅ := Ioc_eq_empty (not_lt.2 (by exact_mod_cast hi))
      simp only [h0, empty_prod, mem_empty_iff_false, and_false, ofPred_false, measure_empty,
        lintegral_zero]
      exact ⟨measurable_const, 0, fun _ _ ↦ rfl⟩

/-- The mean count of `(0, t] × K` is finite. -/
private theorem lintegral_box_ne_top [IsFiniteMeasure P] (h : HasJumpIntensity 𝓕 P m ν) (t : ℝ≥0)
    {K : Set E} (hK : MeasurableSet K) (hKν : ν K ≠ ∞) :
    ∫⁻ ω, m ω (Ioc (0 : ℝ) t ×ˢ K) ∂P ≠ ∞ := by
  have h1 := h.setLIntegral_count (zero_le : 0 ≤ t) MeasurableSet.univ hK hKν
  rw [setLIntegral_univ, NNReal.coe_zero] at h1
  rw [h1]
  finiteness

/-- The compensation formula for the points of a predictable set in `(0, t] × K`. -/
private theorem count_predictable [IsFiniteMeasure P] [SigmaFinite ν]
    (h : HasJumpIntensity 𝓕 P m ν) (t : ℝ≥0) {K : Set E} (hK : MeasurableSet K) (hKν : ν K ≠ ∞)
    {C : Set ((ℝ≥0 × Ω) × E)} (hC : MeasurableSet[𝓕.predictable.prod mE] C) :
    AEStronglyMeasurable[𝓕 t] (fun ω ↦ m ω (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K)) P ∧
      ∫⁻ ω, m ω (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) ∂P =
        ∫⁻ ω, referenceIntensity ν (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) ∂P := by
  have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
  have hR : MeasurableSet (Ioc (0 : ℝ) t ×ˢ K) := measurableSet_Ioc.prod hK
  have hmeas {C : Set ((ℝ≥0 × Ω) × E)} (hC : MeasurableSet[𝓕.predictable.prod mE] C) (ω : Ω) :
      MeasurableSet (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) :=
    (measurable_markPoint 𝓕 ω hC).inter hR
  have hrefm {C : Set ((ℝ≥0 × Ω) × E)} (hC : MeasurableSet[𝓕.predictable.prod mE] C) :
      Measurable fun ω ↦ referenceIntensity ν (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) :=
    measurable_measure_prodMk_left ((measurable_markPoint_uncurry
      (prod_predictable_le 𝓕 _ hC)).inter (measurable_snd hR))
  induction C, hC using MeasurableSpace.induction_on_inter (predictable_prod_eq_generateFrom 𝓕)
    (𝓕.isSetSemiring_predictableRectangles.isPiSystem.prod
      MeasurableSpace.isPiSystem_measurableSet) with
  | empty => simp [aestronglyMeasurable_const]
  | basic C hC =>
    obtain ⟨h1, c, hc⟩ := h.count_rect (t := t) hK hKν hC
    exact ⟨h1.stronglyMeasurable.aestronglyMeasurable, (hc m h).trans (hc _ href).symm⟩
  | compl C hC ih =>
    have hbox (m' : Ω → Measure (ℝ × E)) (h' : HasJumpIntensity 𝓕 P m' ν) :
        ∀ᵐ ω ∂P, m' ω (markPoint ω ⁻¹' Cᶜ ∩ Ioc (0 : ℝ) t ×ˢ K) =
          m' ω (Ioc (0 : ℝ) t ×ˢ K) - m' ω (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) := by
      have hm := (h'.measurable_count zero_le hK hKν).mono (𝓕.le t) le_rfl
      filter_upwards [ae_lt_top hm (h'.lintegral_box_ne_top t hK hKν)] with ω hω
      rw [← measure_sdiff inter_subset_right (hmeas hC ω).nullMeasurableSet
        (measure_ne_top_of_subset inter_subset_right hω.ne)]
      congr 1
      ext z
      simp only [preimage_compl, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
      tauto
    have hsub (m' : Ω → Measure (ℝ × E)) (h' : HasJumpIntensity 𝓕 P m' ν)
        (hm' : AEMeasurable (fun ω ↦ m' ω (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K)) P) :
        ∫⁻ ω, m' ω (markPoint ω ⁻¹' Cᶜ ∩ Ioc (0 : ℝ) t ×ˢ K) ∂P =
          ∫⁻ ω, m' ω (Ioc (0 : ℝ) t ×ˢ K) ∂P -
            ∫⁻ ω, m' ω (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) ∂P := by
      rw [lintegral_congr_ae (hbox m' h'), lintegral_sub' hm'
        (ne_top_of_le_ne_top (h'.lintegral_box_ne_top t hK hKν)
          (lintegral_mono fun ω ↦ measure_mono inter_subset_right))
        (ae_of_all _ fun ω ↦ measure_mono inter_subset_right)]
    refine ⟨?_, ?_⟩
    · refine AEStronglyMeasurable.congr ?_ (EventuallyEq.symm (hbox m h))
      obtain ⟨g, hg, hge⟩ := ih.1
      have h1 : Measurable[𝓕 t] fun ω ↦ m ω (Ioc (0 : ℝ) t ×ˢ K) :=
        h.measurable_count zero_le hK hKν
      exact ⟨fun ω ↦ m ω (Ioc (0 : ℝ) t ×ˢ K) - g ω,
        (Measurable.sub h1 hg.measurable).stronglyMeasurable,
        hge.mono fun ω hω ↦ congrArg (m ω (Ioc (0 : ℝ) t ×ˢ K) - ·) hω⟩
    · have h1 := h.setLIntegral_count (zero_le : 0 ≤ t) MeasurableSet.univ hK hKν
      have h2 := href.setLIntegral_count (zero_le : 0 ≤ t) MeasurableSet.univ hK hKν
      rw [setLIntegral_univ, NNReal.coe_zero] at h1 h2
      rw [hsub m h (ih.1.mono (𝓕.le t)).aemeasurable, hsub _ href (hrefm hC).aemeasurable,
        ih.2, h1, h2]
  | iUnion C hd hC ih =>
    have hsum (μ : Measure (ℝ × E)) (ω : Ω) :
        μ (markPoint ω ⁻¹' (⋃ n, C n) ∩ Ioc (0 : ℝ) t ×ˢ K) =
          ∑' n, μ (markPoint ω ⁻¹' C n ∩ Ioc (0 : ℝ) t ×ˢ K) := by
      rw [preimage_iUnion, iUnion_inter, measure_iUnion _ fun n ↦ hmeas (hC n) ω]
      exact fun i j hij ↦ ((hd hij).preimage _).mono inter_subset_left inter_subset_left
    simp only [hsum]
    refine ⟨?_, ?_⟩
    · choose g hg hge using fun n ↦ (ih n).1
      have hgm : Measurable[𝓕 t] fun ω ↦ ∑' n, g n ω :=
        @Measurable.tsum _ _ _ (𝓕 t) _ _ _ _ _ _ _ _ _ _ _ _ fun n ↦ (hg n).measurable
      refine ⟨fun ω ↦ ∑' n, g n ω, hgm.stronglyMeasurable, ?_⟩
      filter_upwards [ae_all_iff.2 hge] with ω hω
      exact tsum_congr hω
    · rw [lintegral_tsum fun n ↦ ((ih n).1.mono (𝓕.le t)).aemeasurable,
        lintegral_tsum fun n ↦ (hrefm (hC n)).aemeasurable]
      exact tsum_congr fun n ↦ (ih n).2

/-- **Compensation formula.** Let `P` be a finite measure and `ν` `σ`-finite. For a measurable
`G ≥ 0` on the space of times, scenarios and marks, predictable in time and scenario, the integral
over `(0, t] × E` against a random measure with intensity `dt ⊗ ν` has the same mean as the integral
against `dt ⊗ ν`. It is known at time `t`, up to a null event. -/
theorem aestronglyMeasurable_lintegral_and_eq [IsFiniteMeasure P] [SigmaFinite ν]
    (h : HasJumpIntensity 𝓕 P m ν) (t : ℝ≥0) {G : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hG : Measurable[𝓕.predictable.prod mE] G) :
    AEStronglyMeasurable[𝓕 t]
        (fun ω ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, G (markPoint ω z) ∂m ω) P ∧
      ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, G (markPoint ω z) ∂m ω ∂P =
        ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, G (markPoint ω z) ∂referenceIntensity ν ∂P := by
  have hGm {G : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hG : Measurable[𝓕.predictable.prod mE] G) (ω : Ω) :
      Measurable fun z ↦ G (markPoint ω z) := hG.comp (measurable_markPoint 𝓕 ω)
  have hrefm {G : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hG : Measurable[𝓕.predictable.prod mE] G) (K : Set E) :
      Measurable fun ω ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G (markPoint ω z) ∂referenceIntensity ν :=
    ((hG.mono (prod_predictable_le 𝓕) le_rfl).comp
      measurable_markPoint_uncurry).lintegral_prod_right'
  have key {K : Set E} (hK : MeasurableSet K) (hKν : ν K ≠ ∞) :
      AEStronglyMeasurable[𝓕 t] (fun ω ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G (markPoint ω z) ∂m ω) P ∧
        ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G (markPoint ω z) ∂m ω ∂P =
          ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G (markPoint ω z) ∂referenceIntensity ν ∂P := by
    refine @Measurable.ennreal_induction _ (𝓕.predictable.prod mE) (fun G ↦
      AEStronglyMeasurable[𝓕 t] (fun ω ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G (markPoint ω z) ∂m ω) P ∧
        ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G (markPoint ω z) ∂m ω ∂P =
          ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G (markPoint ω z) ∂referenceIntensity ν ∂P)
      ?_ ?_ ?_ G hG
    · intro c C hC
      have h1 (μ : Measure (ℝ × E)) (ω : Ω) :
          ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, C.indicator (fun _ ↦ c) (markPoint ω z) ∂μ =
            c * μ (markPoint ω ⁻¹' C ∩ Ioc (0 : ℝ) t ×ˢ K) := by
        have h2 : (fun z ↦ C.indicator (fun _ ↦ c) (markPoint ω z)) =
            (markPoint ω ⁻¹' C).indicator fun _ ↦ c := rfl
        rw [h2, lintegral_indicator_const (measurable_markPoint 𝓕 ω hC),
          Measure.restrict_apply (measurable_markPoint 𝓕 ω hC)]
      obtain ⟨h3, h4⟩ := h.count_predictable t hK hKν hC
      simp only [h1]
      refine ⟨?_, ?_⟩
      · obtain ⟨g, hg, hge⟩ := h3
        exact ⟨fun ω ↦ c * g ω, (hg.measurable.const_mul c).stronglyMeasurable,
          hge.mono fun ω hω ↦ congrArg (c * ·) hω⟩
      · rw [lintegral_const_mul'' _ (h3.mono (𝓕.le t)).aemeasurable, h4,
          lintegral_const_mul'' _ ?_]
        exact (measurable_measure_prodMk_left ((measurable_markPoint_uncurry
          (prod_predictable_le 𝓕 _ hC)).inter
          (measurable_snd (measurableSet_Ioc.prod hK)))).aemeasurable
    · rintro G₁ G₂ - hG₁ hG₂ ⟨h1, h2⟩ ⟨h3, h4⟩
      have h5 (μ : Measure (ℝ × E)) (ω : Ω) :
          ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, (G₁ + G₂) (markPoint ω z) ∂μ =
            ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G₁ (markPoint ω z) ∂μ +
              ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, G₂ (markPoint ω z) ∂μ :=
        lintegral_add_left (hGm hG₁ ω) _
      simp only [h5]
      refine ⟨h1.add h3, ?_⟩
      rw [lintegral_add_left' (h1.mono (𝓕.le t)).aemeasurable, h2, h4,
        lintegral_add_left (hrefm hG₁ K)]
    · intro g hg hmono ih
      have h5 (μ : Measure (ℝ × E)) (ω : Ω) :
          ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, (⨆ n, g n (markPoint ω z)) ∂μ =
            ⨆ n, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, g n (markPoint ω z) ∂μ :=
        lintegral_iSup (fun n ↦ hGm (hg n) ω) fun i j hij z ↦ hmono hij _
      have h6 (μ : Measure (ℝ × E)) (ω : Ω) :
          Monotone fun n ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ K, g n (markPoint ω z) ∂μ :=
        fun i j hij ↦ lintegral_mono fun z ↦ hmono hij _
      simp only [h5]
      refine ⟨?_, ?_⟩
      · choose f hf hfe using fun n ↦ (ih n).1
        have hfm : Measurable[𝓕 t] fun ω ↦ ⨆ n, f n ω :=
          Measurable.iSup (mδ := 𝓕 t) fun n ↦ (hf n).measurable
        refine ⟨fun ω ↦ ⨆ n, f n ω, hfm.stronglyMeasurable, ?_⟩
        filter_upwards [ae_all_iff.2 hfe] with ω hω
        exact iSup_congr hω
      · rw [lintegral_iSup' (fun n ↦ ((ih n).1.mono (𝓕.le t)).aemeasurable)
          (ae_of_all _ fun ω ↦ h6 _ ω), lintegral_iSup (fun n ↦ hrefm (hg n) K)
          fun i j hij ω ↦ h6 _ ω hij]
        exact iSup_congr fun n ↦ (ih n).2
  have hU : Ioc (0 : ℝ) t ×ˢ (univ : Set E) = ⋃ n, Ioc (0 : ℝ) t ×ˢ spanningSets ν n := by
    rw [← prod_iUnion, iUnion_spanningSets]
  have hd : Monotone fun n ↦ Ioc (0 : ℝ) t ×ˢ spanningSets ν n :=
    fun i j hij ↦ prod_mono le_rfl (monotone_spanningSets ν hij)
  have h7 (μ : Measure (ℝ × E)) (ω : Ω) :
      ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, G (markPoint ω z) ∂μ =
        ⨆ n, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ spanningSets ν n, G (markPoint ω z) ∂μ := by
    rw [hU, setLIntegral_iUnion_of_directed _ hd.directed_le]
  have h8 (μ : Measure (ℝ × E)) (ω : Ω) :
      Monotone fun n ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ spanningSets ν n, G (markPoint ω z) ∂μ :=
    fun i j hij ↦ lintegral_mono_set (hd hij)
  have h9 (n : ℕ) := key (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top ν n).ne
  simp only [h7]
  refine ⟨?_, ?_⟩
  · choose f hf hfe using fun n ↦ (h9 n).1
    have hfm : Measurable[𝓕 t] fun ω ↦ ⨆ n, f n ω :=
      Measurable.iSup (mδ := 𝓕 t) fun n ↦ (hf n).measurable
    refine ⟨fun ω ↦ ⨆ n, f n ω, hfm.stronglyMeasurable, ?_⟩
    filter_upwards [ae_all_iff.2 hfe] with ω hω
    exact iSup_congr hω
  · rw [lintegral_iSup' (fun n ↦ ((h9 n).1.mono (𝓕.le t)).aemeasurable)
      (ae_of_all _ fun ω ↦ h8 _ ω), lintegral_iSup (fun n ↦ hrefm hG _)
      fun i j hij ω ↦ h8 _ ω hij]
    exact iSup_congr fun n ↦ (h9 n).2

/-- **Independent information may be added to the filtration.** Let `P` be a finite measure. If `m`
has the intensity `dt ⊗ ν` for `𝓕` and the filtration `𝓖` is independent of `𝓕`, then `m` has this
intensity for `𝓕 ⊔ 𝓖`. -/
theorem sup [IsFiniteMeasure P] (h : HasJumpIntensity 𝓕 P m ν)
    {𝓖 : Filtration ℝ≥0 mΩ} (hind : Indep (⨆ t, 𝓕 t) (⨆ t, 𝓖 t) P) :
    HasJumpIntensity (𝓕 ⊔ 𝓖) P m ν where
  measurable_count s t hst B hB hν :=
    (h.measurable_count hst hB hν).mono (show 𝓕 t ≤ 𝓕 t ⊔ 𝓖 t from le_sup_left) le_rfl
  setLIntegral_count s t hst A hA B hB hν := by
    set X : Ω → ℝ≥0∞ := fun ω ↦ m ω (Ioc (s : ℝ) t ×ˢ B)
    set c : ℝ≥0∞ := ENNReal.ofReal (t - s) * ν B
    have hX : Measurable[𝓕 t] X := h.measurable_count hst hB hν
    let C : Set (Set Ω) := {S | ∃ u v, MeasurableSet[𝓕 s] u ∧ MeasurableSet[𝓖 s] v ∧ S = u ∩ v}
    have hC : 𝓕 s ⊔ 𝓖 s = MeasurableSpace.generateFrom C := by
      refine le_antisymm (sup_le (fun u hu ↦ ?_) fun v hv ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨u, univ, hu, .univ, by simp⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, v, .univ, hv, by simp⟩
      · rintro _ ⟨u, v, hu, hv, rfl⟩
        exact (le_sup_left (b := 𝓖 s) _ hu).inter (le_sup_right (a := 𝓕 s) _ hv)
    have hCπ : IsPiSystem C := by
      rintro _ ⟨u, v, hu, hv, rfl⟩ _ ⟨u', v', hu', hv', rfl⟩ -
      exact ⟨u ∩ u', v ∩ v', hu.inter hu', hv.inter hv', inter_inter_inter_comm u v u' v'⟩
    have key : ∀ S ∈ C, (c • P) S = P.withDensity X S := by
      rintro _ ⟨u, v, hu, hv, rfl⟩
      have h1 := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (iSup_le 𝓕.le) (iSup_le 𝓖.le) hind
        ((hX.indicator (𝓕.mono hst _ hu)).mono (le_iSup (fun t ↦ 𝓕 t) t) le_rfl)
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator (le_iSup (fun t ↦ 𝓖 t) s _ hv))
      have h2 := (Indep_iff _ _ _).1 hind u v (le_iSup (fun t ↦ 𝓕 t) s _ hu)
        (le_iSup (fun t ↦ 𝓖 t) s _ hv)
      rw [lintegral_indicator (𝓕.le s _ hu), h.setLIntegral_count hst hu hB hν,
        lintegral_indicator (𝓖.le s _ hv), setLIntegral_one, mul_assoc, ← h2] at h1
      rw [withDensity_apply _ ((𝓕.le s _ hu).inter (𝓖.le s _ hv)), smul_apply, smul_eq_mul,
        ← h1, ← lintegral_indicator ((𝓕.le s _ hu).inter (𝓖.le s _ hv))]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h3 : ω ∈ u <;> by_cases h4 : ω ∈ v <;> simp [h3, h4]
    have : IsFiniteMeasure (c • P) := Measure.smul_finite P (by finiteness)
    have h5 := ext_on_measurableSpace_of_generate_finite mΩ C key
      (sup_le (𝓕.le s) (𝓖.le s)) hC hCπ
      (key _ ⟨univ, univ, .univ, .univ, by simp⟩) hA
    rw [withDensity_apply _ (sup_le (𝓕.le s) (𝓖.le s) _ hA)] at h5
    exact h5.symm

/-- The null sets of a probability measure may be added to the filtration. -/
theorem nullAugmentation [IsProbabilityMeasure P] (h : HasJumpIntensity 𝓕 P m ν) :
    HasJumpIntensity (ItoLocalMartingale.nullAugmentation 𝓕 P) P m ν := by
  refine h.sup ?_
  have h1 := indep_sup_nullsAlg (μ := P) (indep_bot_right (⨆ t, 𝓕 t))
  rw [bot_sup_eq] at h1
  exact indep_of_indep_of_le_right h1 (iSup_le fun _ ↦ le_rfl)

end HasJumpIntensity

/-! ### Compensated integrals as processes -/

/-- The **compensated integral** `∫_{(0, t] × E} G d(m - dt ⊗ ν)`: the integral of `G` against `m`
less the integral against `dt ⊗ ν`. -/
noncomputable def compensatedMarkIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Ω → Measure (ℝ × E)) (ν : Measure E) (G : (ℝ≥0 × Ω) × E → F) (t : ℝ≥0) (ω : Ω) : F :=
  markIntegral m G t ω - markIntegral (fun _ ↦ referenceIntensity ν) G t ω

section Paths

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (ℝ≥0 × Ω) × E → F} {ω : Ω}

@[simp]
theorem compensatedMarkIntegral_zero_time : compensatedMarkIntegral m ν G 0 ω = 0 := by
  simp [compensatedMarkIntegral]

/-- **The compensator is continuous**: `∫_{(0, t]} ∫ G(s, ω, x) ν(dx) ds` depends continuously
on `t` where it exists. -/
theorem IsMarkIntegrable.continuous
    (h : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    Continuous (markIntegral (fun _ ↦ referenceIntensity ν) G · ω) := by
  refine continuous_iff_continuousAt.2 fun t ↦ continuousAt_iff_continuous_left'_right'.2
    ⟨?_, h.isCadlag.isRightContinuous t⟩
  have h1 : (Ioo (0 : ℝ) t ×ˢ univ : Set (ℝ × E)) =ᵐ[referenceIntensity ν]
      Ioc (0 : ℝ) t ×ˢ univ := Measure.set_prod_ae_eq (Ioo_ae_eq_Ioc' (by simp)) .rfl
  have h2 := h.tendsto_nhdsLT t
  rwa [setIntegral_congr_set h1] at h2

/-- A compensated integral has càdlàg paths where both integrals exist. -/
theorem IsMarkIntegrable.isCadlag_compensated (h : IsMarkIntegrable m G ω)
    (h' : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    IsCadlag (compensatedMarkIntegral m ν G · ω) :=
  h.isCadlag.sub h'.continuous.isCadlag

end Paths

/-! ### Integrals stopped at a time -/

section Stopping

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (ℝ≥0 × Ω) × E → F}

/-- Stopping an integral at `τ` cuts the integrand at `τ`. -/
theorem stoppedProcess_markIntegral (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (markIntegral m G) τ t ω =
      markIntegral m ((stochIoc 0 τ ×ˢ univ).indicator G) t ω := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ ω) :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  have h1 : Ioc (0 : ℝ) u ×ˢ (univ : Set E) = Ioc (0 : ℝ) t ×ˢ univ ∩ Iic (u : ℝ) ×ˢ univ := by
    have hut : u ≤ t := WithTop.coe_le_coe.1 (hu.trans_le (min_le_left _ _))
    rw [prod_inter_prod, univ_inter, Ioc_inter_Iic, min_eq_right (NNReal.coe_le_coe.2 hut)]
  rw [stoppedProcess, ← hu]
  change ∫ z in Ioc (0 : ℝ) u ×ˢ univ, G (markPoint ω z) ∂m ω = _
  rw [h1, ← setIntegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun z hz ↦ ?_
  have h4 : ((z.1.toNNReal : ℝ≥0) : ℝ) = z.1 := Real.coe_toNNReal _ hz.1.1.le
  have h5 : z.1 ≤ u ↔ (z.1.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
    have h6 : z.1.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, h4]
      exact hz.1.2
    have h7 : z.1 ≤ u ↔ z.1.toNNReal ≤ u := by rw [← NNReal.coe_le_coe, h4]
    rw [h7, ← WithTop.coe_le_coe, hu, le_min_iff]
    exact and_iff_right (WithTop.coe_le_coe.2 h6)
  by_cases h6 : z.1 ≤ u
  · rw [indicator_of_mem, indicator_of_mem]
    · exact ⟨mem_stochIoc_zero.2 ⟨Real.toNNReal_pos.2 hz.1.1, h5.1 h6⟩, trivial⟩
    · exact ⟨h6, trivial⟩
  · rw [indicator_of_notMem, indicator_of_notMem]
    · exact fun h ↦ h6 (h5.2 (mem_stochIoc_zero.1 h.1).2)
    · exact fun h ↦ h6 h.1

end Stopping

/-! ### The compensated integral is a martingale -/

/-- In each scenario a predictable field of marks is a measurable function of the time and the
mark. -/
theorem measurable_comp_markPoint {G : (ℝ≥0 × Ω) × E → ℝ}
    (hG : Measurable[𝓕.predictable.prod mE] G) (ω : Ω) : Measurable fun z ↦ G (markPoint ω z) :=
  hG.comp (measurable_markPoint 𝓕 ω)

namespace HasJumpIntensity

variable {G : (ℝ≥0 × Ω) × E → ℝ}

/-- For a finite measure `P`, a `σ`-finite `ν` and a complete filtration the integrals of
predictable fields of marks are adapted. -/
theorem stronglyAdapted_markIntegral [IsFiniteMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]
    (h : HasJumpIntensity 𝓕 P m ν) (hG : Measurable[𝓕.predictable.prod mE] G) :
    StronglyAdapted 𝓕 (markIntegral m G) := by
  intro t
  have hae {f : Ω → ℝ≥0∞} (hf : AEStronglyMeasurable[𝓕 t] f P) : Measurable[𝓕 t] f := by
    obtain ⟨g, hg, hfg⟩ := hf
    intro S hS
    exact Filtration.IsComplete.measurableSet_of_ae_eq (hg.measurable hS)
      (hfg.mono fun ω hω ↦ by simp only [hω, Set.preimage, mem_ofPred_eq])
  have h1 {g : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hg : Measurable[𝓕.predictable.prod mE] g) :
      Measurable[𝓕 t] fun ω ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, g (markPoint ω z) ∂m ω :=
    hae (h.aestronglyMeasurable_lintegral_and_eq t hg).1
  have hp := h1 (ENNReal.measurable_ofReal.comp hG)
  have hn := h1 (ENNReal.measurable_ofReal.comp hG.neg)
  have he := h1 (continuous_eNorm.measurable.comp hG)
  have h2 : markIntegral m G t =
      {ω | ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖G (markPoint ω z)‖ₑ ∂m ω < ∞}.indicator fun ω ↦
        (∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ENNReal.ofReal (G (markPoint ω z)) ∂m ω).toReal -
          (∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ENNReal.ofReal (-G (markPoint ω z)) ∂m ω).toReal := by
    ext ω
    have hm := (measurable_comp_markPoint hG ω).aestronglyMeasurable
      (μ := (m ω).restrict (Ioc (0 : ℝ) t ×ˢ univ))
    by_cases hω : ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖G (markPoint ω z)‖ₑ ∂m ω < ∞
    · rw [indicator_of_mem, markIntegral,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hm, hω⟩]
      exact hω
    · rw [indicator_of_notMem, markIntegral, integral_undef fun hi ↦ hω hi.2]
      exact hω
  rw [h2]
  exact (Measurable.indicator (hp.ennreal_toReal.sub hn.ennreal_toReal)
    (measurableSet_lt he measurable_const)).stronglyMeasurable

/-- **Means of integrals against a random measure.** Let `P` be a finite measure, `ν` `σ`-finite and
`G` predictable. If the mean of `∫_{(0, t]} ∫ |G| dν ds` is finite, then almost surely `G` is
integrable over `(0, t] × E` against `m` and against `dt ⊗ ν`, the two integrals are integrable, and
they have the same mean. -/
theorem integrable_and_integral_eq [IsFiniteMeasure P] [SigmaFinite ν]
    (h : HasJumpIntensity 𝓕 P m ν) (hG : Measurable[𝓕.predictable.prod mE] G) {t : ℝ≥0}
    (hGi : ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖G (markPoint ω z)‖ₑ ∂referenceIntensity ν ∂P ≠ ∞) :
    (∀ᵐ ω ∂P, IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) (m ω)) ∧
      Integrable (markIntegral m G t) P ∧
        ∫ ω, markIntegral m G t ω ∂P =
          ∫ ω, markIntegral (fun _ ↦ referenceIntensity ν) G t ω ∂P := by
  have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
  let Ip (μ : Measure (ℝ × E)) (ω : Ω) : ℝ≥0∞ :=
    ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ENNReal.ofReal (G (markPoint ω z)) ∂μ
  let In (μ : Measure (ℝ × E)) (ω : Ω) : ℝ≥0∞ :=
    ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ENNReal.ofReal (-G (markPoint ω z)) ∂μ
  have key {m' : Ω → Measure (ℝ × E)} (h' : HasJumpIntensity 𝓕 P m' ν) :
      (∀ᵐ ω ∂P, IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) (m' ω)) ∧
        Integrable (markIntegral m' G t) P ∧ ∫ ω, markIntegral m' G t ω ∂P =
          (∫⁻ ω, Ip (referenceIntensity ν) ω ∂P).toReal -
            (∫⁻ ω, In (referenceIntensity ν) ω ∂P).toReal := by
    have hE := h'.aestronglyMeasurable_lintegral_and_eq t (continuous_eNorm.measurable.comp hG)
    have hP := h'.aestronglyMeasurable_lintegral_and_eq t (ENNReal.measurable_ofReal.comp hG)
    have hN := h'.aestronglyMeasurable_lintegral_and_eq t (ENNReal.measurable_ofReal.comp hG.neg)
    simp only [Function.comp_apply, Pi.neg_apply] at hE hP hN
    have hEi := hE.2.trans_ne hGi
    have hae : ∀ᵐ ω ∂P,
        IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) (m' ω) := by
      filter_upwards [ae_lt_top' (hE.1.mono (𝓕.le t)).aemeasurable hEi] with ω hω
      exact ⟨(measurable_comp_markPoint hG ω).aestronglyMeasurable, hω⟩
    have hPi : ∫⁻ ω, Ip (m' ω) ω ∂P ≠ ∞ := ne_top_of_le_ne_top hEi <|
      lintegral_mono fun ω ↦ lintegral_mono fun z ↦ Real.ofReal_le_eNorm _
    have hNi : ∫⁻ ω, In (m' ω) ω ∂P ≠ ∞ := ne_top_of_le_ne_top hEi <|
      lintegral_mono fun ω ↦ lintegral_mono fun z ↦
        (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _)
    have hPm : AEMeasurable (fun ω ↦ Ip (m' ω) ω) P := (hP.1.mono (𝓕.le t)).aemeasurable
    have hNm : AEMeasurable (fun ω ↦ In (m' ω) ω) P := (hN.1.mono (𝓕.le t)).aemeasurable
    have he : markIntegral m' G t =ᵐ[P] fun ω ↦ (Ip (m' ω) ω).toReal - (In (m' ω) ω).toReal := by
      filter_upwards [hae] with ω hω
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
    have h1 := integrable_toReal_of_lintegral_ne_top hPm hPi
    have h2 := integrable_toReal_of_lintegral_ne_top hNm hNi
    refine ⟨hae, (h1.sub h2).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_sub h1 h2,
      integral_toReal hPm (ae_lt_top' hPm hPi), integral_toReal hNm (ae_lt_top' hNm hNi)]
    exact congrArg₂ (fun a b ↦ a.toReal - b.toReal) hP.2 hN.2
  exact ⟨(key h).1, (key h).2.1, (key h).2.2.trans (key href).2.2.symm⟩

/-- **The compensated integral is a martingale** if `G` is predictable and the mean of
`∫_{(0, t]} ∫ |G| dν ds` is finite for every `t`. Here `P` is a finite measure, `ν` is `σ`-finite
and the filtration is complete. For the deterministic field `G = u(x)` and compound Poisson jumps
this is the jump part of `JumpDiffusionDrivers.martingale_sub_mean`, which holds for filtrations
that are not complete. -/
theorem martingale_compensatedMarkIntegral [IsFiniteMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]
    (h : HasJumpIntensity 𝓕 P m ν) (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGi : ∀ t : ℝ≥0,
      ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖G (markPoint ω z)‖ₑ ∂referenceIntensity ν ∂P ≠ ∞) :
    Martingale (compensatedMarkIntegral m ν G) 𝓕 P := by
  have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
  refine martingale_iff_setIntegral_eq.2 ⟨fun t ↦ (h.stronglyAdapted_markIntegral hG t).sub
    (href.stronglyAdapted_markIntegral hG t), fun t ↦ (h.integrable_and_integral_eq hG
      (hGi t)).2.1.sub (href.integrable_and_integral_eq hG (hGi t)).2.1, fun s t hst A hA ↦ ?_⟩
  have hD : MeasurableSet[𝓕.predictable.prod mE] ((Ioi s ×ˢ A) ×ˢ (univ : Set E)) :=
    @MeasurableSet.prod _ _ 𝓕.predictable mE _ _ (measurableSet_predictable_Ioi_prod hA)
      MeasurableSet.univ
  have hG' : Measurable[𝓕.predictable.prod mE] (((Ioi s ×ˢ A) ×ˢ (univ : Set E)).indicator G) :=
    Measurable.indicator hG hD
  have hGi' : ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖((Ioi s ×ˢ A) ×ˢ (univ : Set E)).indicator G
      (markPoint ω z)‖ₑ ∂referenceIntensity ν ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (hGi t) (lintegral_mono fun ω ↦ lintegral_mono fun z ↦
      eNorm_indicator_le_eNorm_self _ _)
  have key {m' : Ω → Measure (ℝ × E)} (h' : HasJumpIntensity 𝓕 P m' ν) :
      ∫ ω, markIntegral m' (((Ioi s ×ˢ A) ×ˢ (univ : Set E)).indicator G) t ω ∂P =
        ∫ ω in A, markIntegral m' G t ω ∂P - ∫ ω in A, markIntegral m' G s ω ∂P := by
    obtain ⟨h1, h2, -⟩ := h'.integrable_and_integral_eq hG (hGi t)
    rw [← integral_sub h2.integrableOn
      (h'.integrable_and_integral_eq hG (hGi s)).2.1.integrableOn,
      ← integral_indicator (𝓕.le s _ hA)]
    refine integral_congr_ae (h1.mono fun ω hω ↦ ?_)
    by_cases hA' : ω ∈ A
    · rw [indicator_of_mem hA', markIntegral_sub hst hω, markIntegral]
      have h3 : Ioc (s : ℝ) t ×ˢ (univ : Set E) = Ioc (0 : ℝ) t ×ˢ univ ∩ Ioi (s : ℝ) ×ˢ univ := by
        rw [prod_inter_prod, univ_inter]
        congr 1
        ext x
        simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
        exact ⟨fun h ↦ ⟨⟨s.2.trans_lt h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
      rw [h3, ← setIntegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
      refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun z hz ↦ ?_
      have h4 : ((z.1.toNNReal : ℝ≥0) : ℝ) = z.1 := Real.coe_toNNReal _ hz.1.1.le
      have h5 : s < z.1.toNNReal ↔ (s : ℝ) < z.1 := by rw [← NNReal.coe_lt_coe, h4]
      by_cases h6 : (s : ℝ) < z.1
      · rw [indicator_of_mem, indicator_of_mem]
        · exact ⟨h6, trivial⟩
        · exact ⟨⟨h5.2 h6, hA'⟩, trivial⟩
      · rw [indicator_of_notMem, indicator_of_notMem]
        · exact fun h ↦ h6 h.1
        · exact fun h ↦ h6 (h5.1 h.1.1)
    · rw [indicator_of_notMem hA']
      refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ indicator_of_notMem ?_ _)
      exact fun h ↦ hA' h.1.2
  have h7 := key h
  rw [(h.integrable_and_integral_eq hG' hGi').2.2, key href] at h7
  have hi {m' : Ω → Measure (ℝ × E)} (h' : HasJumpIntensity 𝓕 P m' ν) (u : ℝ≥0) :
      IntegrableOn (markIntegral m' G u) A P :=
    (h'.integrable_and_integral_eq hG (hGi u)).2.1.integrableOn
  simp only [compensatedMarkIntegral]
  rw [integral_sub (hi h s) (hi href s), integral_sub (hi h t) (hi href t)]
  linarith

/-- Stopping times up to which the integral of `|G|` against the intensity is bounded. -/
private theorem exists_isLocalizingSequence [IsFiniteMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]
    (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGi : ∀ ω, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ (n : ℕ) (t : ℝ≥0) (ω : Ω),
      ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ,
        ‖(stochIoc 0 (τ n) ×ˢ univ).indicator G (markPoint ω z)‖ₑ ∂referenceIntensity ν ≤ n := by
  let a : ℝ≥0 → Ω → ℝ := markIntegral (fun _ ↦ referenceIntensity ν) fun p ↦ ‖G p‖
  have hai (ω : Ω) : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ ‖G p‖) ω :=
    fun t ↦ (hGi ω t).norm
  have hac (ω : Ω) : Continuous (a · ω) := (hai ω).continuous
  have haa : StronglyAdapted 𝓕 a := (hasJumpIntensity_referenceIntensity 𝓕
    P).stronglyAdapted_markIntegral (continuous_norm.measurable.comp hG)
  refine ⟨fun n ↦ hittingAfter a {x | n ≤ ‖x‖} ⊥,
    haa.isLocalizingSequence_hittingAfter_norm hac ⊥ P, fun n t ω ↦ ?_⟩
  set τ := hittingAfter a {x | (n : ℝ) ≤ ‖x‖} ⊥
  have hτ : IsStoppingTime 𝓕 τ := haa.isStoppingTime_hittingAfter_norm hac n ⊥
  have hD : MeasurableSet[𝓕.predictable.prod mE] (stochIoc 0 τ ×ˢ (univ : Set E)) :=
    @MeasurableSet.prod _ _ 𝓕.predictable mE _ _ (measurableSet_stochIoc_zero hτ)
      MeasurableSet.univ
  have h1 : IntegrableOn (fun z ↦ (stochIoc 0 τ ×ˢ univ).indicator G (markPoint ω z))
      (Ioc (0 : ℝ) t ×ˢ univ) (referenceIntensity ν) :=
    Integrable.indicator (hGi ω t) (measurable_markPoint 𝓕 ω hD)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm h1]
  have h2 : ∫ z in Ioc (0 : ℝ) t ×ˢ univ, ‖(stochIoc 0 τ ×ˢ univ).indicator G (markPoint ω z)‖
      ∂referenceIntensity ν = stoppedProcess a τ t ω := by
    rw [stoppedProcess_markIntegral, markIntegral]
    simp only [norm_indicator_eq_indicator_norm]
  have h3 : ‖stoppedProcess a τ t ω‖ ≤ n := by
    have h := norm_stoppedIndicator_hittingAfter_le hac n.cast_nonneg t ω
    dsimp only at h
    rw [stoppedProcess_indicator_comm] at h
    by_cases hω : ω ∈ {ω | ⊥ < τ ω}
    · rwa [indicator_of_mem hω] at h
    · have h4 : τ ω = ⊥ := le_bot_iff.1 (not_lt.1 hω)
      have h5 : stoppedProcess a τ t ω = a 0 ω := by
        rw [stoppedProcess, h4, min_eq_right bot_le]
        rfl
      have h6 : a 0 ω = 0 := by simp [a]
      rw [h5, h6, norm_zero]
      exact n.cast_nonneg
  rw [h2]
  exact (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h3)).trans_eq (ENNReal.ofReal_natCast n)

/-- If `G` is integrable against the intensity in every scenario, it is almost surely integrable
against the random measure. -/
private theorem ae_isMarkIntegrable_of_forall [IsFiniteMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]
    (h : HasJumpIntensity 𝓕 P m ν) (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGi : ∀ ω, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    ∀ᵐ ω ∂P, IsMarkIntegrable m G ω := by
  obtain ⟨τ, hτ, hb⟩ := exists_isLocalizingSequence (P := P) hG hGi
  have hGn (n : ℕ) : Measurable[𝓕.predictable.prod mE]
      ((stochIoc 0 (τ n) ×ˢ (univ : Set E)).indicator G) :=
    Measurable.indicator hG (@MeasurableSet.prod _ _ 𝓕.predictable mE _ _
      (measurableSet_stochIoc_zero (hτ.isStoppingTime n)) MeasurableSet.univ)
  have h1 (n T : ℕ) := (h.integrable_and_integral_eq (hGn n) (t := T) (ne_top_of_le_ne_top
    (by finiteness : (n : ℝ≥0∞) * P univ ≠ ∞)
    ((lintegral_mono (hb n T)).trans_eq (lintegral_const _)))).1
  filter_upwards [ae_all_iff.2 fun n ↦ ae_all_iff.2 (h1 n), hτ.tendsto_top] with ω hω hlim t
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  obtain ⟨T, hT⟩ := exists_nat_ge t
  refine ((hω n T).mono_set (prod_mono (Ioc_subset_Ioc_right (by exact_mod_cast hT))
    le_rfl)).congr_fun (fun z hz ↦ ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
  have h2 : (z.1.toNNReal : WithTop ℝ≥0) ≤ τ n ω :=
    (WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hz.1.2)).trans hn.le
  exact indicator_of_mem (show markPoint ω z ∈ stochIoc 0 (τ n) ×ˢ univ from
    ⟨mem_stochIoc_zero.2 ⟨Real.toNNReal_pos.2 hz.1.1, h2⟩, trivial⟩) _

/-- **The compensated integral is a local martingale** as soon as `∫_{(0, t]} ∫ |G| dν ds` is
almost surely finite for every `t`, for a predictable `G`, a finite measure `P`, a `σ`-finite `ν`
and a complete filtration. Then `G` is almost surely integrable against the random measure, and the
compensated integral agrees with a local martingale which has càdlàg paths in every scenario. -/
theorem exists_isLocalMartingale_compensatedMarkIntegral [IsFiniteMeasure P] [SigmaFinite ν]
    [𝓕.IsComplete P] (h : HasJumpIntensity 𝓕 P m ν) (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGi : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    (∀ᵐ ω ∂P, IsMarkIntegrable m G ω) ∧ ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧
      StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧
        ∀ᵐ ω ∂P, ∀ t, compensatedMarkIntegral m ν G t ω = M t ω := by
  have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
  -- the field `G` on an event of full measure
  have hcut {S : Set Ω} (hS : ∀ᵐ ω ∂P, ω ∈ S) : Measurable[𝓕.predictable.prod mE]
      (((univ ×ˢ S) ×ˢ (univ : Set E)).indicator G) :=
    Measurable.indicator hG (@MeasurableSet.prod _ _ 𝓕.predictable mE _ _
      (measurableSet_predictable_univ_prod
        (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) hS ⊥).of_compl) MeasurableSet.univ)
  have hmem {S : Set Ω} {ω : Ω} (hω : ω ∈ S) (z : ℝ × E) :
      ((univ ×ˢ S) ×ˢ (univ : Set E)).indicator G (markPoint ω z) = G (markPoint ω z) :=
    indicator_of_mem (show markPoint ω z ∈ (univ ×ˢ S) ×ˢ univ from ⟨⟨trivial, hω⟩, trivial⟩) _
  have hnot {S : Set Ω} {ω : Ω} (hω : ω ∉ S) (z : ℝ × E) :
      ((univ ×ˢ S) ×ˢ (univ : Set E)).indicator G (markPoint ω z) = 0 :=
    indicator_of_notMem (fun h : markPoint ω z ∈ (univ ×ˢ S) ×ˢ univ ↦ hω h.1.2) _
  have hint {S : Set Ω} {m' : Ω → Measure (ℝ × E)} (hS : ∀ ω ∈ S, IsMarkIntegrable m' G ω)
      (ω : Ω) : IsMarkIntegrable m' (((univ ×ˢ S) ×ˢ (univ : Set E)).indicator G) ω := fun t ↦ by
    by_cases hω : ω ∈ S
    · simpa only [hmem hω] using hS ω hω t
    · simp only [hnot hω]
      exact integrableOn_zero
  have h1 : ∀ᵐ ω ∂P, IsMarkIntegrable m G ω := by
    let S : Set Ω := {ω | IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω}
    filter_upwards [hGi, h.ae_isMarkIntegrable_of_forall (hcut (S := S) hGi)
      (hint (S := S) fun ω hω ↦ hω)] with ω hω h2 t
    simpa only [hmem (S := S) hω] using h2 t
  refine ⟨h1, ?_⟩
  set S : Set Ω :=
    {ω | IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω ∧ IsMarkIntegrable m G ω}
  have hS : ∀ᵐ ω ∂P, ω ∈ S := hGi.and h1
  set H := ((univ ×ˢ S) ×ˢ (univ : Set E)).indicator G
  have hH : Measurable[𝓕.predictable.prod mE] H := hcut hS
  have hHi (ω : Ω) : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) H ω :=
    hint (S := S) (fun ω hω ↦ hω.1) ω
  have hHm (ω : Ω) : IsMarkIntegrable m H ω := hint (S := S) (fun ω hω ↦ hω.2) ω
  have hc (ω : Ω) : IsCadlag (compensatedMarkIntegral m ν H · ω) :=
    (hHm ω).isCadlag_compensated (hHi ω)
  refine ⟨compensatedMarkIntegral m ν H, ?_, fun t ↦ (h.stronglyAdapted_markIntegral hH t).sub
    (href.stronglyAdapted_markIntegral hH t), hc, hS.mono fun ω hω t ↦ ?_⟩
  · obtain ⟨τ, hτ, hb⟩ := exists_isLocalizingSequence (P := P) hH hHi
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    have h3 : stoppedProcess (compensatedMarkIntegral m ν H) (τ n) =
        compensatedMarkIntegral m ν ((stochIoc 0 (τ n) ×ˢ (univ : Set E)).indicator H) := by
      ext t ω
      exact congrArg₂ (· - ·) (stoppedProcess_markIntegral (τ n) t ω)
        (stoppedProcess_markIntegral (m := fun _ ↦ referenceIntensity ν) (τ n) t ω)
    rw [stoppedProcess_indicator_of_zero fun _ ↦ compensatedMarkIntegral_zero_time]
    refine ⟨?_, fun ω ↦ (hc ω).stoppedProcess _⟩
    rw [h3]
    refine h.martingale_compensatedMarkIntegral (Measurable.indicator hH
      (@MeasurableSet.prod _ _ 𝓕.predictable mE _ _
        (measurableSet_stochIoc_zero (hτ.isStoppingTime n)) MeasurableSet.univ)) fun t ↦ ?_
    exact ne_top_of_le_ne_top (by finiteness : (n : ℝ≥0∞) * P univ ≠ ∞)
      ((lintegral_mono (hb n t)).trans_eq (lintegral_const _))
  · simp only [compensatedMarkIntegral, markIntegral, H, hmem hω]

end HasJumpIntensity

end MathFinLib
