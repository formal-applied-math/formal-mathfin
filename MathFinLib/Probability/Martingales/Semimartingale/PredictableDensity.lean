/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.ProgressiveDensity

/-!
# Predictable densities along paths

Let `A` be a predictable process of finite variation and `B` a predictable increasing process, both
càdlàg. Suppose that along almost every path `dA` is absolutely continuous with respect to `dB`.
Each path then has a density, but a family of densities chosen path by path need not be measurable.
**There is a predictable process `H` with `dA = H dB`** along almost every path, and then
`|dA| = |H| dB` (`IsCadlagFiniteVariation.absolutelyContinuous_iff_exists_density`).

The bounded case comes first: if `dU ≤ c dV` for predictable increasing processes, then `dU = K dV`
with a predictable `K` in `[0, c]` (`IsCadlagIncreasing.exists_density_of_le`). `K` is the
Radon-Nikodym density of the Doléans measures of `U` and `V` on the predictable sets. The process
`∫ K dV` has the same Doléans measure as `U`, so both are compensators of `U` and agree. In the
general case `A` and `B` have bounded densities with respect to `|A| + B`, and `H` is their
quotient.

In finance `A` is the drift of a price and `B` the quadratic variation of its martingale part. The
density `H` is then the market price of risk per unit of variance.

## Main results

* `IsCadlagIncreasing.exists_density_of_le`: a bounded predictable density.
* `IsCadlagFiniteVariation.absolutelyContinuous_iff_exists_density`: absolute continuity path by
  path is the same as a predictable density.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I
* [Dellacherie and Meyer, *Probabilities and Potential B*][DellacherieMeyer1982], chapter VI

## Tags

predictable process, finite variation, Radon-Nikodym derivative, Doléans measure, compensator,
MSC 60G07, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B U V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

namespace IsCadlagIncreasing

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- `exists_density_of_le` for an integrable `V T`. -/
private theorem exists_density_of_le_of_integrable (hU : IsCadlagIncreasing 𝓕 U)
    (hV : IsCadlagIncreasing 𝓕 V) (hUp : IsStronglyPredictable 𝓕 U)
    (hVp : IsStronglyPredictable 𝓕 V) {c : ℝ≥0}
    (h : ∀ᵐ ω ∂P, hU.pathMeasure T ω ≤ c • hV.pathMeasure T ω) (hi : Integrable (V T) P) :
    ∃ K : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] K ∧ (∀ z, 0 ≤ K z ∧ K z ≤ c) ∧
      ∀ᵐ ω ∂P, hU.pathMeasure T ω
        = (hV.pathMeasure T ω).withDensity fun s ↦ ENNReal.ofReal (K (s, ω)) := by
  have hU' := hU.min_const T fun t ↦ (hU.adapted _).mono (𝓕.mono (min_le_left t T))
  have hV' := hV.min_const T fun t ↦ (hV.adapted _).mono (𝓕.mono (min_le_left t T))
  have hUp' : IsStronglyPredictable 𝓕 fun t ↦ U (min t T) :=
    stoppedProcess_coe_const U T ▸ hUp.stoppedProcess (isStoppingTime_const 𝓕 T)
  have hVp' : IsStronglyPredictable 𝓕 fun t ↦ V (min t T) :=
    stoppedProcess_coe_const V T ▸ hVp.stoppedProcess (isStoppingTime_const 𝓕 T)
  have eU (ω : Ω) : hU'.pathMeasure T ω = hU.pathMeasure T ω :=
    hU'.pathMeasure_congr T hU fun s hs ↦ by simp only [min_eq_left hs]
  have eV (ω : Ω) : hV'.pathMeasure T ω = hV.pathMeasure T ω :=
    hV'.pathMeasure_congr T hV fun s hs ↦ by simp only [min_eq_left hs]
  have hfin := hV'.isFiniteMeasure_doleans (P := P) T (by simpa only [min_self] using hi)
  obtain ⟨K, hKm, hK, hKe⟩ := @exists_eq_withDensity_of_le_smul _ 𝓕.predictable
    (hU'.doleans T P) (hV'.doleans T P) hfin c (Measure.le_iff.2 fun S hS ↦ by
      rw [smul_apply, hU'.doleans_apply T hS, hV'.doleans_apply T hS, ENNReal.smul_def,
        smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono_ae (h.mono fun ω h ↦ ?_)
      rw [eU, eV]
      exact h _)
  have hKs : StronglyMeasurable[𝓕.predictable] K := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact hKm.stronglyMeasurable
  have hKa (z : ℝ≥0 × Ω) : |K z| ≤ c := by rw [abs_of_nonneg (hK z).1]; exact (hK z).2
  have hb (ω : Ω) : IsPathBounded K ω := fun _ ↦ ⟨c, fun _ _ ↦ hKa _⟩
  have hB := hV'.isCadlagIncreasing_pathIntegral hKs (fun z ↦ (hK z).1) hb
  have hBc (ω : Ω) (t : ℝ≥0) (ht : T ≤ t) : hV'.pathIntegral K t ω = hV'.pathIntegral K T ω := by
    rw [pathIntegral, pathIntegral, hV'.pathMeasure_eq_of_const (T := T)
      (fun s hs ↦ by simp only [min_eq_right hs, min_self]) ht]
  have h1 : IsCompensator 𝓕 P (fun t ↦ U (min t T)) (hV'.pathIntegral K) := by
    refine (isCompensator_iff_doleans_eq hU' hB
      (hV'.isStronglyPredictable_pathIntegral (P := P) hVp' hKs hKa)).2 fun t ↦ ?_
    refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
    rw [hU'.doleans_apply_of_const (T := T) (.of_forall fun ω t ht ↦ by
        simp only [min_eq_right ht, min_self]) t hS,
      hB.doleans_apply_of_const (.of_forall hBc) t hS, hKe,
      hV'.doleans_pathIntegral hB hKs (fun z ↦ (hK z).1) hb]
  have h2 : IsCompensator 𝓕 P (fun t ↦ U (min t T)) fun t ↦ U (min t T) :=
    (isCompensator_iff_doleans_eq hU' hU' hUp').2 fun _ ↦ rfl
  refine ⟨K, hKs, hK, (h2.ae_eq h1).mono fun ω h3 ↦ ?_⟩
  rw [← eU, ← eV, ← hV'.pathMeasure_pathIntegral hB hKs (fun z ↦ (hK z).1) (hb ω) T]
  exact hU'.pathMeasure_congr T hB fun s _ ↦ h3 s

/-- **A bounded predictable density.** Let the measure be finite and let the filtration be complete
and right-continuous. Let `U` and `V` be adapted, càdlàg, increasing from `0` and predictable with
`dU ≤ c dV` on `(0, T]`, almost surely. Then `dU = K dV` on `(0, T]`, almost surely, for a
predictable `K` with values in `[0, c]`. -/
theorem exists_density_of_le (hU : IsCadlagIncreasing 𝓕 U) (hV : IsCadlagIncreasing 𝓕 V)
    (hUp : IsStronglyPredictable 𝓕 U) (hVp : IsStronglyPredictable 𝓕 V) {c : ℝ≥0}
    (h : ∀ᵐ ω ∂P, hU.pathMeasure T ω ≤ c • hV.pathMeasure T ω) :
    ∃ K : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] K ∧ (∀ z, 0 ≤ K z ∧ K z ≤ c) ∧
      ∀ᵐ ω ∂P, hU.pathMeasure T ω
        = (hV.pathMeasure T ω).withDensity fun s ↦ ENNReal.ofReal (K (s, ω)) := by
  -- an equivalent finite measure for which `V T` is integrable
  have hm := (hV.measurable_mass T).inv
  set Q := P.withDensity fun ω ↦ (mass V T ω)⁻¹
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous' hm.aemeasurable
    (.of_forall fun ω ↦ ENNReal.inv_ne_zero.2 (mass_ne_top T ω))
  have hint : ∫⁻ ω, ENNReal.ofReal (V T ω) ∂Q < ∞ := by
    refine (lintegral_withDensity_eq_lintegral_mul _ hm
      (hV.measurable T).ennreal_ofReal).trans_lt ?_
    refine (lintegral_mono (g := fun _ ↦ 1) fun ω ↦ ?_).trans_lt (by simp)
    rw [Pi.mul_apply, Pi.inv_apply, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    refine ((lintegral_mono (g := fun _ ↦ 1) fun ω ↦ ?_).trans_lt (by simp)).ne
    exact ENNReal.inv_le_one.2 le_self_add)
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hPQ
  obtain ⟨K, hK, hK0, h1⟩ := exists_density_of_le_of_integrable (P := Q) hU hV hUp hVp
    (hQP.ae_le h) ⟨(hV.measurable T).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (hV.nonneg T))).2 hint⟩
  exact ⟨K, hK, hK0, hPQ.ae_le h1⟩

end IsCadlagIncreasing

namespace IsCadlagFiniteVariation

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- `exists_density` on one time interval. -/
private theorem exists_density_Iic (hA : IsCadlagFiniteVariation 𝓕 A)
    (hAp : IsStronglyPredictable 𝓕 A) (hB : IsCadlagIncreasing 𝓕 B)
    (hBp : IsStronglyPredictable 𝓕 B) (T : ℝ≥0)
    (h : ∀ᵐ ω ∂P, hA.variation.pathMeasure T ω ≪ hB.pathMeasure T ω) :
    ∃ H : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] H ∧ ∀ᵐ ω ∂P,
      (hB.pathMeasure T ω).withDensity (fun s ↦ ‖H (s, ω)‖ₑ) ≤ hA.variation.pathMeasure T ω ∧
        ∀ t ≤ T, A t ω = ∫ s, H (s, ω) ∂hB.pathMeasure t ω := by
  -- everything has a density with respect to `|A| + B`
  have hV := hA.variation.add hB
  have hAv := hA.isStronglyPredictable_variationProcess hAp
  have hVp : IsStronglyPredictable 𝓕 (variationProcess A 0 + B) := hAv.add hBp
  have e1 (ω : Ω) : hV.pathMeasure T ω = hA.variation.pathMeasure T ω + hB.pathMeasure T ω :=
    hA.variation.pathMeasure_add hB T ω
  have e2 (ω : Ω) : hA.variationAdd.pathMeasure T ω + hA.variationSub.pathMeasure T ω
      = (2 : ℝ≥0) • hA.variation.pathMeasure T ω := by
    rw [← hA.variationAdd.pathMeasure_add hA.variationSub, two_smul,
      ← hA.variation.pathMeasure_add hA.variation]
    refine IsCadlagIncreasing.pathMeasure_congr _ _ _ fun s _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hle (ω : Ω) : (2 : ℝ≥0) • hA.variation.pathMeasure T ω ≤ (2 : ℝ≥0) • hV.pathMeasure T ω := by
    rw [e1, smul_add]
    exact Measure.le_add_right le_rfl
  obtain ⟨K₁, hK₁, hK₁0, h1⟩ := hA.variationAdd.exists_density_of_le (P := P) (T := T) (c := 2) hV
    (hAv.add hAp) hVp (.of_forall fun ω ↦
      ((Measure.le_add_right le_rfl).trans_eq (e2 ω)).trans (hle ω))
  obtain ⟨K₂, hK₂, hK₂0, h2⟩ := hA.variationSub.exists_density_of_le (P := P) (T := T) (c := 2) hV
    (hAv.sub hAp) hVp (.of_forall fun ω ↦
      ((Measure.le_add_left le_rfl).trans_eq (e2 ω)).trans (hle ω))
  obtain ⟨b, hb, hb0, h3⟩ := hB.exists_density_of_le (P := P) (T := T) (c := 1) hV hBp hVp
    (.of_forall fun ω ↦ by
      rw [one_smul, e1]
      exact Measure.le_add_left le_rfl)
  refine ⟨fun z ↦ (K₁ z - K₂ z) / (2 * b z), by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact ((hK₁.measurable.sub hK₂.measurable).div (hb.measurable.const_mul 2)).stronglyMeasurable,
    ?_⟩
  filter_upwards [h, h1, h2, h3] with ω h h1 h2 h3
  set v := hV.pathMeasure T ω
  have hm {f : ℝ≥0 × Ω → ℝ} (hf : StronglyMeasurable[𝓕.predictable] f) :
      Measurable fun s ↦ f (s, ω) :=
    (hf.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right
  -- where `B` has the density `0`, so has `A`
  have hN : MeasurableSet {s | b (s, ω) = 0} := hm hb (measurableSet_singleton 0)
  have h4 : hA.variation.pathMeasure T ω {s | b (s, ω) = 0} = 0 := by
    refine h ?_
    rw [h3, withDensity_apply _ hN, setLIntegral_congr_fun hN (g := fun _ ↦ 0) fun s hs ↦ by
      simp only [show b (s, ω) = 0 from hs, ENNReal.ofReal_zero], lintegral_zero]
  have h5 := congrArg (fun μ : Measure ℝ≥0 ↦ μ {s | b (s, ω) = 0}) (e2 ω)
  simp only [add_apply, smul_apply, h4, smul_zero, add_eq_zero] at h5
  have h6 {K : ℝ≥0 × Ω → ℝ} (hK : StronglyMeasurable[𝓕.predictable] K) (hK0 : ∀ z, 0 ≤ K z)
      (h : (v.withDensity fun s ↦ ENNReal.ofReal (K (s, ω))) {s | b (s, ω) = 0} = 0) :
      ∀ᵐ s ∂v, b (s, ω) = 0 → K (s, ω) = 0 := by
    rw [withDensity_apply _ hN, setLIntegral_eq_zero_iff hN (hm hK).ennreal_ofReal] at h
    filter_upwards [h] with s hs h7
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (hs h7)) (hK0 _)
  have h7 : ∀ᵐ s ∂v, b (s, ω) * ((K₁ (s, ω) - K₂ (s, ω)) / (2 * b (s, ω)))
      = (K₁ (s, ω) - K₂ (s, ω)) / 2 := by
    filter_upwards [h6 hK₁ (fun z ↦ (hK₁0 z).1) (h1 ▸ h5.1),
      h6 hK₂ (fun z ↦ (hK₂0 z).1) (h2 ▸ h5.2)] with s hs1 hs2
    rcases eq_or_ne (b (s, ω)) 0 with h8 | h8
    · rw [hs1 h8, hs2 h8, h8]
      simp
    · field_simp
  have hH : Measurable fun s ↦ (K₁ (s, ω) - K₂ (s, ω)) / (2 * b (s, ω)) :=
    ((hm hK₁).sub (hm hK₂)).div ((hm hb).const_mul 2)
  refine ⟨Measure.le_iff.2 fun S hS ↦ ?_, fun t ht ↦ ?_⟩
  · have h8 := congrArg (fun μ : Measure ℝ≥0 ↦ μ S) (e2 ω)
    simp only [add_apply, smul_apply, h1, h2, withDensity_apply _ hS] at h8
    rw [← lintegral_add_left (hm hK₁).ennreal_ofReal] at h8
    have h9 : 2 * ∫⁻ s in S, ‖(K₁ (s, ω) - K₂ (s, ω)) / (2 * b (s, ω))‖ₑ ∂hB.pathMeasure T ω
        ≤ 2 * hA.variation.pathMeasure T ω S := by
      refine le_trans ?_ h8.le
      rw [h3, setLIntegral_withDensity_eq_setLIntegral_mul _ (hm hb).ennreal_ofReal
        hH.eNorm hS, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_ae (h7.mono fun s hs ↦ ?_))
      rw [Pi.mul_apply, ← Real.eNorm_of_nonneg (hb0 (s, ω)).1, ← eNorm_mul, hs,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul two_pos.le,
        ← ENNReal.ofReal_add (hK₁0 _).1 (hK₂0 _).1]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]
      exact abs_le.2 ⟨by linarith [(hK₁0 (s, ω)).1], by linarith [(hK₂0 (s, ω)).1]⟩
    rw [withDensity_apply _ hS]
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h9
  · have h9 {U : ℝ≥0 → Ω → ℝ} (hU : IsCadlagIncreasing 𝓕 U) {K : ℝ≥0 × Ω → ℝ}
        (hK : StronglyMeasurable[𝓕.predictable] K) (hK0 : ∀ z, 0 ≤ K z)
        (h : hU.pathMeasure T ω = v.withDensity fun s ↦ ENNReal.ofReal (K (s, ω))) :
        ∫ s in Iic t, K (s, ω) ∂v = U t ω := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ hK0 _)
        (hm hK).aestronglyMeasurable.restrict, ← withDensity_apply _ measurableSet_Iic, ← h,
        hU.pathMeasure_Iic, min_eq_left ht, ENNReal.toReal_ofReal (hU.nonneg t ω)]
    have hi {K : ℝ≥0 × Ω → ℝ} (hK : StronglyMeasurable[𝓕.predictable] K)
        (hK0 : ∀ z, 0 ≤ K z ∧ K z ≤ (2 : ℝ≥0)) :
        Integrable (fun s ↦ K (s, ω)) (v.restrict (Iic t)) :=
      Integrable.of_bound (hm hK).aestronglyMeasurable (2 : ℝ≥0) (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (hK0 _).1]
        exact (hK0 _).2)
    rw [hB.pathMeasure_eq_restrict ht, h3, restrict_withDensity measurableSet_Iic,
      integral_withDensity_eq_integral_toReal_smul (hm hb).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hb0 _).1, smul_eq_mul]
    rw [integral_congr_ae (ae_restrict_of_ae h7), integral_div, integral_sub (hi hK₁ hK₁0)
      (hi hK₂ hK₂0), h9 hA.variationAdd hK₁ (fun z ↦ (hK₁0 z).1) h1,
      h9 hA.variationSub hK₂ (fun z ↦ (hK₂0 z).1) h2]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

omit [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- If `A = ∫ f dB` along a path, the variation of `A` is at most `∫ |f| dB`. -/
private lemma variation_pathMeasure_univ_le (hA : IsCadlagFiniteVariation 𝓕 A)
    (hB : IsCadlagIncreasing 𝓕 B) {ω : Ω} {f : ℝ≥0 → ℝ} (hf : Integrable f (hB.pathMeasure T ω))
    (h : ∀ t ≤ T, A t ω = ∫ s, f s ∂hB.pathMeasure t ω) :
    hA.variation.pathMeasure T ω univ ≤ ∫⁻ s, ‖f s‖ₑ ∂hB.pathMeasure T ω := by
  have hinc {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T) :
      edist (A b ω) (A a ω) ≤ ∫⁻ s in Ioc a b, ‖f s‖ₑ ∂hB.pathMeasure T ω := by
    have h1 : A b ω - A a ω = ∫ s in Ioc a b, f s ∂hB.pathMeasure T ω := by
      rw [h b hb, h a (hab.trans hb), hB.pathMeasure_eq_restrict hb,
        hB.pathMeasure_eq_restrict (hab.trans hb), ← Iic_union_Ioc_eq_Iic hab,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hf.integrableOn
          hf.integrableOn, add_sub_cancel_left]
    rw [eDist_eq_eNorm_sub, h1]
    exact eNorm_integral_le_lintegral_eNorm _
  rw [hA.variation.pathMeasure_univ, ← eVariationOn_Icc_eq_ofReal_variationProcess
    (hA.boundedVariation ω)]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  refine (Finset.sum_le_sum fun i _ ↦ hinc (hu i.le_succ) (hus _).2).trans ?_
  exact (lintegral_biUnion_finset (s := Finset.range n) (t := fun i ↦ Ioc (u i) (u (i + 1)))
    (fun i _ j _ hij ↦ hu.pairwise_disjoint_on_Ioc_succ hij) (fun _ _ ↦ measurableSet_Ioc)
      fun s ↦ ‖f s‖ₑ).symm.trans_le (setLIntegral_le_lintegral _ _)

/-- **The predictable density of a process of finite variation.** Let the measure be finite and let
the filtration be complete and right-continuous. Let `A` be càdlàg, predictable and of finite
variation from `0`, and let `B` be càdlàg, predictable and increasing from `0`. Then `dA` is
absolutely continuous with respect to `dB` along almost every path if and only if `dA = H dB` for a
predictable `H`. In that case `|dA| = |H| dB`, so that `H` is integrable along the paths. -/
theorem absolutelyContinuous_iff_exists_density (hA : IsCadlagFiniteVariation 𝓕 A)
    (hAp : IsStronglyPredictable 𝓕 A) (hB : IsCadlagIncreasing 𝓕 B)
    (hBp : IsStronglyPredictable 𝓕 B) :
    (∀ᵐ ω ∂P, ∀ T, hA.variation.pathMeasure T ω ≪ hB.pathMeasure T ω) ↔
      ∃ H : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] H ∧ ∀ᵐ ω ∂P, ∀ T,
        hA.variation.pathMeasure T ω = (hB.pathMeasure T ω).withDensity (fun s ↦ ‖H (s, ω)‖ₑ) ∧
          A T ω = ∫ s, H (s, ω) ∂hB.pathMeasure T ω := by
  refine ⟨fun h ↦ ?_, fun ⟨H, _, h⟩ ↦ h.mono fun ω h T ↦ by
    rw [(h T).1]; exact withDensity_absolutelyContinuous _ _⟩
  choose H hH h1 using fun n : ℕ ↦ hA.exists_density_Iic hAp hB hBp n (h.mono fun ω h ↦ h n)
  -- the density of the interval `(n - 1, n]` is `H n`
  have hK : StronglyMeasurable[𝓕.predictable] fun z ↦ H ⌈z.1⌉₊ z := by
    have h2 : Measurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ z.1 := by
      simpa using (FilteredIto.CommonClock.measurable_time_predictable (ℱ := 𝓕)).real_toNNReal
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact ((measurable_from_prod_countable_right (f := fun p : ℕ × (ℝ≥0 × Ω) ↦ H p.1 p.2)
      fun n ↦ (hH n).measurable).comp
        ((Nat.measurable_ceil.comp h2).prodMk measurable_id)).stronglyMeasurable
  refine ⟨_, hK, (ae_all_iff.2 h1).mono fun ω h1 ↦ ?_⟩
  set f : ℝ≥0 → ℝ := fun s ↦ H ⌈s⌉₊ (s, ω)
  have hf : Measurable f :=
    (hK.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right
  have hfn (n : ℕ) {s : ℝ≥0} (hs : s ∈ Ioc (n : ℝ≥0) (n + 1 : ℕ)) : f s = H (n + 1) (s, ω) := by
    simp only [f, (Nat.ceil_eq_iff n.succ_ne_zero).2 ⟨by simpa using hs.1, hs.2⟩]
  have hle (n : ℕ) : (n : ℝ≥0) ≤ (n + 1 : ℕ) := Nat.cast_le.2 n.le_succ
  have h2 (n : ℕ) : (hB.pathMeasure n ω).withDensity (fun s ↦ ‖f s‖ₑ)
      ≤ hA.variation.pathMeasure n ω := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, hB.pathMeasure_zero, withDensity_zero_left]
      exact Measure.zero_le _
    | succ n ih =>
      refine Measure.le_iff.2 fun S hS ↦ ?_
      rw [withDensity_apply _ hS,
        ← lintegral_inter_add_sdiff (B := Iic (n : ℝ≥0)) _ S measurableSet_Iic,
        ← measure_inter_add_sdiff S (measurableSet_Iic (a := (n : ℝ≥0)))]
      refine add_le_add ?_ ?_
      · have h3 := ih S
        rw [withDensity_apply _ hS, hB.pathMeasure_eq_restrict (hle n),
          Measure.restrict_restrict hS, hA.variation.pathMeasure_eq_restrict (hle n),
          Measure.restrict_apply hS] at h3
        exact h3
      · have h3 := (h1 (n + 1)).1 (S \ Iic (n : ℝ≥0))
        rw [withDensity_apply _ (hS.diff measurableSet_Iic)] at h3
        refine (lintegral_congr_ae ?_).trans_le h3
        filter_upwards [ae_restrict_of_ae (hB.ae_mem_Ioc_pathMeasure _ ω),
          ae_restrict_mem (hS.diff measurableSet_Iic)] with s hs hs'
        rw [hfn n ⟨not_le.1 hs'.2, hs.2⟩]
  have hint {g : ℝ≥0 → ℝ} (hg : Measurable g) {n : ℕ} (h : (hB.pathMeasure n ω).withDensity
      (fun s ↦ ‖g s‖ₑ) ≤ hA.variation.pathMeasure n ω) {t : ℝ≥0} (ht : t ≤ n) :
      Integrable g (hB.pathMeasure t ω) := by
    have h3 := h univ
    rw [withDensity_apply _ .univ, Measure.restrict_univ] at h3
    rw [hB.pathMeasure_eq_restrict ht]
    exact Integrable.integrableOn ⟨hg.aestronglyMeasurable, h3.trans_lt (measure_lt_top _ _)⟩
  have h4 (n : ℕ) : ∀ t ≤ (n : ℝ≥0), A t ω = ∫ s, f s ∂hB.pathMeasure t ω := by
    induction n with
    | zero =>
      intro t ht
      rw [show t = 0 by simpa using ht, hB.pathMeasure_zero, integral_zero_measure, hA.zero]
    | succ n ih =>
      intro t ht
      rcases le_or_gt t n with h3 | h3
      · exact ih t h3
      have hg : Measurable fun s ↦ H (n + 1) (s, ω) :=
        ((hH _).mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right
      have h5 := (h1 (n + 1)).2 t ht
      have h6 := (h1 (n + 1)).2 n (hle n)
      have h7 := ih n le_rfl
      rw [hB.pathMeasure_eq_restrict h3.le] at h6 h7
      rw [← integral_add_compl measurableSet_Iic (hint hg (h1 (n + 1)).1 ht), ← h6] at h5
      rw [← integral_add_compl measurableSet_Iic (hint hf (h2 (n + 1)) ht), ← h7, h5]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hB.ae_mem_Ioc_pathMeasure _ ω),
        ae_restrict_mem measurableSet_Iic.compl] with s hs hs'
      rw [hfn n ⟨not_le.1 hs', hs.2.trans ht⟩]
  refine fun T ↦ ⟨?_, h4 _ T (Nat.le_ceil T)⟩
  have h5 : (hB.pathMeasure T ω).withDensity (fun s ↦ ‖f s‖ₑ) ≤ hA.variation.pathMeasure T ω := by
    rw [hB.pathMeasure_eq_restrict (Nat.le_ceil T), hA.variation.pathMeasure_eq_restrict
      (Nat.le_ceil T), ← restrict_withDensity measurableSet_Iic]
    exact Measure.restrict_mono le_rfl (h2 _)
  have : IsFiniteMeasure ((hB.pathMeasure T ω).withDensity fun s ↦ ‖f s‖ₑ) :=
    isFiniteMeasure_of_le _ h5
  refine (Measure.eq_of_le_of_measure_univ_eq h5 (le_antisymm (h5 _) ?_)).symm
  rw [withDensity_apply _ .univ, Measure.restrict_univ]
  exact hA.variation_pathMeasure_univ_le hB (hint hf (h2 _) (Nat.le_ceil T))
    fun t ht ↦ h4 _ t (ht.trans (Nat.le_ceil T))

end IsCadlagFiniteVariation

end MathFinLib
