/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.CompletedFiltration
public import MathFinLib.Probability.Martingales.CondExpConvergence
public import MathFinLib.Probability.Martingales.SemimartingaleIntegral
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Immersions of filtered probability spaces

A filtered space `(Ω', 𝓗, π)` extends `(Ω, 𝓕, P)` through `p : Ω' → Ω` without anticipation if
`p` carries `π` to `P`, `𝓗` knows at each time what `𝓕` knows, and conditioning a variable of `Ω`
on `𝓗 t` gives no more than conditioning it on `𝓕 t`. Then martingales, stopping times, local
martingales, brackets and semimartingale decompositions of `Ω` are still such on `Ω'`.

## Main definitions

* `IsImmersion`: `p` is an immersion of `(𝓗, π)` over `(𝓕, P)`.

## Main results

* `IsImmersion.martingale`, `IsImmersion.isStoppingTime`, `IsImmersion.isLocalMartingale`,
  `IsImmersion.isLocalBracket`, `IsImmersion.isSemimartingaleDecomposition`: lifting.
* `IsImmersion.exists_condExp_comap_eq`: conditioning an `𝓗 t`-measurable variable on `p` gives a
  function of `𝓕 t`.
* `IsImmersion.of_generateFrom`: it is enough to test the indicators of a π-system.
* `IsImmersion.completion`, `IsImmersion.nullAugmentation`, `IsImmersion.rightCont`: immersions
  survive the usual augmentation.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020]

## Tags

immersion, H-hypothesis, enlargement of filtration, causal coupling, MSC 60G44, MSC 60G07
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathFinLib

variable {ι Ω Ω' : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- `(Ω', 𝓗, π)` extends `(Ω, 𝓕, P)` through `p` without telling anything about the future
of `𝓕`. -/
structure IsImmersion (p : Ω' → Ω) (𝓗 : Filtration ι mΩ') (π : Measure Ω')
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  /-- The map carries `π` to `P`. -/
  measurePreserving : MeasurePreserving p π P
  /-- The large filtration knows what the small one knows. -/
  comap_le : ∀ t, (𝓕 t).comap p ≤ 𝓗 t
  /-- Conditioning on the large filtration is conditioning on the small one. -/
  condExp_comp : ∀ t (Z : Ω → ℝ), Integrable Z P → π[Z ∘ p | 𝓗 t] =ᵐ[π] P[Z | 𝓕 t] ∘ p

namespace IsImmersion

variable {p : Ω' → Ω} {𝓗 : Filtration ι mΩ'} {π : Measure Ω'} {𝓕 : Filtration ι mΩ}
  {P : Measure Ω}

/-- The preimage of an event of `𝓕 t` is an event of `𝓗 t`. -/
theorem measurable (h : IsImmersion p 𝓗 π 𝓕 P) (t : ι) : Measurable[𝓗 t, 𝓕 t] p :=
  Measurable.of_comap_le (h.comap_le t)

/-- Adapted processes stay adapted. -/
theorem stronglyAdapted {E : Type*} [TopologicalSpace E] {M : ι → Ω → E}
    (h : IsImmersion p 𝓗 π 𝓕 P) (hM : StronglyAdapted 𝓕 M) :
    StronglyAdapted 𝓗 fun t ω ↦ M t (p ω) :=
  fun t ↦ (hM t).comp_measurable (h.measurable t)

/-- **Martingales stay martingales.** -/
theorem martingale {M : ι → Ω → ℝ} (h : IsImmersion p 𝓗 π 𝓕 P)
    (hM : Martingale M 𝓕 P) : Martingale (fun t ω ↦ M t (p ω)) 𝓗 π :=
  ⟨h.stronglyAdapted hM.stronglyAdapted, fun i j hij ↦
    (h.condExp_comp i (M j) (hM.integrable j)).trans
      (h.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hM.condExp_ae_eq hij))⟩

/-- Stopping times stay stopping times. -/
theorem isStoppingTime {τ : Ω → WithTop ι} (h : IsImmersion p 𝓗 π 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsStoppingTime 𝓗 fun ω ↦ τ (p ω) :=
  fun t ↦ h.measurable t (hτ t)

/-- An `𝓗 t`-measurable bounded variable, conditioned on `p`, is a function of `𝓕 t`. -/
theorem exists_condExp_comap_eq [IsFiniteMeasure π] (h : IsImmersion p 𝓗 π 𝓕 P) (t : ι)
    {Z : Ω' → ℝ} (hZ : StronglyMeasurable[𝓗 t] Z) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ω, |Z ω| ≤ C) :
    ∃ g : Ω → ℝ, StronglyMeasurable[𝓕 t] g ∧ (∀ ω, |g ω| ≤ C) ∧
      π[Z | mΩ.comap p] =ᵐ[π] g ∘ p := by
  have : IsFiniteMeasure P := h.measurePreserving.map_eq ▸ inferInstance
  have htH : ((𝓕 t).comap p) ≤ 𝓗 t := h.comap_le t
  have htm : ((𝓕 t).comap p) ≤ mΩ' := htH.trans (𝓗.le t)
  have hm : mΩ.comap p ≤ mΩ' := h.measurePreserving.measurable.comap_le
  have hZm : StronglyMeasurable Z := hZ.mono (𝓗.le t)
  have hZi : Integrable Z π := .of_bound hZm.aestronglyMeasurable C (.of_forall hb)
  set W := π[Z | ((𝓕 t).comap p)] with hW
  have hWb : ∀ᵐ ω ∂π, |W ω| ≤ C.toNNReal :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall fun ω ↦ (hb ω).trans (Real.le_coe_toNNReal C))
  have hWm : AEStronglyMeasurable W π := (stronglyMeasurable_condExp.mono htm).aestronglyMeasurable
  have hWZ : W =ᵐ[π] π[Z | mΩ.comap p] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hZi
      (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
      (stronglyMeasurable_condExp.mono (MeasurableSpace.comap_mono (𝓕.le t))).aestronglyMeasurable
    rintro _ ⟨B, hB, rfl⟩ -
    set U : Ω → ℝ := B.indicator fun _ ↦ 1 with hU
    have hUm : StronglyMeasurable U := stronglyMeasurable_const.indicator hB
    have hUb (ω : Ω) : ‖U ω‖ ≤ 1 :=
      (norm_indicator_le_norm_self _ ω).trans_eq norm_one
    have hUi : Integrable U P := .of_bound hUm.aestronglyMeasurable 1 (.of_forall hUb)
    have hUp : Integrable (U ∘ p) π := h.measurePreserving.integrable_comp_of_integrable hUi
    have hind (f : Ω' → ℝ) : ∫ ω in p ⁻¹' B, f ω ∂π = ∫ ω, f ω * (U ∘ p) ω ∂π := by
      rw [← integral_indicator (h.measurePreserving.measurable hB)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hω : p ω ∈ B <;> simp [hU, hω]
    set k := π[U ∘ p | ((𝓕 t).comap p)] with hk
    have hkH : k =ᵐ[π] π[U ∘ p | 𝓗 t] := by
      have e := h.condExp_comp t U hUi
      refine (condExp_condExp_of_le htH (𝓗.le t)).symm.trans ((condExp_congr_ae e).trans ?_)
      have hsm : StronglyMeasurable[((𝓕 t).comap p)] (P[U | 𝓕 t] ∘ p) :=
        stronglyMeasurable_condExp.comp_measurable (comap_measurable p)
      rw [condExp_of_stronglyMeasurable htm hsm (integrable_condExp.congr e)]
      exact e.symm
    have hkb : ∀ᵐ ω ∂π, ‖k ω‖ ≤ (1 : ℝ≥0) :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall fun ω ↦ by simpa using hUb (p ω))
    have hkm : AEStronglyMeasurable k π :=
      (stronglyMeasurable_condExp.mono htm).aestronglyMeasurable
    have hWU : Integrable (W * (U ∘ p)) π := integrable_condExp.mul_bdd (c := 1)
      hUp.aestronglyMeasurable (.of_forall fun ω ↦ hUb (p ω))
    have hZU : Integrable (Z * (U ∘ p)) π := hZi.mul_bdd (c := 1)
      hUp.aestronglyMeasurable (.of_forall fun ω ↦ hUb (p ω))
    have hZk : Integrable (Z * k) π := hZi.mul_bdd hkm hkb
    have h1 : ∫ ω, (W * (U ∘ p)) ω ∂π = ∫ ω, (W * k) ω ∂π := by
      rw [← integral_condExp htm]
      exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
        stronglyMeasurable_condExp hWU hUp)
    have h2 : ∫ ω, (Z * (U ∘ p)) ω ∂π = ∫ ω, (Z * k) ω ∂π := by
      rw [← integral_condExp (𝓗.le t)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hZ hZU hUp, hkH] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.mul_apply, h2]
    have h3 : ∫ ω, (Z * k) ω ∂π = ∫ ω, (W * k) ω ∂π := by
      rw [← integral_condExp htm]
      exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
        stronglyMeasurable_condExp hZk hZi)
    rw [hind, hind]
    exact h1.trans (h3.symm.trans h2.symm)
  obtain ⟨g, hg, hgW⟩ := StronglyMeasurable.exists_eq_measurable_comp (mY := 𝓕 t) (f := p)
    (stronglyMeasurable_condExp (m := (𝓕 t).comap p) (μ := π) (f := Z))
  refine ⟨fun ω ↦ max (-C) (min (g ω) C), ?_, fun ω ↦ abs_le.2
    ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_right _ _)⟩, ?_⟩
  · exact (continuous_const.max (continuous_id.min continuous_const)).comp_stronglyMeasurable hg
  refine hWZ.symm.trans (hWb.mono fun ω hω ↦ ?_)
  rw [Real.coe_toNNReal C hC, abs_le] at hω
  have e : W ω = g (p ω) := congrFun hgW ω
  rw [Function.comp_apply, ← e, min_eq_left hω.2, max_eq_right hω.1]

/-- It is enough to test the indicators of a π-system which generates. -/
theorem of_generateFrom [IsFiniteMeasure π] (hp : MeasurePreserving p π P)
    (hle : ∀ t, (𝓕 t).comap p ≤ 𝓗 t) {𝒞 : Set (Set Ω)} (hgen : mΩ = .generateFrom 𝒞)
    (hpi : IsPiSystem 𝒞)
    (h : ∀ t, ∀ B ∈ 𝒞, π[(B.indicator fun _ ↦ (1 : ℝ)) ∘ p | 𝓗 t]
      =ᵐ[π] P[B.indicator fun _ ↦ (1 : ℝ) | 𝓕 t] ∘ p) :
    IsImmersion p 𝓗 π 𝓕 P := by
  have : IsFiniteMeasure P := hp.map_eq ▸ inferInstance
  refine ⟨hp, hle, fun t Z hZ ↦ ?_⟩
  have htm : ((𝓕 t).comap p) ≤ mΩ' := (hle t).trans (𝓗.le t)
  have hZp : Integrable (Z ∘ p) π := hp.integrable_comp_of_integrable hZ
  have hcp : Integrable (P[Z | 𝓕 t] ∘ p) π :=
    hp.integrable_comp_of_integrable integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓗.le t) hZp
    (fun _ _ _ ↦ hcp.integrableOn) (fun S hS _ ↦ ?_) ?_).symm
  swap
  · exact (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le (hle t))).aestronglyMeasurable
  have hSm : MeasurableSet S := 𝓗.le t _ hS
  set one : Ω' → ℝ := S.indicator fun _ ↦ 1 with hone
  have honei : Integrable one π := (integrable_const 1).indicator hSm
  obtain ⟨g, hg, hgW⟩ := StronglyMeasurable.exists_eq_measurable_comp (mY := 𝓕 t) (f := p)
    (stronglyMeasurable_condExp (m := (𝓕 t).comap p) (μ := π) (f := one))
  set k : Ω → ℝ := fun ω ↦ max 0 (min (g ω) 1) with hk
  have hkm : StronglyMeasurable[𝓕 t] k :=
    (continuous_const.max (continuous_id.min continuous_const)).comp_stronglyMeasurable hg
  have hk0 (ω : Ω) : 0 ≤ k ω := le_max_left _ _
  have hkb (ω : Ω) : ‖k ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hk0 ω)]
    exact max_le zero_le_one (min_le_right _ _)
  have hkae : AEStronglyMeasurable k P := (hkm.mono (𝓕.le t)).aestronglyMeasurable
  have hkW : π[one | ((𝓕 t).comap p)] =ᵐ[π] k ∘ p := by
    have h0 : 0 ≤ᵐ[π] π[one | ((𝓕 t).comap p)] :=
      condExp_nonneg (.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have h1 : π[one | ((𝓕 t).comap p)] ≤ᵐ[π] π[fun _ ↦ (1 : ℝ) | ((𝓕 t).comap p)] :=
      condExp_mono honei (integrable_const 1)
        (.of_forall fun ω ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
    rw [condExp_const htm] at h1
    filter_upwards [h0, h1] with ω h0 h1
    have e : π[one | ((𝓕 t).comap p)] ω = g (p ω) := congrFun hgW ω
    rw [Function.comp_apply, hk]
    simp only [← e]
    rw [min_eq_left h1, max_eq_right (show (0 : ℝ) ≤ _ from h0)]
  have hSint (f : Ω' → ℝ) : ∫ ω, one ω * f ω ∂π = ∫ ω in S, f ω ∂π := by
    rw [← integral_indicator hSm]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ S <;> simp [hone, hω]
  have hK {U : Ω → ℝ} (hU : StronglyMeasurable[𝓕 t] U) (hUi : Integrable U P) :
      ∫ ω, k ω * U ω ∂P = ∫ ω in S, U (p ω) ∂π := by
    have hUp : Integrable (U ∘ p) π := hp.integrable_comp_of_integrable hUi
    have hprod : Integrable (one * (U ∘ p)) π := by
      refine hUp.bdd_mul (c := 1) honei.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      exact (norm_indicator_le_norm_self _ ω).trans_eq norm_one
    have hkU : AEStronglyMeasurable (fun ω ↦ k ω * U ω) (π.map p) :=
      hp.map_eq.symm ▸ hkae.mul hUi.aestronglyMeasurable
    conv_lhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable hkU, ← hSint, ← integral_condExp htm
      (f := fun ω ↦ one ω * U (p ω))]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (m := (𝓕 t).comap p)
      (hU.comp_measurable (comap_measurable p)) hprod honei, hkW] with ω h1 h2
    exact Eq.symm (h1.trans (congrArg (· * U (p ω)) h2))
  have hmeas : (π.restrict S).map p = P.withDensity fun ω ↦ ENNReal.ofReal (k ω) := by
    have hB (B : Set Ω) (hBm : MeasurableSet B)
        (hc : π[(B.indicator fun _ ↦ (1 : ℝ)) ∘ p | 𝓗 t]
          =ᵐ[π] P[B.indicator fun _ ↦ (1 : ℝ) | 𝓕 t] ∘ p) :
        (π.restrict S).map p B = P.withDensity (fun ω ↦ ENNReal.ofReal (k ω)) B := by
      set U : Ω → ℝ := B.indicator fun _ ↦ 1 with hU
      have hUi : Integrable U P := (integrable_const 1).indicator hBm
      have hkUi : Integrable (k * U) P := hUi.bdd_mul hkae (.of_forall hkb)
      have key : (π.restrict S).real (p ⁻¹' B) = ∫ ω in B, k ω ∂P := by
        calc (π.restrict S).real (p ⁻¹' B) = ∫ ω in S, U (p ω) ∂π :=
              (integral_indicator_one (hp.measurable hBm)).symm
          _ = ∫ ω in S, P[U | 𝓕 t] (p ω) ∂π := by
              rw [← setIntegral_condExp (𝓗.le t)
                (show Integrable (fun ω ↦ U (p ω)) π from hp.integrable_comp_of_integrable hUi) hS]
              exact setIntegral_congr_ae hSm (hc.mono fun _ h _ ↦ h)
          _ = ∫ ω, k ω * P[U | 𝓕 t] ω ∂P := (hK stronglyMeasurable_condExp integrable_condExp).symm
          _ = ∫ ω, (k * U) ω ∂P := by
              rw [← integral_condExp (𝓕.le t) (f := k * U)]
              exact integral_congr_ae
                (condExp_mul_of_stronglyMeasurable_left hkm hkUi hUi).symm
          _ = ∫ ω in B, k ω ∂P := by
              rw [← integral_indicator hBm]
              refine integral_congr_ae (.of_forall fun ω ↦ ?_)
              by_cases hω : ω ∈ B <;> simp [hU, hω]
      rw [Measure.map_apply hp.measurable hBm, withDensity_apply _ hBm,
        ← ofReal_integral_eq_lintegral_ofReal
          (Integrable.of_bound hkae 1 (.of_forall hkb)).integrableOn (.of_forall hk0), ← key,
        ofReal_measureReal]
    have : IsFiniteMeasure ((π.restrict S).map p) := Measure.isFiniteMeasure_map _ _
    refine ext_of_generate_finite 𝒞 hgen hpi (fun B hBm ↦ hB B ?_ (h t B hBm))
      (hB univ .univ ?_)
    · rw [hgen]
      exact .basic B hBm
    · have e : (univ.indicator fun _ : Ω ↦ (1 : ℝ)) = fun _ ↦ 1 := indicator_univ _
      rw [e, condExp_const (𝓕.le t)]
      exact (condExp_const (𝓗.le t) (1 : ℝ)).eventuallyEq
  calc ∫ ω in S, P[Z | 𝓕 t] (p ω) ∂π = ∫ ω, k ω * P[Z | 𝓕 t] ω ∂P :=
        (hK stronglyMeasurable_condExp integrable_condExp).symm
    _ = ∫ ω, k ω * Z ω ∂P := by
        rw [← integral_condExp (𝓕.le t) (f := fun ω ↦ k ω * Z ω)]
        exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hkm
          (hZ.bdd_mul hkae (.of_forall hkb)) hZ).symm
    _ = ∫ ω, Z ω ∂(π.restrict S).map p := by
        rw [hmeas, integral_withDensity_eq_integral_toReal_smul₀
          hkae.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (.of_forall fun ω ↦ by simp [ENNReal.toReal_ofReal (hk0 ω)])
    _ = ∫ ω in S, (Z ∘ p) ω ∂π :=
        integral_map hp.measurable.aemeasurable (hZ.aestronglyMeasurable.mono_measure
          ((Measure.map_mono Measure.restrict_le_self hp.measurable).trans_eq hp.map_eq))

/-- An immersion is one of the completed spaces. -/
theorem completion [IsFiniteMeasure π] [IsFiniteMeasure P] (h : IsImmersion p 𝓗 π 𝓕 P) :
    @IsImmersion ι Ω Ω' _ (completedMeasurableSpace P) (completedMeasurableSpace π) p
      (completedAmbientFiltration π 𝓗) (completedMeasure π)
      (completedAmbientFiltration P 𝓕) (completedMeasure P) := by
  have hp := measurePreserving_completion h.measurePreserving
  refine @of_generateFrom ι Ω Ω' _ (completedMeasurableSpace P) (completedMeasurableSpace π) p
    (completedAmbientFiltration π 𝓗) (completedMeasure π) (completedAmbientFiltration P 𝓕)
    (completedMeasure P) (completion_isFiniteMeasure π) hp h.comap_le
    {s | @MeasurableSet Ω (completedMeasurableSpace P) s}
    (@MeasurableSpace.generateFrom_measurableSet Ω (completedMeasurableSpace P)).symm
    (@MeasurableSpace.isPiSystem_measurableSet Ω (completedMeasurableSpace P)) fun t B hB ↦ ?_
  obtain ⟨B', hB', hBB⟩ := hB
  have hU : (B.indicator fun _ ↦ (1 : ℝ)) =ᵐ[P] B'.indicator fun _ ↦ 1 :=
    indicator_ae_eq_of_ae_eq_set hBB
  have hUi : Integrable (B'.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const 1).indicator hB'
  have hUp : Integrable ((B'.indicator fun _ ↦ (1 : ℝ)) ∘ p) π :=
    h.measurePreserving.integrable_comp_of_integrable hUi
  have hπ : (completedMeasure π)[(B.indicator fun _ ↦ (1 : ℝ)) ∘ p |
      completedAmbientFiltration π 𝓗 t] =ᵐ[π] π[(B'.indicator fun _ ↦ (1 : ℝ)) ∘ p | 𝓗 t] :=
    (condExp_congr_ae (μ := completedMeasure π)
      (h.measurePreserving.quasiMeasurePreserving.ae_eq_comp hU)).trans
        (condExp_completedMeasure π (𝓗.le t) hUp)
  have hP : (completedMeasure P)[B.indicator fun _ ↦ (1 : ℝ) | completedAmbientFiltration P 𝓕 t]
      =ᵐ[P] P[B'.indicator fun _ ↦ (1 : ℝ) | 𝓕 t] :=
    (condExp_congr_ae (μ := completedMeasure P) hU).trans
      (condExp_completedMeasure P (𝓕.le t) hUi)
  exact hπ.trans ((h.condExp_comp t _ hUi).trans
    (h.measurePreserving.quasiMeasurePreserving.ae_eq_comp hP.symm))

/-- An immersion stays one when the null sets are added to both filtrations. -/
theorem nullAugmentation [IsFiniteMeasure π] [IsFiniteMeasure P]
    (h : IsImmersion p 𝓗 π 𝓕 P) :
    IsImmersion p (ItoLocalMartingale.nullAugmentation 𝓗 π) π
      (ItoLocalMartingale.nullAugmentation 𝓕 P) P := by
  refine ⟨h.measurePreserving, fun t ↦ ?_, fun t Z hZ ↦ ?_⟩
  · exact comap_nullAugmentation_le h.measurePreserving h.comap_le t
  refine (ItoLocalMartingale.condExp_sup_nulls (𝓗.le t)
    (h.measurePreserving.integrable_comp_of_integrable hZ)).trans ((h.condExp_comp t Z hZ).trans ?_)
  exact h.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (ItoLocalMartingale.condExp_sup_nulls (𝓕.le t) hZ).symm

section NNReal

variable {𝓗 : Filtration ℝ≥0 mΩ'} {𝓕 : Filtration ℝ≥0 mΩ} {M A F X : ℝ≥0 → Ω → ℝ}

/-- An immersion is one of the right-continuous filtrations. -/
theorem rightCont [IsFiniteMeasure π] [IsFiniteMeasure P] (h : IsImmersion p 𝓗 π 𝓕 P) :
    IsImmersion p 𝓗.rightCont π 𝓕.rightCont P := by
  have hH (t : ℝ≥0) : 𝓗.rightCont t = ⨅ j > t, 𝓗 j :=
    Filtration.rightCont_eq_of_not_isMax 𝓗 (not_isMax t)
  have hF (t : ℝ≥0) : 𝓕.rightCont t = ⨅ j > t, 𝓕 j :=
    Filtration.rightCont_eq_of_not_isMax 𝓕 (not_isMax t)
  refine of_generateFrom h.measurePreserving (fun t ↦ ?_) (𝒞 := {s | MeasurableSet s})
    MeasurableSpace.generateFrom_measurableSet.symm MeasurableSpace.isPiSystem_measurableSet
    fun t B hB ↦ ?_
  · rw [hH, hF]
    exact le_iInf₂ fun j hj ↦ (MeasurableSpace.comap_mono (iInf₂_le j hj)).trans (h.comap_le j)
  set U : Ω → ℝ := B.indicator fun _ ↦ 1 with hU
  have hUm : StronglyMeasurable U := stronglyMeasurable_const.indicator hB
  have hUb (ω : Ω) : |U ω| ≤ 1 := by
    by_cases hω : ω ∈ B <;> simp [hU, hω]
  have hUi : Integrable U P := (integrable_const 1).indicator hB
  have hUp : Integrable (U ∘ p) π := h.measurePreserving.integrable_comp_of_integrable hUi
  set s : ℕ → ℝ≥0 := fun n ↦ t + 1 / (n + 1)
  have hst (n : ℕ) : t < s n := lt_add_of_pos_right _ Nat.one_div_pos_of_nat
  have hs : Antitone s := fun n k hnk ↦ by
    have := Nat.one_div_le_one_div (α := ℝ≥0) hnk
    exact add_le_add_right this t
  have hs0 : Tendsto s atTop (𝓝 t) := by
    simpa [s] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  have hinf : ⨅ n, 𝓕 (s n) = 𝓕.rightCont t := by
    rw [hF]
    refine le_antisymm (le_iInf₂ fun j hj ↦ ?_) (le_iInf fun n ↦ iInf₂_le (s n) (hst n))
    obtain ⟨n, hn⟩ := (hs0.eventually (gt_mem_nhds hj)).exists
    exact (iInf_le _ n).trans (𝓕.mono hn.le)
  obtain ⟨ns, hns, hae⟩ := exists_subseq_tendsto_ae_condExp_iInf (P := P)
    (𝓜 := fun n ↦ 𝓕 (s n)) (fun _ _ h ↦ 𝓕.mono (hs h)) (fun n ↦ 𝓕.le _) hUm hUb
  rw [hinf] at hae
  have hVp : Integrable (P[U | 𝓕.rightCont t] ∘ p) π :=
    h.measurePreserving.integrable_comp_of_integrable integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓗.rightCont.le t) hUp
    (fun _ _ _ ↦ hVp.integrableOn) (fun S hS _ ↦ ?_) ?_).symm
  swap
  · refine (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le ?_)).aestronglyMeasurable
    rw [hH, hF]
    exact le_iInf₂ fun j hj ↦ (MeasurableSpace.comap_mono (iInf₂_le j hj)).trans (h.comap_le j)
  have hZp (n : ℕ) : P[U | 𝓕 (s n)] ∘ p =ᵐ[π] π[U ∘ p | 𝓗 (s n)] :=
    (h.condExp_comp (s n) U hUi).symm
  have h1 : Tendsto (fun k ↦ ∫ ω in S, P[U | 𝓕 (s (ns k))] (p ω) ∂π) atTop
      (𝓝 (∫ ω in S, P[U | 𝓕.rightCont t] (p ω) ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ((1 : ℝ≥0) : ℝ))
      (fun k ↦ ?_) (integrable_const _) (fun k ↦ ae_restrict_of_ae ?_)
      (ae_restrict_of_ae (h.measurePreserving.quasiMeasurePreserving.ae hae))
    · exact (h.measurePreserving.integrable_comp_of_integrable integrable_condExp
        ).aestronglyMeasurable.restrict
    · refine h.measurePreserving.quasiMeasurePreserving.ae
        (p := fun ω ↦ ‖P[U | 𝓕 (s (ns k))] ω‖ ≤ ((1 : ℝ≥0) : ℝ)) ?_
      exact ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall fun ω ↦ by simpa using hUb ω)
  have h2 (n : ℕ) : ∫ ω in S, P[U | 𝓕 (s n)] (p ω) ∂π = ∫ ω in S, (U ∘ p) ω ∂π := by
    have hSn : MeasurableSet[𝓗 (s n)] S := by
      rw [hH] at hS
      exact (iInf₂_le (s n) (hst n) : ⨅ j > t, 𝓗 j ≤ 𝓗 (s n)) _ hS
    rw [← setIntegral_condExp (𝓗.le (s n)) hUp hSn]
    exact setIntegral_congr_ae (𝓗.le _ _ hSn) ((hZp n).mono fun _ h _ ↦ h)
  exact tendsto_nhds_unique h1 (by simp only [h2, tendsto_const_nhds])

/-- **Local martingales stay local martingales.** -/
theorem isLocalMartingale (h : IsImmersion p 𝓗 π 𝓕 P)
    (hM : IsLocalMartingale M 𝓕 P) : IsLocalMartingale (fun t ω ↦ M t (p ω)) 𝓗 π := by
  obtain ⟨τ, hτ, hm⟩ := hM
  refine ⟨fun n ω ↦ τ n (p ω), ⟨⟨fun n ↦ h.isStoppingTime (hτ.isStoppingTime n),
    h.measurePreserving.quasiMeasurePreserving.ae hτ.tendsto_top⟩,
    h.measurePreserving.quasiMeasurePreserving.ae hτ.mono⟩,
    fun n ↦ ⟨h.martingale (hm n).1, fun ω ↦ (hm n).2 (p ω)⟩⟩

/-- Continuous increasing processes stay such. -/
theorem isIncreasingProcess (h : IsImmersion p 𝓗 π 𝓕 P) (hA : IsIncreasingProcess 𝓕 A) :
    IsIncreasingProcess 𝓗 fun t ω ↦ A t (p ω) :=
  { adapted := h.stronglyAdapted hA.adapted
    zero := fun ω ↦ hA.zero (p ω)
    mono := fun ω ↦ hA.mono (p ω)
    continuous := fun ω ↦ hA.continuous (p ω)
    rightContinuous := fun ω ↦ (hA.continuous (p ω)).isRightContinuous }

/-- Brackets stay brackets. -/
theorem isLocalBracket (h : IsImmersion p 𝓗 π 𝓕 P)
    (hA : IsLocalBracket 𝓕 P M A) :
    IsLocalBracket 𝓗 π (fun t ω ↦ M t (p ω)) fun t ω ↦ A t (p ω) :=
  ⟨h.isIncreasingProcess hA.toIsIncreasingProcess, h.isLocalMartingale hA.localMartingale⟩

/-- Continuous processes of finite variation stay such. -/
theorem isFiniteVariationProcess (h : IsImmersion p 𝓗 π 𝓕 P)
    (hF : IsFiniteVariationProcess 𝓕 F) : IsFiniteVariationProcess 𝓗 fun t ω ↦ F t (p ω) :=
  { adapted := h.stronglyAdapted hF.adapted
    zero := fun ω ↦ hF.zero (p ω)
    boundedVariation := fun ω ↦ hF.boundedVariation (p ω)
    continuous := fun ω ↦ hF.continuous (p ω)
    cadlag := fun ω ↦ (hF.continuous (p ω)).isCadlag }

/-- **Semimartingale decompositions lift.** -/
theorem isSemimartingaleDecomposition (h : IsImmersion p 𝓗 π 𝓕 P)
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F) :
    IsSemimartingaleDecomposition 𝓗 π (fun t ω ↦ X t (p ω)) (fun t ω ↦ M t (p ω))
      fun t ω ↦ F t (p ω) :=
  ⟨h.isLocalMartingale hX.localMartingale, h.stronglyAdapted hX.adapted,
    fun ω ↦ hX.continuous (p ω), fun ω ↦ hX.zero (p ω),
    h.isFiniteVariationProcess hX.finiteVariation, fun t ω ↦ hX.eq_add t (p ω)⟩

end NNReal

end IsImmersion

end MathFinLib
