/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.VectorExponentialTotality
public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.Probability.Independence.InfinitePi

/-!
# A space with a Brownian family

Independent Brownian motions are a Brownian family for their joint natural filtration. The product
of copies of the Wiener space, one for each index, carries such a family. A further factor carries a
random variable with any given law that is known at time zero.

## Main results

* `isBrownianFamily_of_iIndepFun`: independent Brownian motions form a Brownian family.
* `exists_isBrownianFamily`: a space with a Brownian family, for each index type.
* `isPreBrownianReal_map_iff`, `iIndepFun_map_iff`: the two notions depend only on the law.
* `exists_isBrownianFamily_start`: a space with a Brownian family and a start with a given law.
* `exists_isPreBrownianReal_indepFun`: a complete space with a Brownian motion and an independent
  random variable with a given law.
* `IsBrownianFamily.map`: a Brownian family that factors through a map is one for the image measure.
* `IsBrownianFamily.map_prodMk_eq`: the joint law of a variable that is known at time zero and of
  the paths of a Brownian family.

## Tags

Brownian motion, independent family, product measure, image measure, natural filtration, MSC 60J65
-/

@[expose] public section

noncomputable section
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (natFiltration)
open scoped NNReal ENNReal

universe v

/-- Two independent random variables, as a family indexed by `Bool`. -/
theorem iIndepFun_bool {Ω : Type*} {β : Bool → Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {mβ : ∀ b, MeasurableSpace (β b)} {X : ∀ b, Ω → β b}
    (h : IndepFun (X true) (X false) P) : iIndepFun X P := by
  refine (iIndepFun_iff _ _ _).2 fun s f H ↦ ?_
  have hs : ∀ s : Finset Bool, s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = {true, false} := by decide
  rcases hs s with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · have h := (Indep_iff _ _ _).1 ((IndepFun_iff_Indep _ _ _).1 h) (f true) (f false)
      (H true (by simp)) (H false (by simp))
    have e : ⋂ b, f b = f true ∩ f false := iInf_bool_eq
    simpa [e] using h

/-- **Independent Brownian motions are a Brownian family** for their joint natural filtration. -/
theorem isBrownianFamily_of_iIndepFun {Ω J : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : J → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsPreBrownianReal (B j) P)
    (hm : ∀ j t, Measurable (B j t)) (hi : iIndepFun (fun j ω t ↦ B j t ω) P) :
    IsBrownianFamily B (jointNatFiltration hm) P where
  law := hB
  adapted j t := by
    rw [jointNatFiltration_apply]
    exact (Filtration.stronglyAdapted_natural (fun t ↦ (hm j t).stronglyMeasurable) t).mono
      (le_iSup (fun j ↦ natFiltration (hm j) t) j)
  paths_independent := hi
  future_independent s := by
    -- the past and the future of each member, as one family over `J × Bool`
    let F : Bool → (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun b w u ↦
      if b then w (s + u) - w s else w (min u s)
    have hF (b : Bool) : Measurable (F b) := by
      cases b
      · exact measurable_pi_iff.2 fun u ↦ measurable_pi_apply _
      · exact measurable_pi_iff.2 fun u ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    let X : J → Bool → Ω → ℝ≥0 → ℝ := fun j b ω ↦ F b fun t ↦ B j t ω
    have hpath (j : J) : Measurable fun ω t ↦ B j t ω := measurable_pi_iff.2 (hm j)
    have hX (j : J) (b : Bool) : Measurable (X j b) := (hF b).comp (hpath j)
    have hpast (j : J) : MeasurableSpace.comap (X j false) inferInstance ≤ natFiltration (hm j) s :=
      let : MeasurableSpace Ω := natFiltration (hm j) s
      (measurable_pi_iff.2 fun u ↦ ((Filtration.stronglyAdapted_natural
        (fun t ↦ (hm j t).stronglyMeasurable) (min u s)).mono
          ((natFiltration (hm j)).mono (min_le_right u s))).measurable).comap_le
    have hind : iIndepFun (fun (p : J × Bool) ω ↦ X p.1 p.2 ω) P := by
      refine iIndepFun_uncurry' (X := X) hX
        (hi.comp (fun _ w b ↦ F b w) fun _ ↦ measurable_pi_iff.2 hF) fun j ↦
          iIndepFun_bool ?_
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (shift_indep_natural (hB j) (hm j) s) (hpast j)
    have hdisj : Disjoint {p : J × Bool | p.2 = false} {p | p.2 = true} :=
      disjoint_left.2 fun p h1 h2 ↦ by simp_all
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indep_iSup_of_disjoint
        (m := fun p : J × Bool ↦ MeasurableSpace.comap (X p.1 p.2) inferInstance)
        (fun p ↦ (hX p.1 p.2).comap_le) hind hdisj) ?_) ?_
    · exact (MeasurableSpace.comap_process_pi fun j ↦ X j true).trans_le
        (iSup_le fun j ↦ le_iSup₂_of_le (j, true) rfl le_rfl)
    · rw [jointNatFiltration_apply]
      refine iSup_le fun j ↦ ?_
      refine le_trans ?_ (le_iSup₂_of_le (j, false) rfl le_rfl)
      refine iSup₂_le fun u hu ↦ ?_
      have h1 : Measurable[MeasurableSpace.comap (X j false) inferInstance] (B j u) := by
        have h2 := (measurable_pi_apply u).comp (comap_measurable (X j false))
        have e : (fun w : ℝ≥0 → ℝ ↦ w u) ∘ X j false = B j u := by
          funext ω
          change B j (min u s) ω = B j u ω
          rw [min_eq_left hu]
        rwa [e] at h2
      convert h1.comap_le

/-- **Every index type has a Brownian family** with continuous paths from zero on some probability
space. -/
theorem exists_isBrownianFamily (J : Type v) :
    ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (W : J → ℝ≥0 → Ω' → ℝ),
      IsBrownianFamily W 𝓖 Q ∧ (∀ j ω, Continuous fun t ↦ W j t ω) ∧ ∀ j ω, W j 0 ω = 0 := by
  -- the Brownian path less its value at zero, which is almost surely zero
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t w ↦ brownian t w - brownian 0 w
  have hXm (t : ℝ≥0) : Measurable (X t) := (measurable_brownian t).sub (measurable_brownian 0)
  have hX : IsPreBrownianReal X gaussianLimit := by
    have := isBrownianReal_brownian.toIsPreBrownianReal.shift 0
    simpa only [zero_add] using this
  let W : J → ℝ≥0 → (J → ℝ≥0 → ℝ) → ℝ := fun j t w ↦ X t (w j)
  have hWm (j : J) (t : ℝ≥0) : Measurable (W j t) := (hXm t).comp (measurable_pi_apply j)
  refine ⟨J → ℝ≥0 → ℝ, inferInstance, Measure.infinitePi fun _ ↦ gaussianLimit, inferInstance,
    jointNatFiltration hWm, W, isBrownianFamily_of_iIndepFun (fun j ↦ ?_) hWm ?_, fun j w ↦ ?_,
    fun j w ↦ sub_self _⟩
  · exact ((hX.hasLaw_gaussianLimit (measurable_pi_iff.2 hXm).aemeasurable).comp
      (measurePreserving_eval_infinitePi (fun _ : J ↦ gaussianLimit) j).hasLaw).IsPreBrownianReal
  · exact iIndepFun_infinitePi (X := fun _ w t ↦ X t w) fun _ ↦ measurable_pi_iff.2 hXm
  · exact (continuous_brownian (w j)).sub continuous_const

/-! ### Image measures -/

section Map

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {Φ : Ω → Ω'}

/-- Being pre-Brownian depends only on the law. -/
theorem isPreBrownianReal_map_iff (hΦ : Measurable Φ) {X : ℝ≥0 → Ω' → ℝ}
    (hX : ∀ t, Measurable (X t)) :
    IsPreBrownianReal X (P.map Φ) ↔ IsPreBrownianReal (fun t ω ↦ X t (Φ ω)) P := by
  have hm (I : Finset ℝ≥0) : Measurable fun ω ↦ I.restrict (X · ω) :=
    measurable_pi_iff.2 fun i ↦ hX i
  have he (I : Finset ℝ≥0) : (P.map Φ).map (fun ω ↦ I.restrict (X · ω)) =
      P.map fun ω ↦ I.restrict (X · (Φ ω)) := Measure.map_map (hm I) hΦ
  exact ⟨fun h ↦ ⟨fun I ↦ ⟨((hm I).comp hΦ).aemeasurable, (he I).symm.trans (h.hasLaw I).map_eq⟩⟩,
    fun h ↦ ⟨fun I ↦ ⟨(hm I).aemeasurable, (he I).trans (h.hasLaw I).map_eq⟩⟩⟩

/-- Independence of a family depends only on the law. -/
theorem iIndepFun_map_iff {ι : Type*} {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)}
    (hΦ : Measurable Φ) {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (P.map Φ) ↔ iIndepFun (fun i ω ↦ f i (Φ ω)) P := by
  simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
  refine forall₃_congr fun S s hs ↦ ?_
  rw [Measure.map_apply hΦ (S.measurableSet_biInter fun i hi ↦ hf i (hs i hi)), preimage_iInter₂]
  refine Eq.congr rfl (Finset.prod_congr rfl fun i hi ↦ ?_)
  rw [Measure.map_apply hΦ (hf i (hs i hi))]
  rfl

end Map

/-! ### A start with a given law -/

universe u

/-- **A Brownian family and a start.** For each index type and each probability measure `μ₀` some
probability space carries a Brownian family with continuous paths and, at time zero of its
filtration, a random variable with law `μ₀`. -/
theorem exists_isBrownianFamily_start (J : Type v) {E : Type u} [MeasurableSpace E]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] :
    ∃ (Ω' : Type max u v) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (W : J → ℝ≥0 → Ω' → ℝ) (ξ : Ω' → E),
      IsBrownianFamily W 𝓖 Q ∧ (∀ j ω, Continuous fun t ↦ W j t ω) ∧ Measurable[𝓖 0] ξ ∧
        Q.map ξ = μ₀ := by
  obtain ⟨Ω', _, Q, _, 𝓖, W, hW, hWc, -⟩ := exists_isBrownianFamily J
  have hWm (j : J) (t : ℝ≥0) : Measurable (W j t) :=
    (hW.adapted j t).measurable.mono (𝓖.le t) le_rfl
  have hsnd : (μ₀.prod Q).map Prod.snd = Q := (measurePreserving_snd (μ := μ₀) (ν := Q)).map_eq
  let W' : J → ℝ≥0 → E × Ω' → ℝ := fun j t p ↦ W j t p.2
  have hWm' (j : J) (t : ℝ≥0) : Measurable (W' j t) := (hWm j t).comp measurable_snd
  have h1 : IsBrownianFamily W' (jointNatFiltration hWm') (μ₀.prod Q) :=
    isBrownianFamily_of_iIndepFun
      (fun j ↦ (isPreBrownianReal_map_iff measurable_snd (hWm j)).1 (by rw [hsnd]; exact hW.law j))
      hWm'
      ((iIndepFun_map_iff measurable_snd fun j ↦ measurable_pi_iff.2 (hWm j)).1
        (by rw [hsnd]; exact hW.paths_independent))
  -- the family is a function of the second coordinate, the start is the first one
  have hle : ⨆ t, (jointNatFiltration hWm' t : MeasurableSpace (E × Ω')) ≤
      MeasurableSpace.comap Prod.snd inferInstance := by
    refine iSup_le fun t ↦ ?_
    rw [jointNatFiltration_apply]
    refine iSup_le fun j ↦ iSup₂_le fun s _ ↦ ?_
    exact ((hWm j s).comp (comap_measurable (Prod.snd : E × Ω' → Ω'))).comap_le
  have h2 : Indep (MeasurableSpace.comap (Prod.fst : E × Ω' → E) inferInstance)
      (⨆ t, jointNatFiltration hWm' t) (μ₀.prod Q) :=
    indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1
      (indepFun_prod (μ := μ₀) (ν := Q) measurable_id measurable_id)) hle
  refine ⟨E × Ω', inferInstance, μ₀.prod Q, inferInstance, _, W', Prod.fst,
    h1.sup_const measurable_fst.comap_le h2, fun j p ↦ hWc j p.2, ?_,
    (measurePreserving_fst (μ := μ₀) (ν := Q)).map_eq⟩
  exact (comap_measurable (Prod.fst : E × Ω' → E)).mono
    (le_sup_right (a := jointNatFiltration hWm' 0)) le_rfl

/-! ### Image of a family, and its law -/

namespace FilteredIto.CommonNoise.IsBrownianFamily

variable {Ω Ω' J : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {Φ : Ω → Ω'} {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
  {B : J → ℝ≥0 → Ω → ℝ} {B' : J → ℝ≥0 → Ω' → ℝ}

/-- The measure of a Brownian family is a probability measure. -/
theorem isProbabilityMeasure (h : IsBrownianFamily B ℱ P) : IsProbabilityMeasure P :=
  h.paths_independent.isProbabilityMeasure

/-- Each time of each component is a random variable. -/
theorem measurable (h : IsBrownianFamily B ℱ P) (j : J) (t : ℝ≥0) : Measurable (B j t) :=
  (h.adapted j t).measurable.mono (ℱ.le t) le_rfl

/-- A Brownian family that factors through `Φ` is a Brownian family for the image measure. The
filtration there may be any that `Φ` pulls back into the given one. -/
theorem map (h : IsBrownianFamily (fun j t ω ↦ B' j t (Φ ω)) ℱ P) (hΦ : Measurable Φ)
    (hℱ : ∀ t, Measurable[ℱ t, ℱ' t] Φ) (hB' : ∀ j, StronglyAdapted ℱ' (B' j)) :
    IsBrownianFamily B' ℱ' (P.map Φ) where
  law j := (isPreBrownianReal_map_iff hΦ fun t ↦ ((hB' j t).mono (ℱ'.le t)).measurable).2 (h.law j)
  adapted := hB'
  paths_independent := (iIndepFun_map_iff hΦ fun j ↦ measurable_pi_iff.2 fun t ↦
    ((hB' j t).mono (ℱ'.le t)).measurable).2 h.paths_independent
  future_independent s := by
    have hm : Measurable fun ω j u ↦ B' j (s + u) ω - B' j s ω :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun u ↦
        ((hB' j _).mono (ℱ'.le _)).measurable.sub ((hB' j _).mono (ℱ'.le _)).measurable
    rw [Indep_iff]
    rintro A _ hA ⟨C, hC, rfl⟩
    rw [Measure.map_apply hΦ ((ℱ'.le s _ hA).inter (hm hC)), Measure.map_apply hΦ (ℱ'.le s _ hA),
      Measure.map_apply hΦ (hm hC)]
    exact (Indep_iff _ _ _).1 (h.future_independent s) _ _ (hℱ s hA) ⟨C, hC, rfl⟩

/-- A Brownian family starts from zero. -/
theorem ae_zero_eq_zero [Countable J] (h : IsBrownianFamily B ℱ P) : ∀ᵐ ω ∂P, ∀ j, B j 0 ω = 0 :=
  ae_all_iff.2 fun j ↦ (h.law j).eval_zero_ae_eq_zero

/-- The joint law of all paths of a Brownian family. -/
theorem map_paths_eq (h : IsBrownianFamily B ℱ P) :
    P.map (fun ω j t ↦ B j t ω) = Measure.infinitePi fun _ ↦ gaussianLimit := by
  have hm (j : J) : Measurable fun ω t ↦ B j t ω := measurable_pi_iff.2 (h.measurable j)
  rw [h.paths_independent.map_fun_eq_infinitePi_map₀ (measurable_pi_iff.2 hm).aemeasurable]
  congr with j : 1
  exact ((h.law j).hasLaw_gaussianLimit (hm j).aemeasurable).map_eq

/-- What is known at time zero is independent of all paths. -/
theorem indepFun_paths_of_measurable_zero [Countable J] {E : Type*} {mE : MeasurableSpace E}
    (h : IsBrownianFamily B ℱ P) {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) :
    IndepFun ξ (fun ω j t ↦ B j t ω) P := by
  have h' : IndepFun ξ (fun ω j u ↦ B j (0 + u) ω - B j 0 ω) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (h.future_independent 0) hξ.comap_le
  refine h'.congr .rfl ?_
  filter_upwards [h.ae_zero_eq_zero] with ω hω
  simp [hω]

/-- The joint law of a variable that is known at time zero and of all paths. -/
theorem map_prodMk_eq [Countable J] {E : Type*} {mE : MeasurableSpace E}
    (h : IsBrownianFamily B ℱ P) {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) :
    P.map (fun ω ↦ (ξ ω, fun j t ↦ B j t ω)) =
      (P.map ξ).prod (Measure.infinitePi fun _ ↦ gaussianLimit) := by
  have := h.isProbabilityMeasure
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hξ.mono (ℱ.le 0) le_rfl).aemeasurable
    (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 (h.measurable j)).aemeasurable).1
    (h.indepFun_paths_of_measurable_zero hξ), h.map_paths_eq]

end FilteredIto.CommonNoise.IsBrownianFamily

/-! ### A Brownian motion and an independent source -/

/-- **A Brownian motion and an independent source on one complete space.** For every probability
measure `μ` there are a complete probability space, a Brownian motion `W` with continuous paths and
a random variable with law `μ` that is independent of the paths of `W`. The space is the completion
of the one of `exists_isBrownianFamily_start`. -/
theorem exists_isPreBrownianReal_indepFun {E : Type u} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : P.IsComplete) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → E),
      IsPreBrownianReal W P ∧ (∀ t, Measurable (W t)) ∧ (∀ ω, Continuous (W · ω)) ∧
        MeasurePreserving ξ P μ ∧ IndepFun (fun ω t ↦ W t ω) ξ P := by
  obtain ⟨Ω', _, Q, hQ, 𝓖, W, ξ, hW, hWc, hξ, hξμ⟩ := exists_isBrownianFamily_start Unit μ
  have hξm : Measurable ξ := hξ.mono (𝓖.le 0) le_rfl
  set P := Q.completion
  have hP : IsProbabilityMeasure P := ⟨measure_univ (μ := Q)⟩
  set φ : NullMeasurableSpace Ω' Q → Ω' := id
  have hφ : MeasurePreserving φ P Q := by
    have hm : Measurable φ := fun s hs ↦ hs.nullMeasurableSet
    exact ⟨hm, Measure.ext fun s hs ↦ Measure.map_apply hm hs⟩
  have hind : IndepFun (fun ω t ↦ W () t ω) ξ Q :=
    ((hW.indepFun_paths_of_measurable_zero hξ).comp measurable_id (measurable_pi_apply ())).symm
  refine ⟨_, _, P, hP, inferInstance, fun t ω ↦ W () t (φ ω), fun ω ↦ ξ (φ ω),
    ⟨fun I ↦ ((hW.law ()).hasLaw I).comp hφ.hasLaw⟩,
    fun t ↦ (hW.measurable () t).comp hφ.measurable, fun ω ↦ hWc () (φ ω),
    (show MeasurePreserving ξ Q μ from ⟨hξm, hξμ⟩).comp hφ, ?_⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  exact fun s t hs ht ↦ hind s t hs ht

end MathFinLib
