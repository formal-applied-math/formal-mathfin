/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.VectorExponentialTotality
public import Mathlib.Probability.Independence.InfinitePi

/-!
# A space with a Brownian family

Independent Brownian motions are a Brownian family for their joint natural filtration. The product
of copies of the Wiener space, one for each index, carries such a family.

## Main results

* `isBrownianFamily_of_iIndepFun`: independent Brownian motions form a Brownian family.
* `exists_isBrownianFamily`: a space with a Brownian family, for each index type.

## Tags

Brownian motion, independent family, product measure, natural filtration, MSC 60J65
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

end MathFinLib
