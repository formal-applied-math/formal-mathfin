/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.NormalQuantile
public import Mathlib.Algebra.Order.Star.Real

/-!
# Independence of a function family survives reindexing

Independence of a function from a family survives dropping coordinates from the family's
index: if `F` is independent of an `ℕ`-indexed family `ε`, it stays independent of the family
seen on its first `m` indices only. Mathlib's reindexing lemma `iIndepFun.precomp` covers
families of functions; this module carries the two-block statement (`F ⟂ᵢ ε`) that form,
with the measurable-representative bridging it needs.

## Main results

* `indepFun_finRestrict`: if `F` is independent of the `ℕ`-indexed family `ε`, it is
  independent of the family restricted to the first `m` indices.

## Tags

independence, random variables, reindexing, restriction, MSC 60G07, JEL C02
-/


@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Independence of a two-block family survives the restriction of the second block to its
first `m` coordinates.** The `Fin m`-indexed family is the `ℕ`-indexed one reindexed along the
injection `Fin.val`, so the joint law of the restricted pair is the pushforward of the joint
law of the full pair. -/
theorem indepFun_finRestrict {F : Ω → ℝ} {ε : ℕ → Ω → ℝ}
    (hF : AEMeasurable F P) (hε : ∀ i, AEMeasurable (ε i) P)
    (hFε : F ⟂ᵢ[P] fun (ω : Ω) (i : ℕ) ↦ ε i ω) (m : ℕ) :
    F ⟂ᵢ[P] fun (ω : Ω) (i : Fin m) ↦ ε (i : ℕ) ω := by
  obtain ⟨F', hF'm, hF'ae⟩ := id hF
  choose W hWm hWae using fun i : ℕ ↦ hε i
  have hWaeF : (fun (ω : Ω) (i : ℕ) ↦ ε i ω) =ᵐ[P] fun (ω : Ω) (i : ℕ) ↦ W i ω := by
    filter_upwards [(ae_all_iff).2 hWae] with ω h
    exact funext fun i ↦ h i
  have hWaeF' : (fun (ω : Ω) (i : Fin m) ↦ ε (i : ℕ) ω) =ᵐ[P]
      fun (ω : Ω) (i : Fin m) ↦ W (i : ℕ) ω := by
    filter_upwards [(ae_all_iff).2 fun i ↦ hWae (i : ℕ)] with ω h
    exact funext fun i ↦ h i
  have hUv : Measurable (fun (ω : Ω) (i : ℕ) ↦ W i ω) := Measurable.of_eval hWm
  have hUv' : Measurable (fun (ω : Ω) (i : Fin m) ↦ W (i : ℕ) ω) :=
    Measurable.of_eval fun i ↦ hWm (i : ℕ)
  have hpair : (fun (ω : Ω) ↦ (F ω, fun (i : ℕ) ↦ ε i ω)) =ᵐ[P]
      fun (ω : Ω) ↦ (F' ω, fun (i : ℕ) ↦ W i ω) := by
    filter_upwards [hF'ae, hWaeF] with ω h1 h2
    simp [h1, h2]
  have hpair' : (fun (ω : Ω) ↦ (F ω, fun (i : Fin m) ↦ ε (i : ℕ) ω)) =ᵐ[P]
      fun (ω : Ω) ↦ (F' ω, fun (i : Fin m) ↦ W (i : ℕ) ω) := by
    filter_upwards [hF'ae, hWaeF'] with ω h1 h2
    simp [h1, h2]
  have hcomp : ∀ i : Fin m, Measurable fun p : ℝ × (ℕ → ℝ) ↦ p.2 (i : ℕ) := fun i ↦
    (measurable_pi_apply (i : ℕ)).comp measurable_snd
  have hdrop : Measurable fun p : ℝ × (ℕ → ℝ) ↦ (p.1, fun i : Fin m ↦ p.2 (i : ℕ)) :=
    Measurable.prodMk measurable_fst (Measurable.of_eval hcomp)
  have hdrop2 : Measurable (fun (v : ℕ → ℝ) (i : Fin m) ↦ v (i : ℕ)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hc1 : (fun (ω : Ω) ↦ (F' ω, fun (i : Fin m) ↦ W (i : ℕ) ω)) =
      (fun (p : ℝ × (ℕ → ℝ)) ↦ (p.1, fun i : Fin m ↦ p.2 (i : ℕ))) ∘
        (fun (ω : Ω) ↦ (F' ω, fun (i : ℕ) ↦ W i ω)) := rfl
  have hc2 : (fun (ω : Ω) (i : Fin m) ↦ W (i : ℕ) ω) =
      (fun (v : ℕ → ℝ) (i : Fin m) ↦ v (i : ℕ)) ∘ (fun (ω : Ω) (i : ℕ) ↦ W i ω) := rfl
  have hpm : Prod.map id (fun (v : ℕ → ℝ) (i : Fin m) ↦ v (i : ℕ))
      = fun (p : ℝ × (ℕ → ℝ)) ↦ (p.1, fun i : Fin m ↦ p.2 (i : ℕ)) := rfl
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hF (AEMeasurable.of_eval hε)).1 hFε
  rw [Measure.map_congr hpair, Measure.map_congr hF'ae, Measure.map_congr hWaeF] at hjoint
  rw [indepFun_iff_map_prod_eq_prod_map_map hF (AEMeasurable.of_eval fun i : Fin m ↦ hε (i : ℕ)),
    Measure.map_congr hpair', Measure.map_congr hF'ae, Measure.map_congr hWaeF', hc1,
    ← Measure.map_map hdrop (hF'm.prodMk hUv), hjoint, hc2,
    ← Measure.map_map hdrop2 hUv, ← hpm,
    ← Measure.map_prod_map (Measure.map F' P)
      (Measure.map (fun (ω : Ω) (i : ℕ) ↦ W i ω) P) measurable_id hdrop2]
  rw [Measure.map_id]

end MathFinLib
