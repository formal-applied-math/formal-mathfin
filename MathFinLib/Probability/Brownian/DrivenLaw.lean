/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
public import MathFinLib.Probability.Brownian.PathFiltration
public import MathFinLib.Probability.Dependence.PathwiseUniqueness

/-!
# The Yamada–Watanabe theorem on path space

A weak solution of an equation driven by a Brownian family gives a law of (solution, driver) on
`C(ℝ≥0, E) × C(ℝ≥0, J → ℝ)`. Let `S` be a set of such laws, for example all of them for one
equation. Suppose that two solutions of `S` for the same driver on one filtered space, with the
same start, agree. Then a law of `S` is determined by the law of the start, and every solution is
`F (X₀, W)` for a measurable `F` that is adapted up to null sets. A solution exists on every
filtered space that has the null sets at time zero, a start with the right law, known at time zero,
and a Brownian family.

This is the theorem of `Probability/Dependence/PathwiseUniqueness` for the input `(X₀, W)`. The
start is known at time zero and the Brownian family has increments that are independent of the past,
so a law is compatible with this input exactly when `W` is a Brownian family for the filtration of
`(X, W)`.

The equation itself plays no role. `E` is any Polish space, and the driver may have countably many
components.

## Main definitions

* `IsDrivenBy 𝓧 μ`: under `μ`, the second coordinate is a Brownian family for the filtration of the
  pair.
* `PathwiseUniqueFromStart S`
* `startFiltration E J`: the filtration of the input `(X₀, W)`.

## Main results

* `IsCompatible.isBrownianFamily`, `IsCompatible.of_isBrownianFamily`: compatible laws and Brownian
  families.
* `PathwiseUniqueFromStart.ae_eq`: pathwise uniqueness on path space gives it on every filtered
  probability space.
* `PathwiseUniqueFromStart.eq_of_map_start_eq`: uniqueness in law.
* `PathwiseUniqueFromStart.exists_strong`: every solution is a strong one.
* `PathwiseUniqueFromStart.exists_solution`: solutions on every filtered space with a start and a
  Brownian family.

## References

* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]
* [T. G. Kurtz, *Weak and strong solutions of general stochastic models*][Kurtz2014], Section 2
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.3.D

## Tags

Yamada–Watanabe theorem, compatibility, pathwise uniqueness, uniqueness in law, strong solution,
path space, MSC 60H10, MSC 60J65
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open scoped NNReal ENNReal

namespace MathFinLib

/-! ### Compatible laws and Brownian families -/

section Compatible

variable {𝕏 𝕐 J : Type*} {mX : MeasurableSpace 𝕏} {mY : MeasurableSpace 𝕐} {B : J → ℝ≥0 → 𝕐 → ℝ}
  {𝓧 : Filtration ℝ≥0 mX} {𝓨 : Filtration ℝ≥0 mY} {μ : Measure (𝕏 × 𝕐)}

/-- For a compatible law, a Brownian family of the input stays one when `X` is observed too. -/
theorem IsCompatible.isBrownianFamily (h : IsCompatible 𝓧 𝓨 μ) (hB : IsBrownianFamily B 𝓨 μ.snd) :
    IsBrownianFamily (fun j t p ↦ B j t p.2) (prodFiltration 𝓧 𝓨) μ where
  law j := (isPreBrownianReal_map_iff measurable_snd (hB.measurable j)).1 (hB.law j)
  adapted j t := (hB.adapted j t).comp_measurable (@measurable_snd _ _ (𝓧 t) (𝓨 t))
  paths_independent := (iIndepFun_map_iff measurable_snd fun j ↦
    measurable_pi_iff.2 (hB.measurable j)).1 hB.paths_independent
  future_independent s := by
    have := hB.isProbabilityMeasure
    have : IsProbabilityMeasure μ := ⟨by rw [← Measure.snd_univ, measure_univ]⟩
    have hle : MeasurableSpace.comap (fun y (j : J) (u : ℝ≥0) ↦ B j (s + u) y - B j s y)
        inferInstance ≤ mY :=
      (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun u ↦
        (hB.measurable j _).sub (hB.measurable j _)).comap_le
    have := h.indep hle (hB.future_independent s)
    rwa [MeasurableSpace.comap_comp] at this

/-- A Brownian family of the input for the filtration of `(X, Y)` is one for that of `Y`. -/
theorem isBrownianFamily_snd
    (hB : IsBrownianFamily (fun j t p ↦ B j t p.2) (prodFiltration 𝓧 𝓨) μ) :
    IsBrownianFamily B 𝓨 μ.snd := by
  have := hB.isProbabilityMeasure
  obtain ⟨⟨x, -⟩⟩ := μ.nonempty_of_neZero
  exact hB.map measurable_snd (fun t ↦ @measurable_snd _ _ (𝓧 t) (𝓨 t)) fun j t ↦
    (hB.adapted j t).comp_measurable (@measurable_prodMk_left _ _ (𝓧 t) (𝓨 t) x)

/-- If at each time `t` the input is known from what `𝓨 t` knows and the increments of `B` after
`t`, then a law under which `B` is a Brownian family for the filtration of `(X, Y)` is
compatible. -/
theorem IsCompatible.of_isBrownianFamily
    (hgen : ∀ t, mY ≤ 𝓨 t ⊔
      MeasurableSpace.comap (fun y (j : J) (u : ℝ≥0) ↦ B j (t + u) y - B j t y) inferInstance)
    (hB : IsBrownianFamily (fun j t p ↦ B j t p.2) (prodFiltration 𝓧 𝓨) μ) :
    IsCompatible 𝓧 𝓨 μ := by
  have := hB.isProbabilityMeasure
  have hB' := isBrownianFamily_snd hB
  refine .of_indep (fun t ↦ (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun u ↦
    (hB'.measurable j _).sub (hB'.measurable j _)).comap_le) hgen fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact hB.future_independent t

end Compatible

/-! ### The input: a start and a Brownian family -/

section Input

variable {J : Type*} [Countable J]

/-- A map into the paths with values in `J → ℝ` is measurable if its coordinates are. -/
theorem measurable_driver {Ω : Type*} {mΩ : MeasurableSpace Ω} {W : Ω → C(ℝ≥0, J → ℝ)}
    (h : ∀ j t, Measurable fun ω ↦ W ω t j) : Measurable W :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ measurable_pi_iff.2 fun j ↦ h j t

/-- The filtration of the input: the start is known at time zero, and the driving path up to `t`
is known at `t`. -/
def startFiltration (E J : Type*) [MeasurableSpace E] [Countable J] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (E × C(ℝ≥0, J → ℝ))) :=
  prodFiltration (Filtration.const ℝ≥0 inferInstance le_rfl) (pathFiltration (J → ℝ))

/-- A driving path is known from its part up to `t` and its increments after `t`. -/
theorem le_pathFiltration_sup (t : ℝ≥0) :
    (inferInstance : MeasurableSpace C(ℝ≥0, J → ℝ)) ≤ pathFiltration (J → ℝ) t ⊔
      MeasurableSpace.comap (fun w (j : J) (u : ℝ≥0) ↦ w (t + u) j - w t j) inferInstance := by
  set 𝒢 : MeasurableSpace C(ℝ≥0, J → ℝ) :=
    MeasurableSpace.comap (fun w (j : J) (u : ℝ≥0) ↦ w (t + u) j - w t j) inferInstance
  have h₁ {s : ℝ≥0} (hs : s ≤ t) (j : J) :
      Measurable[pathFiltration (J → ℝ) t ⊔ 𝒢] fun w : C(ℝ≥0, J → ℝ) ↦ w s j :=
    ((measurable_pi_apply j).comp (measurable_eval_pathFiltration hs)).mono le_sup_left le_rfl
  have h₂ (u : ℝ≥0) (j : J) :
      Measurable[pathFiltration (J → ℝ) t ⊔ 𝒢] fun w : C(ℝ≥0, J → ℝ) ↦ w (t + u) j - w t j :=
    ((measurable_pi_apply u).comp ((measurable_pi_apply j).comp (comap_measurable
      fun (w : C(ℝ≥0, J → ℝ)) (j : J) (u : ℝ≥0) ↦ w (t + u) j - w t j))).mono
      le_sup_right le_rfl
  have hid : Measurable[pathFiltration (J → ℝ) t ⊔ 𝒢, ContinuousMap.measurableSpace]
      fun w : C(ℝ≥0, J → ℝ) ↦ w := by
    refine @measurable_driver J _ _ (pathFiltration (J → ℝ) t ⊔ 𝒢) _ fun j s ↦ ?_
    rcases le_total s t with hs | hs
    · exact h₁ hs j
    · obtain ⟨u, rfl⟩ := exists_add_of_le hs
      have he : (fun w : C(ℝ≥0, J → ℝ) ↦ w (t + u) j) =
          (fun w ↦ w t j) + fun w ↦ w (t + u) j - w t j := by
        ext w
        exact (add_sub_cancel _ _).symm
      rw [he]
      exact (h₁ le_rfl j).add (h₂ u j)
  exact fun A hA ↦ hid hA

/-- The input is known from the start, the driving path up to `t` and its increments after `t`. -/
theorem le_startFiltration_sup {E : Type*} [mE : MeasurableSpace E] (t : ℝ≥0) :
    (inferInstance : MeasurableSpace (E × C(ℝ≥0, J → ℝ))) ≤ startFiltration E J t ⊔
      MeasurableSpace.comap (fun y (j : J) (u : ℝ≥0) ↦ y.2 (t + u) j - y.2 t j) inferInstance := by
  refine (sup_le_sup_left (MeasurableSpace.comap_mono (le_pathFiltration_sup t)) _).trans ?_
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, ← sup_assoc]
  exact le_rfl

/-- The joint law of a start and a Brownian family is determined by the law of the start. -/
theorem map_start_driver_congr {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {mE : MeasurableSpace E} {P : Measure Ω} {P' : Measure Ω'}
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {ξ : Ω → E} {ξ' : Ω' → E}
    {W : Ω → C(ℝ≥0, J → ℝ)} {W' : Ω' → C(ℝ≥0, J → ℝ)}
    (hW : IsBrownianFamily (fun j t ω ↦ W ω t j) ℱ P)
    (hW' : IsBrownianFamily (fun j t ω ↦ W' ω t j) ℱ' P') (hξ : Measurable[ℱ 0] ξ)
    (hξ' : Measurable[ℱ' 0] ξ') (h : P.map ξ = P'.map ξ') :
    P.map (fun ω ↦ (ξ ω, W ω)) = P'.map (fun ω ↦ (ξ' ω, W' ω)) := by
  -- the coordinates of a path, as a map that generates the σ-algebra
  let c : E × C(ℝ≥0, J → ℝ) → E × (J → ℝ≥0 → ℝ) := fun y ↦ (y.1, fun j t ↦ y.2 t j)
  have hev (j : J) (t : ℝ≥0) : Measurable fun w : C(ℝ≥0, J → ℝ) ↦ w t j :=
    (measurable_pi_apply j).comp (ContinuousMap.measurable_eval t)
  have hc : Measurable c := measurable_fst.prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun t ↦ (hev j t).comp measurable_snd)
  have hcomap : (inferInstance : MeasurableSpace (E × C(ℝ≥0, J → ℝ))) ≤
      MeasurableSpace.comap c inferInstance := by
    have h' : Measurable[MeasurableSpace.comap c inferInstance] c := comap_measurable c
    refine sup_le (measurable_fst.comp h').comap_le (Measurable.comap_le ?_)
    exact @measurable_driver _ _ _ (MeasurableSpace.comap c inferInstance) _ fun j t ↦
      (measurable_pi_apply t).comp ((measurable_pi_apply j).comp (measurable_snd.comp h'))
  have hm : Measurable fun ω ↦ (ξ ω, W ω) :=
    (hξ.mono (ℱ.le 0) le_rfl).prodMk (measurable_driver hW.measurable)
  have hm' : Measurable fun ω ↦ (ξ' ω, W' ω) :=
    (hξ'.mono (ℱ'.le 0) le_rfl).prodMk (measurable_driver hW'.measurable)
  have he : (P.map fun ω ↦ (ξ ω, W ω)).map c = (P'.map fun ω ↦ (ξ' ω, W' ω)).map c := by
    rw [Measure.map_map hc hm, Measure.map_map hc hm']
    exact (hW.map_prodMk_eq hξ).trans (h ▸ (hW'.map_prodMk_eq hξ').symm)
  ext A hA
  obtain ⟨C, hC, rfl⟩ := hcomap _ hA
  rw [← Measure.map_apply hc hC, he, Measure.map_apply hc hC]

end Input

/-! ### Laws of (solution, Brownian family) on path space -/

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [mE : MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Countable J] {S : Set (Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ)))}

/-- The second coordinate of `𝕏 × C(ℝ≥0, J → ℝ)` is a Brownian family for the filtration that
`𝓧` and the canonical filtration generate. -/
def IsDrivenBy {𝕏 : Type*} {mX : MeasurableSpace 𝕏} (𝓧 : Filtration ℝ≥0 mX)
    (μ : Measure (𝕏 × C(ℝ≥0, J → ℝ))) : Prop :=
  IsBrownianFamily (fun j t p ↦ p.2 t j) (prodFiltration 𝓧 (pathFiltration (J → ℝ))) μ

/-- *Pathwise uniqueness* for a set `S` of laws of (solution, Brownian family), in the usual form:
two solutions for the same Brownian family, on one filtered probability space, with the same start,
agree. By `PathwiseUniqueFromStart.ae_eq` it is enough to have this for laws on path space. (A
measure with a Brownian family is a probability measure, so this needs no hypothesis.) -/
def PathwiseUniqueFromStart (S : Set (Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ)))) : Prop :=
  ∀ ρ : Measure ((C(ℝ≥0, E) × C(ℝ≥0, E)) × C(ℝ≥0, J → ℝ)),
    IsDrivenBy (prodFiltration (pathFiltration E) (pathFiltration E)) ρ →
    ρ.map (fun p ↦ (p.1.1, p.2)) ∈ S → ρ.map (fun p ↦ (p.1.2, p.2)) ∈ S →
    (∀ᵐ p ∂ρ, p.1.1 0 = p.1.2 0) → ∀ᵐ p ∂ρ, p.1.1 = p.1.2

/-- If `W` is a Brownian family for a filtration to which `X` is adapted, then the law of `(X, W)`
is driven by its second coordinate. -/
theorem isDrivenBy_map {Ω 𝕏 : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace 𝕏}
    {𝓧 : Filtration ℝ≥0 mX} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : Ω → 𝕏}
    {W : Ω → C(ℝ≥0, J → ℝ)} (hX : ∀ t, Measurable[ℱ t, 𝓧 t] X) (hXm : Measurable X)
    (hW : IsBrownianFamily (fun j t ω ↦ W ω t j) ℱ P) :
    IsDrivenBy 𝓧 (P.map fun ω ↦ (X ω, W ω)) := by
  have hW' (t : ℝ≥0) : Measurable[ℱ t, pathFiltration (J → ℝ) t] W :=
    measurable_pathFiltration_of_adapted
      (fun s ↦ (@measurable_pi_iff _ _ _ (ℱ s) _ _).2 fun j ↦ (hW.adapted j s).measurable) t
  refine IsBrownianFamily.map (Φ := fun ω ↦ (X ω, W ω)) hW
    (hXm.prodMk (measurable_driver hW.measurable)) (fun t ↦ (hX t).prodMk (hW' t)) fun j t ↦ ?_
  exact Measurable.stronglyMeasurable (((measurable_pi_apply j).comp
    (measurable_eval_pathFiltration le_rfl)).comp
      (@measurable_snd _ _ (𝓧 t) (pathFiltration (J → ℝ) t)))

/-- The map that lists the start of the solution as a part of the input. -/
private def withStart (p : C(ℝ≥0, E) × C(ℝ≥0, J → ℝ)) :
    C(ℝ≥0, E) × (E × C(ℝ≥0, J → ℝ)) := (p.1, (p.1 0, p.2))

omit [PolishSpace E] [Countable J] in
private theorem measurable_withStart :
    Measurable (withStart : C(ℝ≥0, E) × C(ℝ≥0, J → ℝ) → _) :=
  measurable_fst.prodMk
    (((ContinuousMap.measurable_eval 0).comp measurable_fst).prodMk measurable_snd)

omit [PolishSpace E] [Countable J] in
private theorem snd_map_withStart (μ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))) :
    (μ.map withStart).snd = μ.map fun p ↦ (p.1 0, p.2) :=
  Measure.map_map measurable_snd measurable_withStart

omit [PolishSpace E] [Countable J] in
private theorem map_map_withStart (μ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))) :
    (μ.map withStart).map (fun p ↦ (p.1, p.2.2)) = μ := by
  rw [Measure.map_map (by fun_prop) measurable_withStart]
  exact Measure.map_id

/-- With the start in the input, the driver is still a Brownian family. -/
private theorem isBrownianFamily_withStart {μ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))}
    (h : IsDrivenBy (pathFiltration E) μ) :
    IsBrownianFamily (fun j t p ↦ p.2.2 t j)
      (prodFiltration (pathFiltration E) (startFiltration E J)) (μ.map withStart) := by
  refine IsBrownianFamily.map (Φ := withStart) h measurable_withStart (fun t ↦ ?_) fun j t ↦ ?_
  · have h₁ := @measurable_fst _ _ (pathFiltration E t) (pathFiltration (J → ℝ) t)
    have h₂ := @measurable_snd _ _ (pathFiltration E t) (pathFiltration (J → ℝ) t)
    exact h₁.prodMk (((measurable_eval_pathFiltration zero_le).comp h₁).prodMk h₂)
  · exact Measurable.stronglyMeasurable ((((measurable_pi_apply j).comp
      (measurable_eval_pathFiltration le_rfl)).comp
      (@measurable_snd _ _ mE (pathFiltration (J → ℝ) t))).comp
      (@measurable_snd _ _ (pathFiltration E t) (startFiltration E J t)))

private theorem isCompatible_withStart {μ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))}
    (h : IsDrivenBy (pathFiltration E) μ) :
    IsCompatible (pathFiltration E) (startFiltration E J) (μ.map withStart) :=
  .of_isBrownianFamily (B := fun j t y ↦ y.2 t j) le_startFiltration_sup
    (isBrownianFamily_withStart h)

omit [Countable J] in
private theorem ae_withStart (μ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))) :
    ∀ᵐ p ∂(μ.map withStart), p.1 0 = p.2.1 := by
  have hm : MeasurableSet {p : C(ℝ≥0, E) × (E × C(ℝ≥0, J → ℝ)) | p.1 0 = p.2.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_fst)
      (measurable_fst.comp measurable_snd)
  rw [ae_map_iff measurable_withStart.aemeasurable hm]
  exact ae_of_all _ fun p ↦ rfl

namespace PathwiseUniqueFromStart

/-- Pathwise uniqueness on any filtered probability space. -/
theorem ae_eq (hS : PathwiseUniqueFromStart S) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X₁ X₂ : Ω → C(ℝ≥0, E)} {W : Ω → C(ℝ≥0, J → ℝ)}
    (hX₁ : ∀ t, Measurable[ℱ t] fun ω ↦ X₁ ω t) (hX₂ : ∀ t, Measurable[ℱ t] fun ω ↦ X₂ ω t)
    (hW : IsBrownianFamily (fun j t ω ↦ W ω t j) ℱ P)
    (h₁ : P.map (fun ω ↦ (X₁ ω, W ω)) ∈ S) (h₂ : P.map (fun ω ↦ (X₂ ω, W ω)) ∈ S)
    (h0 : ∀ᵐ ω ∂P, X₁ ω 0 = X₂ ω 0) : ∀ᵐ ω ∂P, X₁ ω = X₂ ω := by
  have hm₁ : Measurable X₁ :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX₁ t).mono (ℱ.le t) le_rfl
  have hm₂ : Measurable X₂ :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX₂ t).mono (ℱ.le t) le_rfl
  have hm : Measurable fun ω ↦ ((X₁ ω, X₂ ω), W ω) :=
    (hm₁.prodMk hm₂).prodMk (measurable_driver hW.measurable)
  have hdriven : IsDrivenBy (prodFiltration (pathFiltration E) (pathFiltration E))
      (P.map fun ω ↦ ((X₁ ω, X₂ ω), W ω)) :=
    isDrivenBy_map (X := fun ω ↦ (X₁ ω, X₂ ω)) (fun t ↦
      (measurable_pathFiltration_of_adapted hX₁ t).prodMk
        (measurable_pathFiltration_of_adapted hX₂ t)) (hm₁.prodMk hm₂) hW
  have h0m : MeasurableSet {p : (C(ℝ≥0, E) × C(ℝ≥0, E)) × C(ℝ≥0, J → ℝ) | p.1.1 0 = p.1.2 0} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp (by fun_prop))
      ((ContinuousMap.measurable_eval 0).comp (by fun_prop))
  refine ae_of_ae_map hm.aemeasurable (hS _ hdriven ?_ ?_ ((ae_map_iff hm.aemeasurable h0m).2 h0))
  · rwa [Measure.map_map (by fun_prop) hm]
  · rwa [Measure.map_map (by fun_prop) hm]

/-- With the start in the input, pathwise uniqueness from the start is pathwise uniqueness in
Kurtz's sense. -/
private theorem pathwiseUnique (hS : PathwiseUniqueFromStart S)
    (hdriven : ∀ μ ∈ S, IsDrivenBy (pathFiltration E) μ) :
    PathwiseUnique (pathFiltration E) (startFiltration E J)
      ((fun μ ↦ μ.map withStart) '' S) := by
  rintro ρ - hρ ⟨μ₁, hμ₁, h₁⟩ ⟨μ₂, hμ₂, h₂⟩
  have hm₁ : Measurable fun p : (C(ℝ≥0, E) × C(ℝ≥0, E)) × (E × C(ℝ≥0, J → ℝ)) ↦
      (p.1.1, p.2) := by fun_prop
  have hm₂ : Measurable fun p : (C(ℝ≥0, E) × C(ℝ≥0, E)) × (E × C(ℝ≥0, J → ℝ)) ↦
      (p.1.2, p.2) := by fun_prop
  dsimp only at h₁ h₂
  have hB : IsBrownianFamily (fun j t (y : E × C(ℝ≥0, J → ℝ)) ↦ y.2 t j) (startFiltration E J)
      ρ.snd := by
    have := isBrownianFamily_snd (B := fun j t (y : E × C(ℝ≥0, J → ℝ)) ↦ y.2 t j)
      (isBrownianFamily_withStart (hdriven μ₁ hμ₁))
    rw [h₁, Measure.snd, Measure.map_map measurable_snd hm₁] at this
    exact this
  have hstart : ∀ᵐ p ∂ρ, p.1.1 0 = p.1.2 0 := by
    filter_upwards [ae_of_ae_map hm₁.aemeasurable (h₁ ▸ ae_withStart μ₁),
      ae_of_ae_map hm₂.aemeasurable (h₂ ▸ ae_withStart μ₂)] with p hp₁ hp₂
    exact hp₁.trans hp₂.symm
  refine hS.ae_eq (Ω := (C(ℝ≥0, E) × C(ℝ≥0, E)) × (E × C(ℝ≥0, J → ℝ))) (X₁ := fun p ↦ p.1.1)
    (X₂ := fun p ↦ p.1.2) (W := fun p ↦ p.2.2) ?_ ?_ (hρ.isBrownianFamily hB) ?_ ?_ hstart
  · exact fun t ↦ ((measurable_eval_pathFiltration le_rfl).comp
      (@measurable_fst _ _ (pathFiltration E t) (pathFiltration E t))).comp
      (@measurable_fst _ _ (prodFiltration (pathFiltration E) (pathFiltration E) t)
        (startFiltration E J t))
  · exact fun t ↦ ((measurable_eval_pathFiltration le_rfl).comp
      (@measurable_snd _ _ (pathFiltration E t) (pathFiltration E t))).comp
      (@measurable_fst _ _ (prodFiltration (pathFiltration E) (pathFiltration E) t)
        (startFiltration E J t))
  · have := map_map_withStart μ₁
    rw [h₁, Measure.map_map (by fun_prop) hm₁] at this
    exact this ▸ hμ₁
  · have := map_map_withStart μ₂
    rw [h₂, Measure.map_map (by fun_prop) hm₂] at this
    exact this ▸ hμ₂

private theorem forall_isProbabilityMeasure_image
    (hdriven : ∀ μ ∈ S, IsDrivenBy (pathFiltration E) μ) :
    ∀ μ ∈ (fun μ ↦ μ.map withStart) '' S, IsProbabilityMeasure μ := by
  rintro _ ⟨μ, hμ, rfl⟩
  exact (isBrownianFamily_withStart (hdriven μ hμ)).isProbabilityMeasure

private theorem forall_isCompatible_image (hdriven : ∀ μ ∈ S, IsDrivenBy (pathFiltration E) μ) :
    ∀ μ ∈ (fun μ ↦ μ.map withStart) '' S,
      IsCompatible (pathFiltration E) (startFiltration E J) μ := by
  rintro _ ⟨μ, hμ, rfl⟩
  exact isCompatible_withStart (hdriven μ hμ)

/-- **Yamada–Watanabe, uniqueness in law.** Let `S` be a set of laws of (solution, Brownian family)
with pathwise uniqueness, where the family is Brownian for the filtration of the pair. Two laws of
`S` with the same law of the start are equal. -/
theorem eq_of_map_start_eq (hS : PathwiseUniqueFromStart S)
    (hdriven : ∀ μ ∈ S, IsDrivenBy (pathFiltration E) μ)
    {μ₁ μ₂ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))} (h₁ : μ₁ ∈ S) (h₂ : μ₂ ∈ S)
    (h : μ₁.map (fun p ↦ p.1 0) = μ₂.map (fun p ↦ p.1 0)) : μ₁ = μ₂ := by
  have h0 : Measurable[prodFiltration (pathFiltration E) (pathFiltration (J → ℝ)) 0]
      fun p : C(ℝ≥0, E) × C(ℝ≥0, J → ℝ) ↦ p.1 0 :=
    (measurable_eval_pathFiltration le_rfl).comp
      (@measurable_fst _ _ (pathFiltration E 0) (pathFiltration (J → ℝ) 0))
  have := (hS.pathwiseUnique hdriven).eq_of_snd_eq (forall_isProbabilityMeasure_image hdriven)
    (forall_isCompatible_image hdriven) ⟨μ₁, h₁, rfl⟩ ⟨μ₂, h₂, rfl⟩ (by
      dsimp only
      rw [snd_map_withStart, snd_map_withStart]
      exact map_start_driver_congr (hdriven μ₁ h₁) (hdriven μ₂ h₂) h0 h0 h)
  rw [← map_map_withStart μ₁, ← map_map_withStart μ₂]
  exact congrArg _ this

/-- **Yamada–Watanabe, strong solutions.** Under pathwise uniqueness every law of `S` is the law of
`(F (X₀, W), W)`, and `F` is adapted to the filtration of the start and the Brownian family,
completed for their law. -/
theorem exists_strong (hS : PathwiseUniqueFromStart S)
    (hdriven : ∀ μ ∈ S, IsDrivenBy (pathFiltration E) μ)
    {μ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))} (hμ : μ ∈ S) :
    ∃ F : E × C(ℝ≥0, J → ℝ) → C(ℝ≥0, E), Measurable F ∧
      (∀ t, Measurable[startFiltration E J t ⊔
        nullsAlg inferInstance (μ.map fun p ↦ (p.1 0, p.2)), pathFiltration E t] F) ∧
      ∀ᵐ p ∂μ, p.1 = F (p.1 0, p.2) := by
  obtain ⟨F, hF, hFt, h⟩ := (hS.pathwiseUnique hdriven).exists_adapted
    (forall_isProbabilityMeasure_image hdriven) (forall_isCompatible_image hdriven) ⟨μ, hμ, rfl⟩
  dsimp only at hFt h
  rw [snd_map_withStart] at hFt
  exact ⟨F, hF, hFt, ae_of_ae_map measurable_withStart.aemeasurable ((eq_map_iff_ae_eq hF).1 h)⟩

/-- The strong solution on a given filtered space: if `ℱ` has the null sets, then for every
`ℱ 0`-measurable start with the law of the start under `μ` and every Brownian family there is an
adapted process with law `μ`. -/
theorem exists_solution (hS : PathwiseUniqueFromStart S)
    (hdriven : ∀ μ ∈ S, IsDrivenBy (pathFiltration E) μ)
    {μ : Measure (C(ℝ≥0, E) × C(ℝ≥0, J → ℝ))} (hμ : μ ∈ S) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (hℱ : nullsAlg mΩ P ≤ ℱ 0)
    {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) (hξμ : P.map ξ = μ.map fun p ↦ p.1 0)
    {W : Ω → C(ℝ≥0, J → ℝ)} (hW : IsBrownianFamily (fun j t ω ↦ W ω t j) ℱ P) :
    ∃ X : Ω → C(ℝ≥0, E), (∀ t, Measurable[ℱ t] fun ω ↦ X ω t) ∧ (∀ᵐ ω ∂P, X ω 0 = ξ ω) ∧
      P.map (fun ω ↦ (X ω, W ω)) = μ := by
  obtain ⟨F, hF, hFt, hae⟩ := hS.exists_strong hdriven hμ
  have h0 : Measurable[prodFiltration (pathFiltration E) (pathFiltration (J → ℝ)) 0]
      fun p : C(ℝ≥0, E) × C(ℝ≥0, J → ℝ) ↦ p.1 0 :=
    (measurable_eval_pathFiltration le_rfl).comp
      (@measurable_fst _ _ (pathFiltration E 0) (pathFiltration (J → ℝ) 0))
  have hlaw : P.map (fun ω ↦ (ξ ω, W ω)) = μ.map fun p ↦ (p.1 0, p.2) :=
    map_start_driver_congr hW (hdriven μ hμ) hξ h0 hξμ
  have hm : Measurable fun ω ↦ (ξ ω, W ω) :=
    (hξ.mono (ℱ.le 0) le_rfl).prodMk (measurable_driver hW.measurable)
  have hm' : Measurable fun p : C(ℝ≥0, E) × C(ℝ≥0, J → ℝ) ↦ (p.1 0, p.2) :=
    ((ContinuousMap.measurable_eval 0).comp measurable_fst).prodMk measurable_snd
  have hFW : Measurable fun y : E × C(ℝ≥0, J → ℝ) ↦ (F y, y.2) := hF.prodMk measurable_snd
  refine ⟨fun ω ↦ F (ξ ω, W ω), fun t ↦ ?_, ?_, ?_⟩
  · -- `(ξ, W)` is measurable from `ℱ t` to the completed filtration of the input
    have hinput : Measurable[ℱ t, startFiltration E J t ⊔
        nullsAlg inferInstance (μ.map fun p ↦ (p.1 0, p.2))] fun ω ↦ (ξ ω, W ω) := by
      rw [measurable_iff_comap_le, MeasurableSpace.comap_sup]
      refine sup_le (Measurable.comap_le ((hξ.mono (ℱ.mono zero_le) le_rfl).prodMk
        (measurable_pathFiltration_of_adapted (fun s ↦ (@measurable_pi_iff _ _ _ (ℱ s) _ _).2
          fun j ↦ (hW.adapted j s).measurable) t))) (Measurable.comap_le ?_)
      refine @measurable_generateFrom _ _ (ℱ t) _ _ fun N hN ↦ ?_
      refine (hℱ.trans (ℱ.mono zero_le)) _ (MeasurableSpace.measurableSet_generateFrom
        ⟨hm hN.1, ?_⟩)
      rw [← Measure.map_apply hm hN.1, hlaw, hN.2]
    exact (measurable_eval_pathFiltration le_rfl).comp ((hFt t).comp hinput)
  · have hs : MeasurableSet {y : E × C(ℝ≥0, J → ℝ) | F y 0 = y.1} :=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp hF) measurable_fst
    refine ae_of_ae_map hm.aemeasurable (p := fun y ↦ F y 0 = y.1) ?_
    rw [hlaw, ae_map_iff hm'.aemeasurable hs]
    filter_upwards [hae] with p hp
    exact congrArg (fun x : C(ℝ≥0, E) ↦ x 0) hp.symm
  · calc P.map (fun ω ↦ (F (ξ ω, W ω), W ω))
        = (P.map fun ω ↦ (ξ ω, W ω)).map fun y ↦ (F y, y.2) := (Measure.map_map hFW hm).symm
      _ = μ.map fun p ↦ (F (p.1 0, p.2), p.2) := by rw [hlaw, Measure.map_map hFW hm']; rfl
      _ = μ.map id := Measure.map_congr (hae.mono fun p hp ↦ Prod.ext hp.symm rfl)
      _ = μ := Measure.map_id

end PathwiseUniqueFromStart

end MathFinLib
