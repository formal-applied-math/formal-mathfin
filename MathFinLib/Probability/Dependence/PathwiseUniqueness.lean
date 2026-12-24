/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Dependence.Compatible
public import MathFinLib.Probability.Dependence.IndepLimit
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The Yamada–Watanabe theorem for laws

Let `S` be a set of laws of pairs `(X, Y)`: the weak solutions of some model, with input `Y` and
output `X`. *Pathwise uniqueness* says that two outputs for the same input on one probability space
agree. The theorem of Yamada and Watanabe draws two conclusions from it: there is at most one law
for each law of the input, and every solution is a strong one, `X = F Y` with a measurable `F` that
does not look into the future.

This is the proof of Kurtz. Couple two laws of `S` with the same input so that `X₁` and `X₂` are
conditionally independent given `Y`. This coupling is compatible, so pathwise uniqueness applies and
`X₁ = X₂` almost surely. Two independent draws that always agree are not random, so both conditional
laws are the point mass at one point `F Y`.

Pathwise uniqueness is asked only for pairs `(X₁, X₂)` that are compatible with `Y`. This is what
one has for equations: the two solutions are adapted to one filtration for which the driver is still
a Brownian motion. The start of a solution is a part of the input here. The module
`Probability/Brownian/DrivenLaw` has the theorem for laws on path space, with the start listed
separately.

## Main definitions

* `PathwiseUnique 𝓧 𝓨 S`

## Main results

* `exists_eq_dirac_of_ae_prod_eq`: if two independent draws agree almost surely, both laws are the
  point mass at one point.
* `exists_measurable_ae_eq_dirac`: the same for two kernels, with a measurable `F` such that
  `κ₁ y` and `κ₂ y` are the point mass at `F y`.
* `exists_measurable_eq_map_of_condIndepCoupling`: the theorem for two laws, with no filtration.
* `PathwiseUnique.eq_of_snd_eq`: at most one law for each law of the input.
* `PathwiseUnique.exists_adapted`: every law of `S` is the law of `(F Y, Y)`, and `F` is adapted up
  to null sets.
* `pathwiseUnique_iff`: pathwise uniqueness is these two facts together.

## References

* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]
* [T. G. Kurtz, *Weak and strong solutions of general stochastic models*][Kurtz2014], Theorem 1.5
  and Lemma 2.10
* [T. G. Kurtz, *The Yamada–Watanabe–Engelbert theorem for general stochastic equations and
  inequalities*][Kurtz2007]

## Tags

Yamada–Watanabe theorem, pathwise uniqueness, uniqueness in law, strong solution, kernel, point
mass, MSC 60H10, MSC 28A50
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped ENNReal

namespace MathFinLib

/-! ### Two independent draws that always agree are not random -/

section Dirac

variable {𝕏 𝕐 : Type*} {mX : MeasurableSpace 𝕏} {mY : MeasurableSpace 𝕐}

/-- If two independent draws agree almost surely, both laws are the point mass at one point. -/
theorem exists_eq_dirac_of_ae_prod_eq [MeasurableSingletonClass 𝕏] {μ ν : Measure 𝕏}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ᵐ p ∂(μ.prod ν), p.1 = p.2) :
    ∃ x, μ = Measure.dirac x ∧ ν = Measure.dirac x := by
  have h' := Measure.ae_ae_of_ae_prod h
  obtain ⟨x, hx⟩ := h'.exists
  have key {ρ : Measure 𝕏} [IsProbabilityMeasure ρ] (h : ∀ᵐ x' ∂ρ, x' = x) :
      ρ = Measure.dirac x := Measure.map_id.symm.trans (hasLaw_dirac_of_ae_eq h).map_eq
  have hν : ν = Measure.dirac x := key (hx.mono fun _ h ↦ h.symm)
  refine ⟨x, key (h'.mono fun x' hx' ↦ ?_), hν⟩
  rw [hν, ae_dirac_eq] at hx'
  exact hx'

/-- The parameters for which the law of a kernel is a point mass form a measurable set: these are
the parameters for which two independent draws agree. -/
theorem measurableSet_exists_eq_dirac [MeasurableEq 𝕏] (κ : Kernel 𝕐 𝕏) [IsMarkovKernel κ] :
    MeasurableSet {y | ∃ x, κ y = Measure.dirac x} := by
  have : {y | ∃ x, κ y = Measure.dirac x} = {y | (κ ×ₖ κ) y (diagonal 𝕏) = 1} := by
    ext y
    rw [mem_ofPred_eq, mem_ofPred_eq, ← mem_ae_iff_prob_eq_one measurableSet_diagonal,
      Kernel.prod_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hx, Measure.dirac_prod_dirac, mem_ae_dirac_iff measurableSet_diagonal]
      exact mem_diagonal x
    · obtain ⟨x, hx, -⟩ := exists_eq_dirac_of_ae_prod_eq h
      exact ⟨x, hx⟩
  rw [this]
  exact (κ ×ₖ κ).measurable_coe measurableSet_diagonal (measurableSet_singleton 1)

/-- One measurable function gives all the point masses among the laws of a kernel. -/
theorem exists_measurable_forall_eq_dirac [MeasurableEq 𝕏] (κ : Kernel 𝕐 𝕏) [IsMarkovKernel κ] :
    ∃ F : 𝕐 → 𝕏, Measurable F ∧
      ∀ y, (∃ x, κ y = Measure.dirac x) → κ y = Measure.dirac (F y) := by
  classical
  set D := {y | ∃ x, κ y = Measure.dirac x}
  have hD : MeasurableSet D := measurableSet_exists_eq_dirac κ
  have hx (y : 𝕐) : ∃ x, y ∈ D → κ y = Measure.dirac x := by
    by_cases hy : y ∈ D
    · obtain ⟨x, hx⟩ := hy
      exact ⟨x, fun _ ↦ hx⟩
    · obtain ⟨x⟩ := (κ y).nonempty_of_neZero
      exact ⟨x, fun h ↦ (hy h).elim⟩
  choose f hf using hx
  rcases isEmpty_or_nonempty 𝕐 with _ | ⟨⟨y₀⟩⟩
  · exact ⟨f, measurable_of_empty f, fun y ↦ isEmptyElim y⟩
  refine ⟨fun y ↦ if y ∈ D then f y else f y₀, fun A hA ↦ ?_, fun y hy ↦ ?_⟩
  · have : (fun y ↦ if y ∈ D then f y else f y₀) ⁻¹' A =
        D ∩ {y | κ y A = 1} ∪ Dᶜ ∩ {_y | f y₀ ∈ A} := by
      ext y
      by_cases hy : y ∈ D
      · by_cases hA' : f y ∈ A <;> simp [hy, hf y hy, Measure.dirac_apply' _ hA, hA']
      · simp [hy]
    rw [this]
    exact (hD.inter (κ.measurable_coe hA (measurableSet_singleton 1))).union
      (hD.compl.inter (.const _))
  · have hy' : y ∈ D := hy
    simpa [hy'] using hf y hy'

/-- Two independent draws from `κ₁ y` and `κ₂ y` that always agree are not random. -/
theorem exists_measurable_ae_eq_dirac [MeasurableEq 𝕏] {ν : Measure 𝕐} [SFinite ν]
    {κ₁ κ₂ : Kernel 𝕐 𝕏} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h : ∀ᵐ p ∂(ν ⊗ₘ (κ₁ ×ₖ κ₂)), p.2.1 = p.2.2) :
    ∃ F : 𝕐 → 𝕏, Measurable F ∧
      ∀ᵐ y ∂ν, κ₁ y = Measure.dirac (F y) ∧ κ₂ y = Measure.dirac (F y) := by
  have h' : ∀ᵐ y ∂ν, ∃ x, κ₁ y = Measure.dirac x ∧ κ₂ y = Measure.dirac x := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h] with y hy
    rw [Kernel.prod_apply] at hy
    exact exists_eq_dirac_of_ae_prod_eq hy
  obtain ⟨F, hF, hκ⟩ := exists_measurable_forall_eq_dirac κ₁
  refine ⟨F, hF, h'.mono fun y ⟨x, h₁, h₂⟩ ↦ ?_⟩
  have hy := hκ y ⟨x, h₁⟩
  exact ⟨hy, h₂.trans (h₁.symm.trans hy)⟩

end Dirac

/-! ### Pathwise uniqueness -/

/-- A measurable set that differs by a null set from a set of `m` belongs to `m` completed by the
null sets. -/
theorem measurableSet_sup_nullsAlg_of_ae_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure Ω} {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet[m] t)
    (h : s =ᵐ[P] t) : MeasurableSet[m ⊔ nullsAlg mΩ P] s := by
  have hnull (N : Set Ω) (hN : MeasurableSet N) (h0 : P N = 0) :
      MeasurableSet[m ⊔ nullsAlg mΩ P] N :=
    le_sup_right (a := m) _ (MeasurableSpace.measurableSet_generateFrom ⟨hN, h0⟩)
  obtain ⟨h₁, h₂⟩ := ae_eq_set.1 h
  have he : s = (t \ (t \ s)) ∪ (s \ t) := by
    ext ω
    by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t <;> simp [hs, ht]
  rw [he]
  exact (MeasurableSet.diff (le_sup_left (b := nullsAlg mΩ P) _ ht)
    (hnull _ ((hm _ ht).diff hs) h₂)).union (hnull _ (hs.diff (hm _ ht)) h₁)

variable {ι 𝕏 𝕐 : Type*} [Preorder ι] {mX : MeasurableSpace 𝕏} {mY : MeasurableSpace 𝕐}
  {𝓧 : Filtration ι mX} {𝓨 : Filtration ι mY}

/-- `(X, Y)` has the law of `(F Y, Y)` if and only if `X = F Y` almost surely. -/
theorem eq_map_iff_ae_eq [MeasurableEq 𝕏] {μ : Measure (𝕏 × 𝕐)} {F : 𝕐 → 𝕏} (hF : Measurable F) :
    μ = μ.snd.map (fun y ↦ (F y, y)) ↔ ∀ᵐ p ∂μ, p.1 = F p.2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : MeasurableSet {p : 𝕏 × 𝕐 | p.1 = F p.2} :=
      measurableSet_eq_fun measurable_fst (hF.comp measurable_snd)
    rw [h, ae_map_iff (by fun_prop) hm]
    exact ae_of_all _ fun y ↦ rfl
  · rw [Measure.snd, Measure.map_map (by fun_prop) measurable_snd]
    conv_lhs => rw [← Measure.map_id (μ := μ)]
    exact Measure.map_congr (h.mono fun p hp ↦ Prod.ext hp rfl)

/-- The function of a compatible law of the form `(F Y, Y)` is adapted up to null sets. -/
theorem IsCompatible.measurable_of_eq_map {μ : Measure (𝕏 × 𝕐)} [IsFiniteMeasure μ]
    (hc : IsCompatible 𝓧 𝓨 μ) {F : 𝕐 → 𝕏} (hF : Measurable F)
    (h : μ = μ.snd.map (fun y ↦ (F y, y))) (t : ι) :
    Measurable[𝓨 t ⊔ nullsAlg mY μ.snd, 𝓧 t] F := by
  intro A hA
  obtain ⟨g, hg, hgB⟩ := isCompatible_iff_exists_eq_setLIntegral.1 hc t A hA
  have hFA := hF (𝓧.le t _ hA)
  have hae : g =ᵐ[μ.snd] (F ⁻¹' A).indicator 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hg.mono (𝓨.le t) le_rfl)
      (measurable_one.indicator hFA) fun B hB _ ↦ ?_
    rw [← hgB B hB, lintegral_indicator_one hFA, Measure.restrict_apply hFA]
    conv_lhs => rw [h]
    rw [Measure.map_apply (by fun_prop) ((𝓧.le t _ hA).prod hB)]
    rfl
  refine measurableSet_sup_nullsAlg_of_ae_eq (𝓨.le t) hFA (hg (measurableSet_singleton 1)) ?_
  filter_upwards [hae] with y hy
  change F y ∈ A ↔ g y = 1
  by_cases hyA : F y ∈ A <;> simp [hy, hyA]

/-- **Yamada–Watanabe for two laws.** If the coupling of `μ₁` and `μ₂` that is conditionally
independent given `Y` has `X₁ = X₂` almost surely, then `μ₁ = μ₂`, and this is the law of
`(F Y, Y)` for a measurable `F`. -/
theorem exists_measurable_eq_map_of_condIndepCoupling [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    {μ₁ μ₂ : Measure (𝕏 × 𝕐)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁.snd = μ₂.snd)
    (heq : ∀ᵐ p ∂(condIndepCoupling μ₁ μ₂), p.1.1 = p.1.2) :
    ∃ F : 𝕐 → 𝕏, Measurable F ∧ μ₁ = μ₁.snd.map (fun y ↦ (F y, y)) ∧ μ₂ = μ₁ := by
  obtain ⟨F, hF, hκ⟩ := exists_measurable_ae_eq_dirac
    (ae_of_ae_map measurable_swap.aemeasurable heq)
  have key (μ : Measure (𝕏 × 𝕐)) [IsFiniteMeasure μ]
      (hμ : ∀ᵐ y ∂μ.snd, condDistrib Prod.fst Prod.snd μ y = Measure.dirac (F y)) :
      μ = μ.snd.map (fun y ↦ (F y, y)) := by
    conv_lhs => rw [← map_swap_compProd_condDistrib μ, Measure.compProd_congr
      (η := Kernel.deterministic F hF) (hμ.mono fun y hy ↦ hy.trans
        (Kernel.deterministic_apply hF y).symm), Measure.compProd_deterministic,
      Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have h₁ := key μ₁ (hκ.mono fun y hy ↦ hy.1)
  refine ⟨F, hF, h₁, ?_⟩
  rw [key μ₂ (h ▸ hκ.mono fun y hy ↦ hy.2), ← h, ← h₁]

variable [StandardBorelSpace 𝕏] {S : Set (Measure (𝕏 × 𝕐))}

/-- *Pathwise uniqueness* for a set `S` of laws of pairs `(X, Y)`: if `(X₁, X₂)` is compatible with
`Y`, and the laws of `(X₁, Y)` and `(X₂, Y)` are in `S`, then `X₁ = X₂` almost surely. -/
def PathwiseUnique (𝓧 : Filtration ι mX) (𝓨 : Filtration ι mY) (S : Set (Measure (𝕏 × 𝕐))) :
    Prop :=
  ∀ ρ : Measure ((𝕏 × 𝕏) × 𝕐), IsProbabilityMeasure ρ →
    IsCompatible (prodFiltration 𝓧 𝓧) 𝓨 ρ → ρ.map (fun p ↦ (p.1.1, p.2)) ∈ S →
      ρ.map (fun p ↦ (p.1.2, p.2)) ∈ S → ∀ᵐ p ∂ρ, p.1.1 = p.1.2

namespace PathwiseUnique

private theorem exists_eq_map (hS : PathwiseUnique 𝓧 𝓨 S)
    (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ) (hcomp : ∀ μ ∈ S, IsCompatible 𝓧 𝓨 μ)
    {μ₁ μ₂ : Measure (𝕏 × 𝕐)} (h₁ : μ₁ ∈ S) (h₂ : μ₂ ∈ S) (h : μ₁.snd = μ₂.snd) :
    ∃ F : 𝕐 → 𝕏, Measurable F ∧ μ₁ = μ₁.snd.map (fun y ↦ (F y, y)) ∧ μ₂ = μ₁ := by
  have := hprob μ₁ h₁
  have := hprob μ₂ h₂
  obtain ⟨⟨x, -⟩⟩ := μ₁.nonempty_of_neZero
  have : Nonempty 𝕏 := ⟨x⟩
  refine exists_measurable_eq_map_of_condIndepCoupling h (hS _ inferInstance
    ((hcomp μ₁ h₁).condIndepCoupling (hcomp μ₂ h₂) h) ?_ ?_)
  · rwa [map_left_condIndepCoupling]
  · rwa [map_right_condIndepCoupling h]

/-- **The Yamada–Watanabe theorem in Kurtz's form, uniqueness.** Let `S` be a set of compatible laws
of pairs `(X, Y)` with pathwise uniqueness. Then `S` has at most one law for each law of the input
`Y`. -/
theorem eq_of_snd_eq (hS : PathwiseUnique 𝓧 𝓨 S)
    (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ) (hcomp : ∀ μ ∈ S, IsCompatible 𝓧 𝓨 μ)
    {μ₁ μ₂ : Measure (𝕏 × 𝕐)} (h₁ : μ₁ ∈ S) (h₂ : μ₂ ∈ S) (h : μ₁.snd = μ₂.snd) : μ₁ = μ₂ := by
  obtain ⟨-, -, -, h'⟩ := hS.exists_eq_map hprob hcomp h₁ h₂ h
  exact h'.symm

/-- **The Yamada–Watanabe theorem in Kurtz's form, strong solutions.** Every law of `S` is the law
of `(F Y, Y)`, with `F` adapted up to null sets. -/
theorem exists_adapted (hS : PathwiseUnique 𝓧 𝓨 S)
    (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ) (hcomp : ∀ μ ∈ S, IsCompatible 𝓧 𝓨 μ)
    {μ : Measure (𝕏 × 𝕐)} (hμ : μ ∈ S) :
    ∃ F : 𝕐 → 𝕏, Measurable F ∧ (∀ t, Measurable[𝓨 t ⊔ nullsAlg mY μ.snd, 𝓧 t] F) ∧
      μ = μ.snd.map (fun y ↦ (F y, y)) := by
  have := hprob μ hμ
  obtain ⟨F, hF, h, -⟩ := hS.exists_eq_map hprob hcomp hμ hμ rfl
  exact ⟨F, hF, (hcomp μ hμ).measurable_of_eq_map hF h, h⟩

end PathwiseUnique

/-- Pathwise uniqueness is uniqueness in law together with the fact that every solution is a
strong one. -/
theorem pathwiseUnique_iff (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ)
    (hcomp : ∀ μ ∈ S, IsCompatible 𝓧 𝓨 μ) :
    PathwiseUnique 𝓧 𝓨 S ↔
      (∀ μ₁ ∈ S, ∀ μ₂ ∈ S, μ₁.snd = μ₂.snd → μ₁ = μ₂) ∧
        ∀ μ ∈ S, ∃ F : 𝕐 → 𝕏, Measurable F ∧ μ = μ.snd.map (fun y ↦ (F y, y)) := by
  refine ⟨fun hS ↦ ⟨fun μ₁ h₁ μ₂ h₂ h ↦ hS.eq_of_snd_eq hprob hcomp h₁ h₂ h, fun μ hμ ↦ ?_⟩,
    fun ⟨huniq, hstrong⟩ ρ _ _ h₁ h₂ ↦ ?_⟩
  · obtain ⟨F, hF, -, h⟩ := hS.exists_adapted hprob hcomp hμ
    exact ⟨F, hF, h⟩
  · have hm₁ : Measurable fun p : (𝕏 × 𝕏) × 𝕐 ↦ (p.1.1, p.2) := by fun_prop
    have hm₂ : Measurable fun p : (𝕏 × 𝕏) × 𝕐 ↦ (p.1.2, p.2) := by fun_prop
    have h := huniq _ h₁ _ h₂ (by
      rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hm₁,
        Measure.map_map measurable_snd hm₂]
      rfl)
    obtain ⟨F, hF, he⟩ := hstrong _ h₁
    rw [eq_map_iff_ae_eq hF] at he
    have h₁' := ae_of_ae_map hm₁.aemeasurable he
    have h₂' := ae_of_ae_map hm₂.aemeasurable (h ▸ he)
    filter_upwards [h₁', h₂'] with p hp₁ hp₂
    exact hp₁.trans hp₂.symm

end MathFinLib
