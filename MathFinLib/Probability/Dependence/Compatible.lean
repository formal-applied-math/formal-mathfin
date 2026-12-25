/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Integration

/-!
# Compatible laws and their coupling

A stochastic model has an input `Y`, such as a Brownian motion with a start, and an output `X`, such
as a solution of an equation. The output may use randomness of its own, but it must not look into
the future of the input: given `Y` up to time `t`, the rest of `Y` says nothing about `X` up to `t`.
Kurtz calls such a law of `(X, Y)` *compatible*. This file has the notion for laws on a product of
two spaces with filtrations, and no equation occurs.

The conditional law `κ y` of `X` given `Y = y` makes the notion easy to handle: the law is
compatible if and only if, for each event `A` of `X` up to `t`, the function `y ↦ κ y A` is known at
`t`, up to a null set. Hence two compatible laws with the same input law can be coupled: draw `X₁`
and `X₂` independently from their conditional laws given `Y`. For the pair `(X₁, X₂)` the
probability of `A₁ ×ˢ A₂` is a product of two functions that are known at `t`, so the coupling is
compatible too, jointly in the two outputs.

The index set may be any preorder. With the discrete order a filtration is any family of
σ-algebras, which is the generality of Kurtz.

## Main definitions

* `prodFiltration`: the filtration of a pair.
* `IsCompatible`: the notion, in terms of conditional probabilities.
* `condIndepCoupling`: the coupling of two laws with the same input.

## Main results

* `isCompatible_iff_condIndep`: compatibility is conditional independence, in Mathlib's sense.
* `isCompatible_iff_exists_eq_setLIntegral`, `isCompatible_map_swap_compProd_iff`: compatibility
  without conditional expectations, and in terms of the conditional law of `X`.
* `map_left_condIndepCoupling`, `map_right_condIndepCoupling`, `condIndepFun_condIndepCoupling`: the
  three properties that define the coupling.
* `condIndepCoupling_map`, `map_condIndepCoupling`: the coupling of the laws of two pairs, and of
  functions of the two outputs.
* `IsCompatible.condIndepCoupling`: the coupling of compatible laws is compatible.
* `IsCompatible.indep`, `IsCompatible.of_indep`: compatibility and the independence of the future.

## References

* [T. G. Kurtz, *Weak and strong solutions of general stochastic models*][Kurtz2014], Section 2

## Tags

compatibility, conditional independence, coupling, filtration, Yamada–Watanabe theorem, MSC 60H10,
MSC 60G05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace MathFinLib

section Conditional

variable {𝕏 𝕐 : Type*} {mX : MeasurableSpace 𝕏} {m mY : MeasurableSpace 𝕐} {μ : Measure (𝕏 × 𝕐)}
  {A : Set 𝕏}

/-- The conditional probability of `X ∈ A` given what a σ-algebra `m` knows about `Y`, as a function
`g` of `Y`: `μ (A ×ˢ B)` is the integral of `g` over `B` for each `B` in `m`. -/
theorem exists_measurable_forall_eq_setLIntegral [IsFiniteMeasure μ] (hm : m ≤ mY)
    (A : Set 𝕏) : ∃ g : 𝕐 → ℝ≥0∞, Measurable[m] g ∧
      ∀ B, MeasurableSet[m] B → μ (A ×ˢ B) = ∫⁻ y in B, g y ∂μ.snd := by
  let σ : Measure 𝕐 := (μ.restrict (Prod.fst ⁻¹' A)).snd
  have hσ : σ.trim hm ≪ μ.snd.trim hm :=
    (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self
      measurable_snd)).trim hm
  refine ⟨(σ.trim hm).rnDeriv (μ.snd.trim hm), Measure.measurable_rnDeriv _ _, fun B hB ↦ ?_⟩
  rw [← lintegral_trim hm (Measure.measurable_rnDeriv _ _), ← restrict_trim hm _ hB,
    Measure.setLIntegral_rnDeriv' hσ hB, trim_measurableSet_eq hm hB, Measure.snd_apply (hm _ hB),
    Measure.restrict_apply (measurable_snd (hm _ hB)), inter_comm]
  rfl

/-- If `μ (A ×ˢ B)` is the integral of `g` over `B` for each `B` in `m`, then `g` is Mathlib's
conditional probability of `X ∈ A` given `m`. -/
theorem ae_eq_condExp_fst_preimage [IsFiniteMeasure μ] (hm : m ≤ mY)
    (hA : MeasurableSet A) {g : 𝕐 → ℝ≥0∞} (hg : Measurable[m] g)
    (h : ∀ B, MeasurableSet[m] B → μ (A ×ˢ B) = ∫⁻ y in B, g y ∂μ.snd) :
    (fun p ↦ (g p.2).toReal) =ᵐ[μ] μ⟦Prod.fst ⁻¹' A | m.comap Prod.snd⟧ := by
  have hle : m.comap Prod.snd ≤ mX.prod mY :=
    (MeasurableSpace.comap_mono hm).trans measurable_snd.comap_le
  have hg' : Measurable g := hg.mono hm le_rfl
  have hgs : Measurable fun p : 𝕏 × 𝕐 ↦ g p.2 := hg'.comp measurable_snd
  have hB (B : Set 𝕐) (hB : MeasurableSet[m] B) :
      ∫⁻ p in Prod.snd ⁻¹' B, g p.2 ∂μ = μ (A ×ˢ B) := by
    rw [h B hB, Measure.snd, setLIntegral_map (hm _ hB) hg' measurable_snd]
  have hfin : ∫⁻ p, g p.2 ∂μ ≠ ∞ := by
    have := hB univ .univ
    rw [preimage_univ, setLIntegral_univ] at this
    exact this ▸ measure_ne_top _ _
  have hint : Integrable (fun p : 𝕏 × 𝕐 ↦ (g p.2).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hgs.aemeasurable hfin
  refine ae_eq_condExp_of_forall_setIntegral_eq hle
    ((integrable_const 1).indicator (measurable_fst hA)) (fun _ _ _ ↦ hint.integrableOn) ?_ ?_
  · rintro _ ⟨B, hBm, rfl⟩ -
    rw [integral_toReal hgs.aemeasurable
      (ae_restrict_of_ae (ae_lt_top hgs hfin)), hB B hBm,
      integral_indicator (measurable_fst hA), Measure.restrict_restrict (measurable_fst hA),
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  · exact ((hg.ennreal_toReal.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
      ).aestronglyMeasurable

/-- Conditional independence given `m'` from a larger σ-algebra `m₂`: what `m₂` knows in addition
to `m'` does not change the conditional probabilities of the events of `m₁`. -/
theorem condIndep_iff_condExp_ae_eq {Ω : Type*} {m' m₁ m₂ mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (h : m' ≤ m₂) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) :
    CondIndep m' m₁ m₂ (h.trans h₂) P ↔ ∀ s, MeasurableSet[m₁] s → P⟦s | m₂⟧ =ᵐ[P] P⟦s | m'⟧ := by
  have hi (s : Set Ω) (hs : MeasurableSet s) : Integrable (s.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const 1).indicator hs
  have hmul (s u : Set Ω) (hu : MeasurableSet u) :
      P[u.indicator (P⟦s | m'⟧) | m'] =ᵐ[P] P⟦s | m'⟧ * P⟦u | m'⟧ := by
    have he : u.indicator (P⟦s | m'⟧) = P⟦s | m'⟧ * u.indicator fun _ ↦ (1 : ℝ) := by
      ext ω
      by_cases hω : ω ∈ u <;> simp [hω]
    rw [he]
    refine condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp ?_ (hi u hu)
    rw [← he]
    exact integrable_condExp.indicator hu
  have hinter (s u : Set Ω) :
      (s ∩ u).indicator (fun _ ↦ (1 : ℝ)) = u.indicator (s.indicator fun _ ↦ 1) := by
    rw [inter_comm, indicator_indicator]
  rw [condIndep_iff _ _ _ (h.trans h₂) h₁ h₂]
  refine ⟨fun H s hs ↦ ?_, fun H s u hs hu ↦ ?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq h₂ (hi s (h₁ _ hs))
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun u hu _ ↦ ?_)
      (stronglyMeasurable_condExp.mono h).aestronglyMeasurable).symm
    rw [← integral_indicator (h₂ _ hu), ← integral_indicator (h₂ _ hu), ← hinter,
      ← integral_condExp (h.trans h₂), integral_congr_ae (hmul s u (h₂ _ hu)),
      ← integral_congr_ae (H s u hs hu), integral_condExp (h.trans h₂)]
  · calc P⟦s ∩ u | m'⟧ =ᵐ[P] P[P⟦s ∩ u | m₂⟧ | m'] := (condExp_condExp_of_le h h₂).symm
      _ =ᵐ[P] P[u.indicator (P⟦s | m'⟧) | m'] := by
        refine condExp_congr_ae ?_
        rw [hinter]
        refine (condExp_indicator (hi s (h₁ _ hs)) hu).trans ?_
        filter_upwards [H s hs] with ω hω
        simp only [indicator, hω]
      _ =ᵐ[P] P⟦s | m'⟧ * P⟦u | m'⟧ := hmul s u (h₂ _ hu)

end Conditional

variable {ι 𝕏 𝕏₁ 𝕏₂ 𝕐 : Type*} [Preorder ι] {mX : MeasurableSpace 𝕏} {mX₁ : MeasurableSpace 𝕏₁}
  {mX₂ : MeasurableSpace 𝕏₂} {mY : MeasurableSpace 𝕐}

/-- The product filtration: at `t` it knows the first coordinate up to `t` and the second up to
`t`. -/
def prodFiltration (𝓧 : Filtration ι mX) (𝓨 : Filtration ι mY) :
    Filtration ι (mX.prod mY) where
  seq t := (𝓧 t).prod (𝓨 t)
  mono' _ _ h := MeasurableSpace.prod_mono (𝓧.mono h) (𝓨.mono h)
  le' t := MeasurableSpace.prod_mono (𝓧.le t) (𝓨.le t)

/-- The law `μ` of a pair `(X, Y)` is *compatible* with the filtrations: whoever knows all of `Y`
predicts the events of `X` up to `t` no better than who knows `Y` up to `t`. For standard Borel
spaces this says that `X` up to `t` and `Y` are conditionally independent given `Y` up to `t`
(`isCompatible_iff_condIndep`). Kurtz (2014) defines compatibility in another way and has this form
in Lemma 2.12. The definition is meant for a finite measure `μ`. -/
def IsCompatible (𝓧 : Filtration ι mX) (𝓨 : Filtration ι mY) (μ : Measure (𝕏 × 𝕐)) : Prop :=
  ∀ t A, MeasurableSet[𝓧 t] A →
    μ⟦Prod.fst ⁻¹' A | mY.comap Prod.snd⟧ =ᵐ[μ] μ⟦Prod.fst ⁻¹' A | (𝓨 t).comap Prod.snd⟧

section Characterisations

variable {𝓧 : Filtration ι mX} {𝓨 : Filtration ι mY} {μ : Measure (𝕏 × 𝕐)}

/-- Compatibility without conditional expectations: the probability that `X ∈ A` and `Y ∈ B` is the
integral over `B` of a function that is known from `Y` up to `t`. -/
theorem isCompatible_iff_exists_eq_setLIntegral [IsFiniteMeasure μ] :
    IsCompatible 𝓧 𝓨 μ ↔ ∀ t A, MeasurableSet[𝓧 t] A → ∃ g : 𝕐 → ℝ≥0∞, Measurable[𝓨 t] g ∧
      ∀ B, MeasurableSet B → μ (A ×ˢ B) = ∫⁻ y in B, g y ∂μ.snd := by
  refine ⟨fun h t A hA ↦ ?_, fun h t A hA ↦ ?_⟩
  · obtain ⟨g, hg, hgB⟩ :=
      exists_measurable_forall_eq_setLIntegral (μ := μ) (𝓨.le t) A
    obtain ⟨g', hg', hgB'⟩ :=
      exists_measurable_forall_eq_setLIntegral (μ := μ) (le_refl mY) A
    refine ⟨g, hg, fun B hB ↦ ?_⟩
    have hgm : Measurable g := hg.mono (𝓨.le t) le_rfl
    have h₁ := ae_eq_condExp_fst_preimage (𝓨.le t) (𝓧.le t _ hA) hg hgB
    have h₂ := ae_eq_condExp_fst_preimage le_rfl (𝓧.le t _ hA) hg' hgB'
    have hfin (f : 𝕐 → ℝ≥0∞) (hf : Measurable f) (hu : μ (A ×ˢ univ) = ∫⁻ y in univ, f y ∂μ.snd) :
        ∀ᵐ y ∂μ.snd, f y < ∞ := by
      rw [setLIntegral_univ] at hu
      exact ae_lt_top hf (hu ▸ measure_ne_top _ _)
    have h₃ : g =ᵐ[μ.snd] g' := by
      have : ∀ᵐ y ∂μ.snd, (g y).toReal = (g' y).toReal :=
        (ae_map_iff measurable_snd.aemeasurable
          (measurableSet_eq_fun hgm.ennreal_toReal hg'.ennreal_toReal)).2
          (h₁.trans ((h t A hA).symm.trans h₂.symm))
      filter_upwards [this, hfin g hgm (hgB _ .univ), hfin g' hg' (hgB' _ .univ)] with y hy h h'
      exact (ENNReal.toReal_eq_toReal_iff' h.ne h'.ne).1 hy
    rw [hgB' B hB, setLIntegral_congr_fun_ae hB (h₃.mono fun y hy _ ↦ hy)]
  · obtain ⟨g, hg, hgB⟩ := h t A hA
    exact (ae_eq_condExp_fst_preimage le_rfl (𝓧.le t _ hA) (hg.mono (𝓨.le t) le_rfl) hgB).symm.trans
      (ae_eq_condExp_fst_preimage (𝓨.le t) (𝓧.le t _ hA) hg fun B hB ↦ hgB B (𝓨.le t _ hB))

/-- Compatibility in terms of the conditional law of `X` given `Y`. -/
theorem isCompatible_map_swap_compProd_iff {ν : Measure 𝕐} [IsFiniteMeasure ν] {κ : Kernel 𝕐 𝕏}
    [IsMarkovKernel κ] :
    IsCompatible 𝓧 𝓨 ((ν ⊗ₘ κ).map Prod.swap) ↔ ∀ t A, MeasurableSet[𝓧 t] A →
      ∃ g : 𝕐 → ℝ≥0∞, Measurable[𝓨 t] g ∧ (fun y ↦ κ y A) =ᵐ[ν] g := by
  have hsnd : ((ν ⊗ₘ κ).map Prod.swap).snd = ν := by simp
  rw [isCompatible_iff_exists_eq_setLIntegral, hsnd]
  refine forall₃_congr fun t A hA ↦ exists_congr fun g ↦ and_congr_right fun hg ↦ ?_
  have hA' := 𝓧.le t _ hA
  have hκ (B : Set 𝕐) (hB : MeasurableSet B) :
      (ν ⊗ₘ κ).map Prod.swap (A ×ˢ B) = ∫⁻ y in B, κ y A ∂ν := by
    rw [Measure.map_apply measurable_swap (hA'.prod hB), preimage_swap_prod,
      Measure.compProd_apply_prod hB hA']
  refine ⟨fun h ↦ ?_, fun h B hB ↦ ?_⟩
  · exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe hA')
      (hg.mono (𝓨.le t) le_rfl) fun B hB _ ↦ by rw [← hκ B hB, h B hB]
  · rw [hκ B hB, setLIntegral_congr_fun_ae hB (h.mono fun y hy _ ↦ hy)]

/-- For standard Borel spaces, a law is compatible if and only if `X` up to `t` and `Y` are
conditionally independent given `Y` up to `t`, for each `t`. -/
theorem isCompatible_iff_condIndep [StandardBorelSpace 𝕏] [StandardBorelSpace 𝕐]
    [IsFiniteMeasure μ] :
    IsCompatible 𝓧 𝓨 μ ↔ ∀ t, CondIndep ((𝓨 t).comap Prod.snd) ((𝓧 t).comap Prod.fst)
      (mY.comap Prod.snd) ((MeasurableSpace.comap_mono (𝓨.le t)).trans measurable_snd.comap_le)
      μ := by
  refine forall_congr' fun t ↦ ?_
  rw [condIndep_iff_condExp_ae_eq (MeasurableSpace.comap_mono (𝓨.le t))
    ((MeasurableSpace.comap_mono (𝓧.le t)).trans measurable_fst.comap_le) measurable_snd.comap_le]
  refine ⟨fun h ↦ ?_, fun h A hA ↦ h _ ⟨A, hA, rfl⟩⟩
  rintro _ ⟨A, hA, rfl⟩
  exact h A hA

end Characterisations

/-! ### The coupling -/

/-- The law of `(X₁, X₂, Y)` for which `(X₁, Y)` has law `μ₁`, `(X₂, Y)` has law `μ₂`, and `X₁` and
`X₂` are conditionally independent given `Y`. It is meant for `μ₁` and `μ₂` with the same law of
`Y`. -/
noncomputable def condIndepCoupling [StandardBorelSpace 𝕏₁] [Nonempty 𝕏₁] [StandardBorelSpace 𝕏₂]
    [Nonempty 𝕏₂] (μ₁ : Measure (𝕏₁ × 𝕐)) (μ₂ : Measure (𝕏₂ × 𝕐)) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] : Measure ((𝕏₁ × 𝕏₂) × 𝕐) :=
  (μ₁.snd ⊗ₘ (condDistrib Prod.fst Prod.snd μ₁ ×ₖ condDistrib Prod.fst Prod.snd μ₂)).map Prod.swap

/-- A law of `(X, Y)` is the law of `Y` followed by the conditional law of `X` given `Y`. -/
theorem map_swap_compProd_condDistrib [StandardBorelSpace 𝕏] [Nonempty 𝕏] (μ : Measure (𝕏 × 𝕐))
    [IsFiniteMeasure μ] : (μ.snd ⊗ₘ condDistrib Prod.fst Prod.snd μ).map Prod.swap = μ := by
  rw [Measure.snd, compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable,
    Measure.map_map measurable_swap (by fun_prop)]
  exact Measure.map_id

section Coupling

variable [StandardBorelSpace 𝕏₁] [Nonempty 𝕏₁] [StandardBorelSpace 𝕏₂] [Nonempty 𝕏₂]
  {μ₁ : Measure (𝕏₁ × 𝕐)} {μ₂ : Measure (𝕏₂ × 𝕐)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

@[simp]
theorem snd_condIndepCoupling : (condIndepCoupling μ₁ μ₂).snd = μ₁.snd := by
  simp [condIndepCoupling]

/-- Under the coupling, `(X₁, Y)` has law `μ₁`. -/
theorem map_left_condIndepCoupling :
    (condIndepCoupling μ₁ μ₂).map (fun p ↦ (p.1.1, p.2)) = μ₁ := by
  conv_rhs => rw [← map_swap_compProd_condDistrib μ₁,
    ← Kernel.fst_prod (condDistrib Prod.fst Prod.snd μ₁) (condDistrib Prod.fst Prod.snd μ₂),
    Kernel.fst_eq, Measure.compProd_map measurable_fst,
    Measure.map_map measurable_swap (by fun_prop)]
  rw [condIndepCoupling, Measure.map_map (by fun_prop) measurable_swap]
  rfl

/-- Under the coupling, `(X₂, Y)` has law `μ₂`. -/
theorem map_right_condIndepCoupling (h : μ₁.snd = μ₂.snd) :
    (condIndepCoupling μ₁ μ₂).map (fun p ↦ (p.1.2, p.2)) = μ₂ := by
  conv_rhs => rw [← map_swap_compProd_condDistrib μ₂,
    ← Kernel.snd_prod (condDistrib Prod.fst Prod.snd μ₁) (condDistrib Prod.fst Prod.snd μ₂),
    Kernel.snd_eq, Measure.compProd_map measurable_snd,
    Measure.map_map measurable_swap (by fun_prop), ← h]
  rw [condIndepCoupling, Measure.map_map (by fun_prop) measurable_swap]
  rfl

instance [IsProbabilityMeasure μ₁] : IsProbabilityMeasure (condIndepCoupling μ₁ μ₂) where
  measure_univ := by
    rw [← Measure.snd_univ, snd_condIndepCoupling, measure_univ]

instance : IsFiniteMeasure (condIndepCoupling μ₁ μ₂) where
  measure_univ_lt_top := by
    rw [← Measure.snd_univ, snd_condIndepCoupling]
    exact measure_lt_top _ _

/-- Under the coupling, `X₁` and `X₂` are conditionally independent given `Y`. -/
theorem condIndepFun_condIndepCoupling [StandardBorelSpace 𝕐] (h : μ₁.snd = μ₂.snd) :
    (fun p : (𝕏₁ × 𝕏₂) × 𝕐 ↦ p.1.1) ⟂ᵢ[Prod.snd, measurable_snd; condIndepCoupling μ₁ μ₂]
      fun p ↦ p.1.2 := by
  have hs : (condIndepCoupling μ₁ μ₂).map Prod.snd = μ₁.snd := snd_condIndepCoupling
  have h₁ : condDistrib (fun p : (𝕏₁ × 𝕏₂) × 𝕐 ↦ p.1.1) Prod.snd (condIndepCoupling μ₁ μ₂)
      =ᵐ[μ₁.snd] condDistrib Prod.fst Prod.snd μ₁ := by
    rw [← hs]
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_snd (by fun_prop) ?_
    rw [hs, Measure.snd, compProd_map_condDistrib measurable_snd.aemeasurable
      measurable_fst.aemeasurable]
    conv_rhs => rw [← map_left_condIndepCoupling (μ₁ := μ₁) (μ₂ := μ₂),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h₂ : condDistrib (fun p : (𝕏₁ × 𝕏₂) × 𝕐 ↦ p.1.2) Prod.snd (condIndepCoupling μ₁ μ₂)
      =ᵐ[μ₁.snd] condDistrib Prod.fst Prod.snd μ₂ := by
    rw [← hs]
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_snd (by fun_prop) ?_
    rw [hs, h, Measure.snd, compProd_map_condDistrib measurable_snd.aemeasurable
      measurable_fst.aemeasurable]
    conv_rhs => rw [← map_right_condIndepCoupling h, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (by fun_prop) (by fun_prop)
    measurable_snd, hs, ← Measure.compProd_eq_comp_prod]
  have h₃ : condDistrib (fun p : (𝕏₁ × 𝕏₂) × 𝕐 ↦ p.1.1) Prod.snd (condIndepCoupling μ₁ μ₂) ×ₖ
      condDistrib (fun p : (𝕏₁ × 𝕏₂) × 𝕐 ↦ p.1.2) Prod.snd (condIndepCoupling μ₁ μ₂) =ᵐ[μ₁.snd]
      condDistrib Prod.fst Prod.snd μ₁ ×ₖ condDistrib Prod.fst Prod.snd μ₂ := by
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    rw [Kernel.prod_apply, Kernel.prod_apply, hy₁, hy₂]
  rw [Measure.compProd_congr h₃, condIndepCoupling, Measure.map_map (by fun_prop) measurable_swap]
  exact Measure.map_id

/-- The coupling of the laws of two pairs `(X₁, Y₁)` and `(X₂, Y₂)`, where `Y₁` and `Y₂` have the
same law, in terms of the conditional laws of `X₁` given `Y₁` and of `X₂` given `Y₂`. -/
theorem condIndepCoupling_map {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] {X₁ : Ω₁ → 𝕏₁}
    {Y₁ : Ω₁ → 𝕐} {X₂ : Ω₂ → 𝕏₂} {Y₂ : Ω₂ → 𝕐} (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁)
    (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂) (h : P₁.map Y₁ = P₂.map Y₂) :
    condIndepCoupling (P₁.map fun ω ↦ (X₁ ω, Y₁ ω)) (P₂.map fun ω ↦ (X₂ ω, Y₂ ω)) =
      (P₁.map Y₁ ⊗ₘ (condDistrib X₁ Y₁ P₁ ×ₖ condDistrib X₂ Y₂ P₂)).map Prod.swap := by
  have h₁ : condDistrib Prod.fst Prod.snd (P₁.map fun ω ↦ (X₁ ω, Y₁ ω))
      =ᵐ[P₁.map Y₁] condDistrib X₁ Y₁ P₁ :=
    condDistrib_map measurable_snd.aemeasurable measurable_fst.aemeasurable
      (hX₁.prodMk hY₁).aemeasurable
  have h₂ : condDistrib Prod.fst Prod.snd (P₂.map fun ω ↦ (X₂ ω, Y₂ ω))
      =ᵐ[P₁.map Y₁] condDistrib X₂ Y₂ P₂ :=
    h ▸ condDistrib_map measurable_snd.aemeasurable measurable_fst.aemeasurable
      (hX₂.prodMk hY₂).aemeasurable
  rw [condIndepCoupling, Measure.snd_map_prodMk hX₁ hY₁]
  refine congrArg (Measure.map Prod.swap) (Measure.compProd_congr ?_)
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [Kernel.prod_apply, Kernel.prod_apply, hy₁, hy₂]

/-- The coupling commutes with measurable functions of the two outputs. The two laws have the same
marginal on the input. -/
theorem map_condIndepCoupling {𝕏₁' 𝕏₂' : Type*} {mX₁' : MeasurableSpace 𝕏₁'}
    {mX₂' : MeasurableSpace 𝕏₂'} [StandardBorelSpace 𝕏₁'] [Nonempty 𝕏₁'] [StandardBorelSpace 𝕏₂']
    [Nonempty 𝕏₂'] {f : 𝕏₁ → 𝕏₁'} {g : 𝕏₂ → 𝕏₂'} (hf : Measurable f) (hg : Measurable g)
    (h : μ₁.snd = μ₂.snd) :
    (condIndepCoupling μ₁ μ₂).map (Prod.map (Prod.map f g) id) =
      condIndepCoupling (μ₁.map (Prod.map f id)) (μ₂.map (Prod.map g id)) := by
  have h₁ := condDistrib_comp (μ := μ₁) measurable_snd.aemeasurable measurable_fst.aemeasurable hf
  have h₂ := condDistrib_comp (μ := μ₂) measurable_snd.aemeasurable measurable_fst.aemeasurable hg
  rw [← Measure.snd, ← h] at h₂
  have hc : Prod.map (Prod.map f g) id ∘ Prod.swap (α := 𝕐) =
      Prod.swap ∘ Prod.map id (Prod.map f g) := rfl
  refine Eq.trans ?_ (condIndepCoupling_map (hf.comp measurable_fst) measurable_snd
    (hg.comp measurable_fst) measurable_snd h).symm
  rw [condIndepCoupling, Measure.map_map (by fun_prop) measurable_swap, hc,
    ← Measure.map_map measurable_swap (by fun_prop), ← Measure.compProd_map (hf.prodMap hg),
    ← Kernel.map_prod_map _ _ hf hg]
  refine congrArg (Measure.map Prod.swap) (Measure.compProd_congr ?_)
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [Kernel.prod_apply, Kernel.prod_apply, hy₁, hy₂]

end Coupling

/-- If the probabilities `κ z A` are known at `m` for a π-system of events `A`, they are known at
`m` for all events that it generates. -/
theorem exists_measurable_ae_eq_of_isPiSystem {Z T : Type*} {m mZ : MeasurableSpace Z}
    {m' mT : MeasurableSpace T} {ν : Measure Z} {κ : Kernel Z T} [IsMarkovKernel κ] (hm' : m' ≤ mT)
    {s : Set (Set T)} (hs : m' = MeasurableSpace.generateFrom s) (hpi : IsPiSystem s)
    (h : ∀ A ∈ s, ∃ g : Z → ℝ≥0∞, Measurable[m] g ∧ ∀ᵐ z ∂ν, κ z A = g z) {A : Set T}
    (hA : MeasurableSet[m'] A) : ∃ g : Z → ℝ≥0∞, Measurable[m] g ∧ ∀ᵐ z ∂ν, κ z A = g z := by
  induction A, hA using MeasurableSpace.induction_on_inter hs hpi with
  | empty => exact ⟨fun _ ↦ 0, measurable_const, .of_forall fun z ↦ measure_empty⟩
  | basic A hA => exact h A hA
  | compl A hA ih =>
    obtain ⟨g, hg, hgA⟩ := ih
    refine ⟨fun z ↦ 1 - g z, measurable_const.sub hg, hgA.mono fun z hz ↦ ?_⟩
    rw [prob_compl_eq_one_sub (hm' _ hA), hz]
  | iUnion f hd hf ih =>
    choose g hg hgA using ih
    refine ⟨fun z ↦ ∑' i, g i z, by fun_prop, ?_⟩
    filter_upwards [ae_all_iff.2 hgA] with z hz
    rw [measure_iUnion hd fun i ↦ hm' _ (hf i)]
    exact tsum_congr hz

/-- **The coupling of compatible laws is compatible**, jointly in `(X₁, X₂)`, if the two laws have
the same law of `Y`: Lemma 2.11 of Kurtz (2014). -/
theorem IsCompatible.condIndepCoupling [StandardBorelSpace 𝕏₁] [Nonempty 𝕏₁]
    [StandardBorelSpace 𝕏₂] [Nonempty 𝕏₂] {μ₁ : Measure (𝕏₁ × 𝕐)} {μ₂ : Measure (𝕏₂ × 𝕐)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {𝓧₁ : Filtration ι mX₁} {𝓧₂ : Filtration ι mX₂}
    {𝓨 : Filtration ι mY} (h₁ : IsCompatible 𝓧₁ 𝓨 μ₁) (h₂ : IsCompatible 𝓧₂ 𝓨 μ₂)
    (h : μ₁.snd = μ₂.snd) :
    IsCompatible (prodFiltration 𝓧₁ 𝓧₂) 𝓨 (condIndepCoupling μ₁ μ₂) := by
  rw [← map_swap_compProd_condDistrib μ₁, isCompatible_map_swap_compProd_iff] at h₁
  rw [← map_swap_compProd_condDistrib μ₂, isCompatible_map_swap_compProd_iff, ← h] at h₂
  rw [MathFinLib.condIndepCoupling, isCompatible_map_swap_compProd_iff]
  intro t C hC
  refine exists_measurable_ae_eq_of_isPiSystem (m := 𝓨 t)
    (κ := condDistrib Prod.fst Prod.snd μ₁ ×ₖ condDistrib Prod.fst Prod.snd μ₂)
    ((prodFiltration 𝓧₁ 𝓧₂).le t)
    (@generateFrom_prod _ _ (𝓧₁ t) (𝓧₂ t)).symm (@isPiSystem_prod _ _ (𝓧₁ t) (𝓧₂ t)) ?_ hC
  rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
  obtain ⟨g₁, hg₁, h₁⟩ := h₁ t A₁ hA₁
  obtain ⟨g₂, hg₂, h₂⟩ := h₂ t A₂ hA₂
  refine ⟨fun y ↦ g₁ y * g₂ y, hg₁.mul hg₂, ?_⟩
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [Kernel.prod_apply_prod, hy₁, hy₂]

/-! ### Compatibility and independence of the future -/

section Independence

variable {𝓧 : Filtration ι mX} {𝓨 : Filtration ι mY} {μ : Measure (𝕏 × 𝕐)}

/-- An integral over `B ∩ G` factors if `G` is independent of the integrand and of `B`. -/
theorem setLIntegral_inter_eq_mul_of_indep {Z : Type*} {m 𝒢 mZ : MeasurableSpace Z} {ν : Measure Z}
    (hm : m ≤ mZ) (h𝒢 : 𝒢 ≤ mZ) (h : Indep m 𝒢 ν) {g : Z → ℝ≥0∞} (hg : Measurable[m] g)
    {B G : Set Z} (hB : MeasurableSet[m] B) (hG : MeasurableSet[𝒢] G) :
    ∫⁻ z in B ∩ G, g z ∂ν = (∫⁻ z in B, g z ∂ν) * ν G := by
  have hmul : (B ∩ G).indicator g = fun z ↦ B.indicator g z * G.indicator (fun _ ↦ 1) z := by
    ext z
    by_cases h₁ : z ∈ B <;> by_cases h₂ : z ∈ G <;> simp [h₁, h₂]
  rw [← lintegral_indicator ((hm _ hB).inter (h𝒢 _ hG)), ← lintegral_indicator (hm _ hB), hmul,
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hm h𝒢 h
      (hg.indicator hB) (measurable_const.indicator hG), lintegral_indicator_const (h𝒢 _ hG),
    one_mul]

/-- What is independent of `Y` up to `t` and is a part of `Y`, is independent of `(X, Y)` up to `t`
if the law is compatible. -/
theorem IsCompatible.indep {𝒢 mY : MeasurableSpace 𝕐} {𝓨 : Filtration ι mY}
    {μ : Measure (𝕏 × 𝕐)} [IsProbabilityMeasure μ] (h : IsCompatible 𝓧 𝓨 μ) {t : ι}
    (h𝒢 : 𝒢 ≤ mY) (hind : Indep (𝓨 t) 𝒢 μ.snd) :
    Indep (prodFiltration 𝓧 𝓨 t) (𝒢.comap Prod.snd) μ := by
  refine IndepSets.indep ((prodFiltration 𝓧 𝓨).le t)
    ((MeasurableSpace.comap_mono h𝒢).trans measurable_snd.comap_le)
    (@isPiSystem_prod _ _ (𝓧 t) (𝓨 t)) (@MeasurableSpace.isPiSystem_measurableSet _ (𝒢.comap _))
    (@generateFrom_prod _ _ (𝓧 t) (𝓨 t)).symm
    (@MeasurableSpace.generateFrom_measurableSet _ (𝒢.comap _)).symm ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A, hA, B, hB, rfl⟩ ⟨G, hG, rfl⟩
  obtain ⟨g, hg, hgB⟩ := isCompatible_iff_exists_eq_setLIntegral.1 h t A hA
  have hABG : A ×ˢ B ∩ Prod.snd ⁻¹' G = A ×ˢ (B ∩ G) := by
    rw [← univ_prod, prod_inter_prod, inter_univ]
  rw [hABG, hgB _ ((𝓨.le t _ hB).inter (h𝒢 _ hG)), hgB B (𝓨.le t _ hB),
    ← Measure.snd_apply (h𝒢 _ hG), setLIntegral_inter_eq_mul_of_indep (𝓨.le t) h𝒢 hind hg hB hG]

/-- If `Y` consists of its part up to `t` and a part that is independent of `(X, Y)` up to `t`, for
each `t`, then the law is compatible: Lemma 2.4 of Kurtz (2014). -/
theorem IsCompatible.of_indep [IsProbabilityMeasure μ] {𝒢 : ι → MeasurableSpace 𝕐}
    (h𝒢 : ∀ t, 𝒢 t ≤ mY) (hgen : ∀ t, mY ≤ 𝓨 t ⊔ 𝒢 t)
    (h : ∀ t, Indep (prodFiltration 𝓧 𝓨 t) ((𝒢 t).comap Prod.snd) μ) : IsCompatible 𝓧 𝓨 μ := by
  refine isCompatible_iff_exists_eq_setLIntegral.2 fun t A hA ↦ ?_
  obtain ⟨g, hg, hgB⟩ := exists_measurable_forall_eq_setLIntegral (μ := μ) (𝓨.le t) A
  have hind := (Indep_iff _ _ _).1 (h t)
  have hind' : Indep (𝓨 t) (𝒢 t) μ.snd := by
    rw [Indep_iff]
    intro B G hB hG
    rw [Measure.snd_apply (𝓨.le t _ hB), Measure.snd_apply (h𝒢 t _ hG),
      Measure.snd_apply ((𝓨.le t _ hB).inter (h𝒢 t _ hG))]
    exact hind _ _ (@measurable_snd _ _ (𝓧 t) (𝓨 t) _ hB) ⟨G, hG, rfl⟩
  -- the two sides as measures in `B`
  have hl (B : Set 𝕐) (hB : MeasurableSet B) :
      (μ.restrict (Prod.fst ⁻¹' A)).snd B = μ (A ×ˢ B) := by
    rw [Measure.snd_apply hB, Measure.restrict_apply (measurable_snd hB), inter_comm]
    rfl
  have hr (B : Set 𝕐) (hB : MeasurableSet B) :
      μ.snd.withDensity g B = ∫⁻ y in B, g y ∂μ.snd := withDensity_apply _ hB
  suffices he : (μ.restrict (Prod.fst ⁻¹' A)).snd = μ.snd.withDensity g from
    ⟨g, hg, fun B hB ↦ by rw [← hl B hB, he, hr B hB]⟩
  refine ext_of_generate_finite
    (image2 (· ∩ ·) {B | MeasurableSet[𝓨 t] B} {G | MeasurableSet[𝒢 t] G}) ?_ ?_ ?_ ?_
  · refine le_antisymm ((hgen t).trans (sup_le ?_ ?_)) (MeasurableSpace.generateFrom_le ?_)
    · exact fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨B, hB, univ, .univ, inter_univ B⟩
    · exact fun G hG ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨univ, .univ, G, hG, univ_inter G⟩
    · rintro _ ⟨B, hB, G, hG, rfl⟩
      exact (𝓨.le t _ hB).inter (h𝒢 t _ hG)
  · rintro _ ⟨B, hB, G, hG, rfl⟩ _ ⟨B', hB', G', hG', rfl⟩ -
    exact ⟨B ∩ B', .inter hB hB', G ∩ G', .inter hG hG', inter_inter_inter_comm _ _ _ _⟩
  · rintro _ ⟨B, hB, G, hG, rfl⟩
    have hBG := (𝓨.le t _ hB).inter (h𝒢 t _ hG)
    have hABG : A ×ˢ (B ∩ G) = A ×ˢ B ∩ Prod.snd ⁻¹' G := by
      rw [← univ_prod, prod_inter_prod, inter_univ]
    rw [hl _ hBG, hr _ hBG, hABG, hind _ _
      (@MeasurableSet.prod _ _ (𝓧 t) (𝓨 t) _ _ hA hB) ⟨G, hG, rfl⟩, hgB B hB,
      ← Measure.snd_apply (h𝒢 t _ hG),
      setLIntegral_inter_eq_mul_of_indep (𝓨.le t) (h𝒢 t) hind' hg hB hG]
  · rw [hl _ .univ, hr _ .univ, hgB _ .univ]

end Independence

end MathFinLib
