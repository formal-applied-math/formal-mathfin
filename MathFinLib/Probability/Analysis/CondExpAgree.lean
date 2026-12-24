/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.BoundedDensity
public import MathFinLib.Probability.Martingales.EquivMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Conditioning when two laws agree on a σ-algebra

Integrals of `m`-measurable functions, and conditional expectations of them given less than `m`,
depend only on the measure of the sets in `m`. This is what lets a computation pass from one law
to another that agrees with it on the past, or on the future. The module also collects the bounded
versions used with it: the conditional expectation of a bounded variable has a version with the same
bound, as a function of the conditioning variable, and the conditional probability of an event given
a random element is a density with values in `[0, 1]`.

## Main results

* `integral_eq_of_agree`, `condExp_eq_of_agree`: laws that agree on `m` give the same integrals and
  the same conditional expectations to `m`-measurable functions.
* `integral_eq_of_condExp_ae_eq_const`: a variable whose conditional expectation is almost surely a
  constant has that constant as its mean.
* `integral_mul_condExp`: a bounded factor known at `m` integrates a variable and its conditional
  expectation given `m` alike; `integral_mul_condExp_of_integrable` asks only that the product with
  the variable is integrable.
* `condExp_indicator_sup_of_comap_eq_bot`: conditioning on information that is silent on an event,
  the key lemma of reduced-form credit models.
* `exists_factor_condExp`, `exists_bounded_condExp`: bounded versions of a conditional expectation.
* `exists_condExp_mem`: a version with values in a closed convex set containing those of the
  variable.
* `exists_density`, `lintegral_condDistrib_mul`: the conditional probability of an event given a
  random element, as a density and through `condDistrib`.
* `tendsto_integral_abs_sub_indicator`: truncation converges in mean.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995]

## Tags

conditional expectation, sub-σ-algebra, conditional probability, disintegration, truncation,
MSC 60A10, MSC 28A50
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace MathFinLib

section Agree

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {V W : Ω → ℝ}

/-- Integrals of `m`-measurable functions only depend on the measure of the sets in `m`. -/
lemma integral_eq_of_agree (hm : m ≤ mΩ) (h : ∀ A, MeasurableSet[m] A → μ A = ν A)
    (hW : Measurable[m] W) : ∫ ω, W ω ∂μ = ∫ ω, W ω ∂ν := by
  refine hW.stronglyMeasurable.integral_eq_of_trim_eq (hm := hm) ?_
  refine @Measure.ext _ m _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, h A hA]

/-- A variable whose conditional expectation is almost surely a constant has that constant as its
mean. -/
lemma integral_eq_of_condExp_ae_eq_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {f : Ω → E} {c : E}
    (h : μ[f | m] =ᵐ[μ] fun _ ↦ c) : ∫ ω, f ω ∂μ = c := by
  rw [← integral_condExp hm, integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-- Conditional expectation is self-adjoint against a known factor `W`, when `W V` is
integrable. -/
lemma integral_mul_condExp_of_integrable [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hV : Integrable V μ) (hW : Measurable[m] W) (hWV : Integrable (fun ω ↦ W ω * V ω) μ) :
    ∫ ω, W ω * (μ[V | m]) ω ∂μ = ∫ ω, W ω * V ω ∂μ := by
  rw [← integral_condExp (f := fun ω ↦ W ω * V ω) hm]
  exact integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable hWV hV).symm

/-- Conditional expectation is self-adjoint against bounded known factors. -/
lemma integral_mul_condExp [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hV : Integrable V μ) (hW : Measurable[m] W) {C : ℝ} (hC : ∀ ω, |W ω| ≤ C) :
    ∫ ω, W ω * (μ[V | m]) ω ∂μ = ∫ ω, W ω * V ω ∂μ :=
  integral_mul_condExp_of_integrable hm hV hW
    (hV.bdd_mul (hW.mono hm le_rfl).aestronglyMeasurable (.of_forall hC))

/-- The conditional expectation given `m` of an `m'`-measurable function only depends on the
measure of the sets in `m'`. -/
lemma condExp_eq_of_agree [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm : m ≤ m')
    (hm' : m' ≤ mΩ) (h : ∀ A, MeasurableSet[m'] A → μ A = ν A) (hV : Measurable[m'] V)
    {C C' : ℝ} (hVb : ∀ ω, |V ω| ≤ C) (hW : Measurable[m] W) (hWb : ∀ ω, |W ω| ≤ C')
    (hVW : ν[V | m] =ᵐ[ν] W) : μ[V | m] =ᵐ[μ] W := by
  have iV : ∀ (ρ : Measure Ω) [IsProbabilityMeasure ρ], Integrable V ρ := fun ρ _ ↦
    .of_bound (hV.mono hm' le_rfl).aestronglyMeasurable C (.of_forall hVb)
  have iW : Integrable W μ :=
    .of_bound (hW.mono (hm.trans hm') le_rfl).aestronglyMeasurable C' (.of_forall hWb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hm.trans hm') (iV μ)
    (fun _ _ _ ↦ iW.integrableOn) (fun A hA _ ↦ ?_) hW.aestronglyMeasurable).symm
  have hA' := hm _ hA
  have hA'' := hm' _ hA'
  rw [← integral_indicator hA'', ← integral_indicator hA'',
    integral_eq_of_agree hm' h ((hW.mono hm le_rfl).indicator hA'),
    integral_eq_of_agree hm' h (hV.indicator hA'), integral_indicator hA'',
    integral_indicator hA'', ← setIntegral_condExp (hm.trans hm') (iV ν) hA]
  exact setIntegral_congr_ae hA'' (hVW.mono fun _ h _ ↦ h.symm)

end Agree

section Trace

variable {Ω : Type*} {m k mΩ : MeasurableSpace Ω} {μ : Measure Ω} {A : Set Ω}

/-- If `k` tells nothing on the event `A`, then every event of `m ⊔ k` agrees on `A` with an event
of `m`. -/
lemma exists_inter_eq_of_comap_eq_bot
    (hk : k.comap (Subtype.val : A → Ω) = ⊥) {S : Set Ω} (hS : MeasurableSet[m ⊔ k] S) :
    ∃ S', MeasurableSet[m] S' ∧ A ∩ S' = A ∩ S := by
  have hle : m ⊔ k ≤ (m.comap (Subtype.val : A → Ω)).map Subtype.val :=
    sup_le MeasurableSpace.le_map_comap
      (MeasurableSpace.le_map_comap.trans (MeasurableSpace.map_mono (hk.trans_le bot_le)))
  obtain ⟨S', hS', h⟩ := hle S hS
  exact ⟨S', hS', Subtype.preimage_coe_eq_preimage_coe_iff.1 h⟩

/-- **Conditioning on information that is silent on an event.** Let `k` tell nothing on the event
`A`, and let `A` itself be an event of `m ⊔ k`. If `W` is known at `m` and
`W · P(A | m) = 𝔼[Z · 1_A | m]`, then `𝔼[Z · 1_A | m ⊔ k] = W · 1_A`. Where `P(A | m)` is positive,
this is the quotient `𝔼[Z · 1_A | m] / P(A | m)`; stated as a product it needs no positivity.

With `A` the survival of a firm and `k` the record of its default, it is the key lemma of
reduced-form credit models. -/
theorem condExp_indicator_sup_of_comap_eq_bot [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hkΩ : k ≤ mΩ)
    (hk : k.comap (Subtype.val : A → Ω) = ⊥) (hA : MeasurableSet[m ⊔ k] A) {Z W : Ω → ℝ}
    (hZ : Integrable (A.indicator Z) μ) (hW : StronglyMeasurable[m] W)
    (hWi : Integrable (A.indicator W) μ)
    (h : (fun ω ↦ W ω * (μ⟦A | m⟧) ω) =ᵐ[μ] μ[A.indicator Z | m]) :
    μ[A.indicator Z | m ⊔ k] =ᵐ[μ] A.indicator W := by
  have hmk : m ⊔ k ≤ mΩ := sup_le hm hkΩ
  have hAΩ : MeasurableSet A := hmk _ hA
  have hWA : μ[A.indicator W | m] =ᵐ[μ] μ[A.indicator Z | m] := by
    have e : A.indicator W = fun ω ↦ W ω * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [e] at hWi ⊢
    exact (condExp_mul_of_stronglyMeasurable_left hW hWi
      ((integrable_const (1 : ℝ)).indicator hAΩ)).trans h
  -- an indicator of `A` has the same integral over an event of `m ⊔ k` and over one of `m`
  have key (F : Ω → ℝ) {S S' : Set Ω} (hS : MeasurableSet S) (hS' : MeasurableSet S')
      (hSS : A ∩ S' = A ∩ S) : ∫ ω in S, A.indicator F ω ∂μ = ∫ ω in S', A.indicator F ω ∂μ := by
    rw [setIntegral_indicator hAΩ, setIntegral_indicator hAΩ, inter_comm S, inter_comm S', hSS]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmk hZ (fun _ _ _ ↦ hWi.integrableOn)
    (fun S hS _ ↦ ?_) ((hW.mono le_sup_left).indicator hA).aestronglyMeasurable).symm
  obtain ⟨S', hS', hSS⟩ := exists_inter_eq_of_comap_eq_bot hk hS
  rw [key W (hmk _ hS) (hm _ hS') hSS, key Z (hmk _ hS) (hm _ hS') hSS,
    ← setIntegral_condExp hm hWi hS', ← setIntegral_condExp hm hZ hS']
  exact setIntegral_congr_ae (hm _ hS') (hWA.mono fun _ h _ ↦ h)

end Trace

/-- The conditional expectation of a bounded variable given a random element `π`, as a function of
`π` with the same bound. -/
lemma exists_factor_condExp {Ω X : Type*} {mΩ : MeasurableSpace Ω} [mX : MeasurableSpace X]
    {P : Measure Ω} {Z : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (π : Ω → X) (hb : ∀ ω, |Z ω| ≤ C) :
    ∃ φ : X → ℝ, Measurable φ ∧ (∀ x, |φ x| ≤ C) ∧
      (fun ω ↦ φ (π ω)) =ᵐ[P] P[Z | mX.comap π] := by
  obtain ⟨φ, hφ, h⟩ := (stronglyMeasurable_condExp (μ := P) (f := Z)
    (m := mX.comap π)).measurable.exists_eq_measurable_comp
  refine ⟨fun x ↦ max (-C) (min C (φ x)), measurable_const.max (measurable_const.min hφ),
    fun x ↦ abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (m := mX.comap π)
    (ae_of_all _ hb)] with ω hω
  rw [h, Function.comp_apply] at hω
  rw [h, Function.comp_apply]
  rw [min_eq_right (abs_le.1 hω).2, max_eq_right (abs_le.1 hω).1]

/-- A conditional expectation of a bounded variable has a version with the same bound. -/
lemma exists_bounded_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {V : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |V ω| ≤ C) :
    ∃ W : Ω → ℝ, Measurable[m] W ∧ (∀ ω, |W ω| ≤ C) ∧ μ[V | m] =ᵐ[μ] W := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨φ, hφ, hφC, h⟩ := exists_factor_condExp (P := μ) (mX := m)
    ((abs_nonneg _).trans (hC ω₀)) id hC
  rw [MeasurableSpace.comap_id] at h
  exact ⟨φ, hφ, hφC, h.symm⟩

/-- If an integrable variable has almost all its values in a nonempty closed convex set, then its
conditional expectation has a version with all values in that set. -/
lemma exists_condExp_mem {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {s : Set E} (hs : Convex ℝ s) (hsc : IsClosed s) (hs0 : s.Nonempty)
    {V : Ω → E} (hV : Integrable V μ) (hVs : ∀ᵐ ω ∂μ, V ω ∈ s) :
    ∃ W : Ω → E, StronglyMeasurable[m] W ∧ (∀ ω, W ω ∈ s) ∧ μ[V | m] =ᵐ[μ] W := by
  classical
  obtain ⟨x, hx⟩ := hs0
  borelize E
  have hA : MeasurableSet[m] {ω | μ[V | m] ω ∈ s} :=
    stronglyMeasurable_condExp.measurable hsc.measurableSet
  refine ⟨fun ω ↦ if μ[V | m] ω ∈ s then μ[V | m] ω else x,
    stronglyMeasurable_condExp.ite hA stronglyMeasurable_const, fun ω ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [h, hx]
  · filter_upwards [Convex.condExp_mem hm hV hsc hs hVs] with ω hω
    exact (ite_eq_left hω).symm

section Density

variable {Ω α β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]

/-- The conditional probability of `A` given a random element `X`, as a density with values in
`[0, 1]`. -/
lemma exists_density (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → α} (hX : Measurable X)
    (A : Set Ω) : ∃ a : α → ℝ≥0∞, Measurable a ∧ (∀ x, a x ≤ 1) ∧
      ∀ f : α → ℝ≥0∞, Measurable f →
        ∫⁻ ω in A, f (X ω) ∂P = ∫⁻ x, a x * f x ∂(P.map X) := by
  obtain ⟨a, ha, ha1, h⟩ := exists_withDensity_eq_of_le
    (Measure.map_mono (Measure.restrict_le_self (μ := P) (s := A)) hX)
  refine ⟨a, ha, ha1, fun f hf ↦ ?_⟩
  rw [← lintegral_map hf hX, ← h]
  exact lintegral_withDensity_eq_lintegral_mul _ ha hf

/-- The integral of a function of `X` over the event `Y ∈ B`, through the conditional law of `Y`
given `X`. -/
lemma lintegral_condDistrib_mul [StandardBorelSpace β] [Nonempty β] (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → α} (hX : Measurable X) {Y : Ω → β} (hY : Measurable Y)
    {B : Set β} (hB : MeasurableSet B) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, condDistrib Y X P x B * f x ∂(P.map X) = ∫⁻ ω in Y ⁻¹' B, f (X ω) ∂P := by
  have hκ : Measurable fun x ↦ condDistrib Y X P x B := Kernel.measurable_coe _ hB
  rw [← lintegral_map hf hX]
  refine (lintegral_withDensity_eq_lintegral_mul _ hκ hf).symm.trans ?_
  congr 1
  ext C hC
  rw [withDensity_apply _ hC, Measure.map_apply hX hC, Measure.restrict_apply (hX hC),
    setLIntegral_map hC hκ hX, setLIntegral_preimage_condDistrib hX hY.aemeasurable hB hC]

end Density

/-- The mean absolute error of truncation vanishes. -/
lemma tendsto_integral_abs_sub_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable f ν) :
    Tendsto (fun n : ℕ ↦ ∫ x, |f x - {x | |f x| ≤ n}.indicator f x| ∂ν) atTop (𝓝 0) := by
  have hA (n : ℕ) : MeasurableSet {x | |f x| ≤ n} := measurableSet_le hf.norm measurable_const
  rw [← integral_zero Ω ℝ (μ := ν)]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|) (fun n ↦ ?_) hi.abs
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · exact (hf.sub (hf.indicator (hA n))).norm.aestronglyMeasurable
  · by_cases hx : |f x| ≤ n <;> simp [hx]
  · obtain ⟨N, hN⟩ := exists_nat_ge |f x|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    simp [hN.trans (Nat.cast_le.2 hn)]

end MathFinLib
