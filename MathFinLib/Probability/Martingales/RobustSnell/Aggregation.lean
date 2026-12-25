/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Discrete.SnellAttainment
public import MathFinLib.Probability.Laws.NondominatedDuality
public import MathFinLib.Probability.Martingales.GridStopping
public import MathFinLib.Probability.Martingales.RobustSnell.Envelope
import MathFinLib.Probability.Martingales.EquivMeasure

/-!
# Aggregation of Snell envelopes

`𝒫` is a family of laws that no single law need dominate, and `ξ` a payoff that may be exercised at
any time up to `T`. Under each law `P ∈ 𝒫` the payoff has a Snell envelope of its own, defined up to
the null sets of `P`. The theorem of this file (`exists_isSnellEnvelope`) gives *one* process `V`
that is the envelope under every `P ∈ 𝒫` at the same time, although the paths of `ξ` need not be
continuous, right-continuous or semicontinuous. It has the form `V = max ξ W` with `W` càdlàg: only
the right limit has to be aggregated, and it is read off a countable set of times.

## The two filtrations

Let `𝓕` be the given filtration, whose events are Borel, and `𝓕₊` its right-continuous version. Let
`𝓖` be the filtration of the universally measurable events of `𝓕 t`, with the sets added that are
null for every `P ∈ 𝒫` (`ConditionalLaws.completedFiltration`). The process `V` is optional for
`𝓖₊`, not for `𝓕₊`. The theorem holds for the stopping times of `𝓕₊` and the laws `P` themselves,
and for the stopping times of `𝓖₊` and the laws `P` extended to the completed σ-algebra
(`completedFamily`). The two statements are equivalent (`isSnellEnvelope_completed_iff`,
`isStrongSupermartingale_completed_iff`): under a law `P ∈ 𝒫` a stopping time of `𝓖₊` is almost
surely equal to a stopping time of `𝓕₊`, and an event before the one is almost surely an event
before the other.

The payoff `ξ` is optional for `𝓕₊`. Payoffs that are optional only for `𝓖₊` are not covered. For
them a second preprint of Liu ([Liu2026UniversalCompletion], Theorem 1.1) states a counterexample.

## Earlier work

Rodrigues has the theorem for càdlàg payoffs. For payoffs that are optional for `𝓕₊` the first
public written account is Zhouding Liu's ([Liu2026IrregularAmerican], Theorem 1.1, a preprint of
December 2026), on the space of càdlàg paths and under the integrability assumptions of Rodrigues.
The Lean proof is by axknxla, later and independent. It follows the same route: a conditional value
at deterministic dates over laws and coded stopping times, pasting at finitely many dates, the right
limit along dyadic dates, and `V = max ξ W`.

The theorem here is stated for any standard Borel space with a filtration of countably generated
σ-algebras, and it asks only that each `ξ_τ` is integrable under each law, with one upper bound for
the expectations under all laws. That it contains Liu's theorem is not proved: the space of càdlàg
paths is not shown to satisfy the rules of a `Concatenation`. Liu also states `W_σ` as the value of
stopping strictly after `σ`, that the envelope is càdlàg exactly when `ξ_σ ≤ W_σ` at every
stopping time `σ`, and the superhedging duality for saturated families of σ-martingale measures
with dominating diffusion (Theorem 1.2). Of all this the library has only one part: the envelope is
càdlàg for right-continuous payoffs (`exists_isSnellEnvelope_isCadlag`).

## One law

For the family with the single law `P` the theorem is the classical one for irregular payoffs
(`exists_isSnellEnvelope_of_measure`): the laws disappear from the conditional rewards
(`conditionalRewards_singleton`), and the value is the library's `stoppingValue`. For a reward in
discrete time, read in continuous time along the step count, the Snell envelope for the family with
one law is the library's `snellEnvelope` (`isSnellEnvelope_snellEnvelope`).

## Main results

* `exists_isSnellEnvelope`: the aggregation theorem.
* `ConditionalLaws.isSnellEnvelope_completed_iff`,
  `ConditionalLaws.isStrongSupermartingale_completed_iff`: the two filtrations have the same Snell
  envelopes and the same strong supermartingales.
* `exists_isSnellEnvelope_isCadlag`: for payoffs with right-continuous paths there is a càdlàg Snell
  envelope.
* `exists_isSnellEnvelope_of_measure`: one law.
* `isSnellEnvelope_snellEnvelope`: discrete time and one law.

## References

* [M. Rodrigues, *arXiv:2506.14553*][Rodrigues2025], Theorem 2.3 (right-continuous payoffs with
  left limits, on the space of right-continuous paths with left limits)
* [Z. Liu, *Robust hedging of American options with irregular payoffs*][Liu2026IrregularAmerican],
  Theorem 1.1
* [Z. Liu, *Universal completion and the cost of superhedging*][Liu2026UniversalCompletion],
  Theorem 1.1
* [N. El Karoui and X. Tan, *Capacities, Measurable Selection & Dynamic Programming Part II:
  Application in Stochastic Control Problems*][ElKarouiTan2013], Theorem 2.2
* [A. Neufeld and M. Nutz, *Superreplication under volatility uncertainty for measurable
  claims*][NeufeldNutz2013]
* [M. Grigorova, P. Imkeller, Y. Ouknine and M.-C. Quenez, *Optimal stopping with f-expectations:
  the irregular case*][GrigorovaImkellerOuknineQuenez2016], Lemma 3.1 (one law)
* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006],
  Chapter I, §1 (one law, discrete time)

## Tags

American option, Snell envelope, optimal stopping, nondominated model, aggregation, universal
completion, strong supermartingale, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

namespace ConditionalLaws

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} [StandardBorelSpace Ω]
  (M : ConditionalLaws 𝓕)

/-! ### Events before a stopping time -/

/-- For a stopping time of `𝓕₊`, an event of `𝓕₊` before it is an event of `𝓖₊` before it. -/
theorem measurableSpace_le_completed {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕₊ τ)
    (hτ' : IsStoppingTime M.completedFiltration₊ τ) :
    hτ.measurableSpace ≤ hτ'.measurableSpace := fun _ hA ↦
  ⟨iSup_mono M.rightCont_le_completedFiltration _ hA.1,
    fun i ↦ M.rightCont_le_completedFiltration i _ (hA.2 i)⟩

section Events

variable {T : ℝ≥0} {τ τ' : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes M.completedFiltration₊ 0 T)
  (hτ' : τ' ∈ stoppingTimes 𝓕₊ 0 T)

/-- An event of `𝓕₊` before `τ'` is, on `{τ' ≤ τ}`, an event of `𝓖₊` before `τ`. -/
theorem measurableSet_inter_le_completed {A : Set Ω}
    (hA : MeasurableSet[hτ'.1.measurableSpace] A) :
    MeasurableSet[hτ.1.measurableSpace] (A ∩ {ω | τ' ω ≤ τ ω}) := by
  have h' := (M.mem_stoppingTimes_completedFiltration hτ').1
  have := h'.measurableSet_inter_le hτ.1 A (M.measurableSpace_le_completed hτ'.1 h' _ hA)
  rw [IsStoppingTime.measurableSet_min_iff h' hτ.1] at this
  simpa only [WithTop.coe_le_coe] using this.2

/-- A random variable that `𝓕₊` knows at `τ'` is, on `{τ' ≤ τ}`, known to `𝓖₊` at `τ`. -/
theorem stronglyMeasurable_indicator_completed {X : Ω → ℝ}
    (hX : StronglyMeasurable[hτ'.1.measurableSpace] X) :
    StronglyMeasurable[hτ.1.measurableSpace] ({ω | τ' ω ≤ τ ω}.indicator X) := by
  have h' := (M.mem_stoppingTimes_completedFiltration hτ').1
  have hB := h'.measurableSet_le_stopping_time hτ.1
  simp only [WithTop.coe_le_coe] at hB
  refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hB (fun A hA ↦ ?_)
    ((hX.mono (M.measurableSpace_le_completed hτ'.1 h')).indicator hB)
    fun ω hω ↦ indicator_of_notMem hω X
  have := h'.measurableSet_inter_le hτ.1 _ hA
  rw [IsStoppingTime.measurableSet_min_iff h' hτ.1] at this
  convert this.2 using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
  tauto

variable {P Q : Measure Ω}

/-- If `Q` agrees with `P` on the events of `𝓖₊` before `τ`, then `τ'` is a version of `τ` under
`Q` as well, and `Q` agrees with `P` on the events of `𝓕₊` before `τ'`. -/
theorem agree_of_agree_completed (h : τ' =ᵐ[P] τ)
    (hPQ : ∀ A, MeasurableSet[hτ.1.measurableSpace] A → Q A = P A) :
    τ' =ᵐ[Q] τ ∧ ∀ A, MeasurableSet[hτ'.1.measurableSpace] A → Q A = P A := by
  have hQ' : τ' =ᵐ[Q] τ := by
    have hm := (hτ.1.measurableSet_eq_stopping_time
      (M.mem_stoppingTimes_completedFiltration hτ').1).compl
    simp only [WithTop.coe_inj] at hm
    have h0 : P {ω | τ ω = τ' ω}ᶜ = 0 := h.symm
    have : τ =ᵐ[Q] τ' := (hPQ _ hm).trans h0
    exact this.symm
  refine ⟨hQ', fun A hA ↦ ?_⟩
  have hR {R : Measure Ω} (hR : τ' =ᵐ[R] τ) : (A ∩ {ω | τ' ω ≤ τ ω} : Set Ω) =ᵐ[R] A := by
    filter_upwards [hR] with ω hω
    exact and_iff_left hω.le
  rw [← measure_congr (hR h), ← measure_congr (hR hQ'),
    hPQ _ (M.measurableSet_inter_le_completed hτ hτ' hA)]

/-- Two random variables that are known at `τ`, one for each filtration, and are equal under `Q`
are equal under each law that agrees with `Q` before `τ`. -/
theorem ae_eq_of_agree (h : τ' =ᵐ[P] τ)
    (hPQ : ∀ A, MeasurableSet[hτ.1.measurableSpace] A → Q A = P A) {X X' : Ω → ℝ}
    (hX : StronglyMeasurable[hτ'.1.measurableSpace] X)
    (hX' : StronglyMeasurable[hτ.1.measurableSpace] X') (hXX' : X' =ᵐ[Q] X) : X' =ᵐ[P] X := by
  have hB := M.stronglyMeasurable_indicator_completed hτ hτ' hX
  have hm : MeasurableSet[hτ.1.measurableSpace]
      {ω | X' ω = {ω | τ' ω ≤ τ ω}.indicator X ω}ᶜ :=
    (measurableSet_eq_fun hX'.measurable hB.measurable).compl
  have hind {R : Measure Ω} (hR : τ' =ᵐ[R] τ) : {ω | τ' ω ≤ τ ω}.indicator X =ᵐ[R] X := by
    filter_upwards [hR] with ω hω
    exact indicator_of_mem (show τ' ω ≤ τ ω from hω.le) X
  have h0 : Q {ω | X' ω = {ω | τ' ω ≤ τ ω}.indicator X ω}ᶜ = 0 :=
    hXX'.trans (hind (M.agree_of_agree_completed hτ hτ' h hPQ).1).symm
  have : X' =ᵐ[P] {ω | τ' ω ≤ τ ω}.indicator X := (hPQ _ hm).symm.trans h0
  exact this.trans (hind h)

end Events

/-! ### Stopping times and events of `𝓖₊` -/

section Transfer

variable {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ}
  (hξ : M.IsReward T ξ) {P : Measure Ω} (hP : P ∈ M.laws)

/-! ### Conditional expectations and supermartingales -/

/-- Conditional expectations do not change. -/
theorem condExp_completedLaw {τ τ' : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes M.completedFiltration₊ 0 T) (hτ' : τ' ∈ stoppingTimes 𝓕₊ 0 T)
    (h : τ' =ᵐ[P] τ) {X : Ω → ℝ} (hX : Integrable X P) :
    (M.completedLaw hP)[X | hτ.1.measurableSpace] =ᵐ[P] P[X | hτ'.1.measurableSpace] := by
  have := M.isProbabilityMeasure hP
  have : IsProbabilityMeasure (M.completedLaw hP) := isProbabilityMeasure_extendMeasure _
  set Y := P[X | hτ'.1.measurableSpace] with hY
  have hYB : {ω | τ' ω ≤ τ ω}.indicator Y =ᵐ[P] Y := by
    filter_upwards [h] with ω hω
    exact indicator_of_mem (show τ' ω ≤ τ ω from hω.le) Y
  have hint : Integrable ({ω | τ' ω ≤ τ ω}.indicator Y) (M.completedLaw hP) :=
    (integrable_extendMeasure_iff (le_familyCompletion M.laws) _).2
      (integrable_condExp.congr hYB.symm)
  have key : {ω | τ' ω ≤ τ ω}.indicator Y =ᵐ[M.completedLaw hP]
      (M.completedLaw hP)[X | hτ.1.measurableSpace] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hτ.1.measurableSpace_le
      ((integrable_extendMeasure_iff (le_familyCompletion M.laws) _).2 hX)
      (fun _ _ _ ↦ hint.integrableOn) (fun A hA _ ↦ ?_)
      (M.stronglyMeasurable_indicator_completed hτ hτ'
        stronglyMeasurable_condExp).aestronglyMeasurable
    obtain ⟨A', hA', hAA'⟩ := measurableSpace_rightCont_le_eventuallyMeasurableSpace
      (M.completedFiltration_le_of_mem hP) hτ.1 hτ'.1 (h.mono fun ω hω ↦ congrArg _ hω)
      (fun _ ↦ WithTop.coe_ne_top) A hA
    rw [setIntegral_extendMeasure (le_familyCompletion M.laws) _ _ (hτ.1.measurableSpace_le _ hA),
      setIntegral_extendMeasure (le_familyCompletion M.laws) _ _ (hτ.1.measurableSpace_le _ hA),
      integral_congr_ae (ae_restrict_of_ae hYB), setIntegral_congr_set hAA',
      setIntegral_congr_set hAA']
    exact setIntegral_condExp hτ'.1.measurableSpace_le hX hA'
  have key' : {ω | τ' ω ≤ τ ω}.indicator Y =ᵐ[P] (M.completedLaw hP)[X | hτ.1.measurableSpace] :=
    (ae_extendMeasure_iff (le_familyCompletion M.laws) _).1 key
  exact key'.symm.trans hYB

/-- **The two filtrations have the same strong supermartingales.** -/
theorem isStrongSupermartingale_completed_iff {U : ℝ≥0 → Ω → ℝ} :
    IsStrongSupermartingale M.completedFiltration₊ T U (M.completedLaw hP) ↔
      IsStrongSupermartingale 𝓕₊ T U P := by
  have := M.isProbabilityMeasure hP
  have hR := M.completedFiltration_le_of_mem hP
  constructor
  · intro hU τ hτ
    obtain ⟨hint, hle⟩ := hU τ (M.mem_stoppingTimes_completedFiltration hτ)
    rw [integrable_extendMeasure_iff (le_familyCompletion M.laws) _] at hint
    refine ⟨hint, fun σ hσ hστ ↦ ?_⟩
    have hσ' := M.mem_stoppingTimes_completedFiltration hσ
    exact (M.condExp_completedLaw hP hσ' hσ .rfl hint).symm.le.trans
      ((ae_extendMeasure_iff (le_familyCompletion M.laws) _).1 (hle σ hσ' hστ))
  · intro hU τ hτ
    obtain ⟨τ', hτ', h⟩ := exists_mem_stoppingTimes_rightCont_ae_eq hR hτ
    have hUτ : (fun ω ↦ U (τ' ω) ω) =ᵐ[P] fun ω ↦ U (τ ω) ω := by
      filter_upwards [h] with ω hω
      rw [hω]
    have hint : Integrable (fun ω ↦ U (τ ω) ω) P := (hU τ' hτ').1.congr hUτ
    refine ⟨(integrable_extendMeasure_iff (le_familyCompletion M.laws) _).2 hint, fun σ hσ hστ ↦ ?_⟩
    obtain ⟨σ₀, hσ₀, h₀⟩ := exists_mem_stoppingTimes_rightCont_ae_eq hR hσ
    have hσ' := min_mem_stoppingTimes hσ₀ hτ'
    have h' : (fun ω ↦ min (σ₀ ω) (τ' ω)) =ᵐ[P] σ := by
      filter_upwards [h, h₀] with ω h₁ h₂
      rw [h₁, h₂, min_eq_left (hστ ω)]
    refine (ae_extendMeasure_iff (le_familyCompletion M.laws) _).2 ?_
    filter_upwards [M.condExp_completedLaw hP hσ hσ' h' hint,
      condExp_congr_ae (m := hσ'.1.measurableSpace) hUτ,
      (hU τ' hτ').2 _ hσ' fun ω ↦ min_le_right _ _, h'] with ω h₁ h₂ h₃ h₄
    rw [h₁, ← h₂]
    rwa [h₄] at h₃

/-! ### The best conditional reward -/

include hP in
/-- If `Q` agrees with `P` on the events of `𝓕₊` before `τ'`, then `τ'` is a version of `τ` under
`Q` as well, and `Q` agrees with `P` on the events of `𝓖₊` before `τ`. -/
theorem agree_completed {Q : Measure Ω} (hQ : Q ∈ M.laws) {τ τ' : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes M.completedFiltration₊ 0 T) (hτ' : τ' ∈ stoppingTimes 𝓕₊ 0 T)
    (h : τ' =ᵐ[P] τ)
    (hPQ : ∀ A, MeasurableSet[hτ'.1.measurableSpace] A → Q A = P A) :
    τ' =ᵐ[Q] τ ∧ ∀ A, MeasurableSet[hτ.1.measurableSpace] A → Q A = P A := by
  have := M.isProbabilityMeasure hP
  have := M.isProbabilityMeasure hQ
  obtain ⟨R, _, hRae⟩ := exists_isProbabilityMeasure_ae_iff P Q
  have hR := M.completedFiltration_le_eventuallyMeasurableSpace (R := R) fun N hN ↦
    measure_eq_zero_iff_ae_notMem.2 ((hRae _).2 ⟨measure_eq_zero_iff_ae_notMem.1 (hN P hP),
      measure_eq_zero_iff_ae_notMem.1 (hN Q hQ)⟩)
  obtain ⟨σ, hσ, hστ⟩ := exists_mem_stoppingTimes_rightCont_ae_eq hR hτ
  obtain ⟨hσP, hσQ⟩ := (hRae _).1 hστ
  have hQ' : τ' =ᵐ[Q] τ := by
    have hm := (hτ'.1.measurableSet_eq_stopping_time hσ.1).compl
    simp only [WithTop.coe_inj] at hm
    have h0 : P {ω | τ' ω = σ ω}ᶜ = 0 := by
      have hσP' : τ =ᵐ[P] σ := EventuallyEq.symm hσP
      have : τ' =ᵐ[P] σ := h.trans hσP'
      exact this
    have : τ' =ᵐ[Q] σ := (hPQ _ hm).trans h0
    exact this.trans hσQ
  refine ⟨hQ', fun A hA ↦ ?_⟩
  obtain ⟨A', hA', hAA'⟩ := measurableSpace_rightCont_le_eventuallyMeasurableSpace hR hτ.1 hτ'.1
    (EventuallyEq.fun_comp ((hRae _).2 ⟨h, hQ'⟩) _) (fun _ ↦ WithTop.coe_ne_top) A hA
  obtain ⟨hAP, hAQ⟩ := (hRae _).1 hAA'
  rw [measure_congr hAP, measure_congr hAQ, hPQ A' hA']

include hξ

/-- The best conditional reward at `τ` is the same for the two filtrations. -/
theorem isEssSup_completed_iff {τ τ' : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes M.completedFiltration₊ 0 T) (hτ' : τ' ∈ stoppingTimes 𝓕₊ 0 T)
    (h : τ' =ᵐ[P] τ) {Z : Ω → ℝ} :
    IsEssSup (M.completedLaw hP) (conditionalRewards M.completedFiltration₊ (completedFamily M.laws)
      T ξ (M.completedLaw hP) hτ) Z ↔ IsEssSup P (conditionalRewards 𝓕₊ M.laws T ξ P hτ') Z := by
  -- the two conditional rewards for one law `Q` and two versions `ρ`, `ρ'` of a stopping time
  have key {Q : Measure Ω} (hQ : Q ∈ M.laws) (hQτ : τ' =ᵐ[Q] τ)
      (hPQ : ∀ A, MeasurableSet[hτ.1.measurableSpace] A → Q A = P A) {ρ ρ' : Ω → ℝ≥0}
      (hρ' : ρ' ∈ stoppingTimes 𝓕₊ 0 T) (hρ : ρ' =ᵐ[Q] ρ) :
      (M.completedLaw hQ)[fun ω ↦ ξ (ρ ω) ω | hτ.1.measurableSpace] =ᵐ[P]
        Q[fun ω ↦ ξ (ρ' ω) ω | hτ'.1.measurableSpace] := by
    have hξρ : (fun ω ↦ ξ (ρ' ω) ω) =ᵐ[Q] fun ω ↦ ξ (ρ ω) ω := by
      filter_upwards [hρ] with ω hω
      rw [hω]
    exact M.ae_eq_of_agree hτ hτ' h hPQ stronglyMeasurable_condExp stronglyMeasurable_condExp
      ((M.condExp_completedLaw hQ hτ hτ' hQτ
        ((hξ.integrable Q hQ ρ' hρ').congr hξρ)).trans (condExp_congr_ae hξρ.symm))
  refine isEssSup_iff_of_ae_eq (fun _ ↦ ae_extendMeasure_iff (le_familyCompletion M.laws) _)
    (fun _ ↦ aemeasurable_extendMeasure_iff (le_familyCompletion M.laws) _) ?_ ?_
  · rintro _ ⟨Q, hQ, hPQ, ρ, hρ, hτρ, rfl⟩
    obtain ⟨hQτ, hPQ'⟩ := M.agree_completed hP hQ hτ hτ' h hPQ
    refine ⟨_, ⟨M.completedLaw hQ, ⟨Q, hQ, rfl⟩, fun A hA ↦ ?_, fun ω ↦ max (ρ ω) (τ ω),
      max_mem_stoppingTimes (M.mem_stoppingTimes_completedFiltration hρ) hτ,
      fun ω ↦ le_max_right _ _, rfl⟩, key hQ hQτ hPQ' hρ ?_⟩
    · rw [extendMeasure_apply Q _ (hτ.1.measurableSpace_le _ hA),
        extendMeasure_apply P _ (hτ.1.measurableSpace_le _ hA), hPQ' A hA]
    · filter_upwards [hQτ] with ω hω
      rw [← hω, max_eq_left (hτρ ω)]
  · rintro _ ⟨_, ⟨Q, hQ, rfl⟩, hPQ, ρ, hρ, hτρ, rfl⟩
    have := M.isProbabilityMeasure hQ
    have hPQ' (A : Set Ω) (hA : MeasurableSet[hτ.1.measurableSpace] A) : Q A = P A := by
      rw [← extendMeasure_apply Q _ (hτ.1.measurableSpace_le _ hA),
        ← extendMeasure_apply P _ (hτ.1.measurableSpace_le _ hA)]
      exact hPQ A hA
    obtain ⟨hQτ, hPQ''⟩ := M.agree_of_agree_completed hτ hτ' h hPQ'
    obtain ⟨ρ', hρ', hρρ'⟩ := exists_mem_stoppingTimes_rightCont_ae_eq
      (M.completedFiltration_le_of_mem hQ) hρ
    have hmax := max_mem_stoppingTimes hρ' hτ'
    refine ⟨_, ⟨Q, hQ, hPQ'', _, hmax, fun ω ↦ le_max_right _ _, rfl⟩, key hQ hQτ hPQ' hmax ?_⟩
    filter_upwards [hρρ', hQτ] with ω h₁ h₂
    rw [h₁, h₂, max_eq_left (hτρ ω)]

end Transfer

/-- **The two filtrations have the same Snell envelopes.** A process is a Snell envelope of `ξ` for
the stopping times of `𝓖₊` and the completed laws if and only if it is one for the stopping times of
`𝓕₊` and the laws themselves. -/
theorem isSnellEnvelope_completed_iff {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ} (hξ : M.IsReward T ξ)
    {V : ℝ≥0 → Ω → ℝ} : IsSnellEnvelope M.completedFiltration₊ (completedFamily M.laws) T ξ V ↔
      IsSnellEnvelope 𝓕₊ M.laws T ξ V := by
  constructor
  · intro h P hP τ hτ
    exact (M.isEssSup_completed_iff hξ hP (M.mem_stoppingTimes_completedFiltration hτ) hτ .rfl).1
      (h _ ⟨P, hP, rfl⟩ τ _)
  · rintro h _ ⟨P, hP, rfl⟩ τ hτ
    have := M.isProbabilityMeasure hP
    obtain ⟨τ', hτ', hττ'⟩ :=
      exists_mem_stoppingTimes_rightCont_ae_eq (M.completedFiltration_le_of_mem hP) hτ
    refine (M.isEssSup_completed_iff hξ hP hτ hτ' hττ').2 ((h P hP τ' hτ').congr ?_)
    filter_upwards [hττ'] with ω hω
    rw [hω]

end ConditionalLaws

/-! ### The aggregation theorem -/

section Aggregation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ}

/-- **Aggregation of Snell envelopes.** Let `𝒫 = M.laws` be a nonempty family of laws on a standard
Borel space with conditional families `𝒫(t, ω)`, for a filtration of countably generated
σ-algebras. Let the payoff `ξ` be optional for `𝓕₊`, with `ξ_τ` integrable at each stopping time
`τ ≤ T` under each law, and with bounded expectations. Then there are processes `V` and `W` with
`V = max ξ W`, such that every path of `W` is càdlàg and the following holds.

* `V` is a Snell envelope of `ξ` for the family, for the stopping times of `𝓕₊`, and also for those
  of the completed filtration `𝓖₊` and the completed laws.
* Under every law `V` is a strong supermartingale, and almost every path of `V` has one-sided
  limits, with `V_{t+} = W_t`.
* Every other Snell envelope that is optional for `𝓖₊` is equal to `V` up to `T`, almost surely
  under every law.
* `V` is the smallest strong supermartingale above `ξ` that is optional for `𝓖₊`, up to `T` and
  almost surely under every law.
* The supremum over the laws of the expectations of `V_0` is the value of the stopping problem.

Nothing is assumed about the paths of `ξ`. The null sets and the σ-algebras in the last three points
are those of `𝓕₊`; `ConditionalLaws.isSnellEnvelope_completed_iff` and
`ConditionalLaws.isStrongSupermartingale_completed_iff` give them for `𝓖₊`. -/
theorem exists_isSnellEnvelope (M : ConditionalLaws 𝓕)
    (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) (hne : M.laws.Nonempty)
    (hξ : M.IsReward T ξ) :
    ∃ V W : ℝ≥0 → Ω → ℝ, (V = fun t ω ↦ max (ξ t ω) (W t ω)) ∧
      (∀ ω, IsCadlag (W · ω)) ∧ Adapted M.completedFiltration₊ W ∧ W T = ξ T ∧
      IsOptionalProcess M.completedFiltration₊ V ∧
      IsSnellEnvelope 𝓕₊ M.laws T ξ V ∧
      IsSnellEnvelope M.completedFiltration₊ (completedFamily M.laws) T ξ V ∧
      (∀ P ∈ M.laws, IsStrongSupermartingale 𝓕₊ T V P ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, (∃ l, Tendsto (V · ω) (𝓝[<] t) (𝓝 l)) ∧
          (t < T → Tendsto (V · ω) (𝓝[>] t) (𝓝 (W t ω)))) ∧
      (∀ V', IsOptionalProcess M.completedFiltration₊ V' → IsSnellEnvelope 𝓕₊ M.laws T ξ V' →
        ∀ P ∈ M.laws, ∀ᵐ ω ∂P, ∀ t ≤ T, V' t ω = V t ω) ∧
      (∀ U, IsOptionalProcess M.completedFiltration₊ U →
        (∀ P ∈ M.laws, IsStrongSupermartingale 𝓕₊ T U P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, ξ t ω ≤ U t ω) →
        ∀ P ∈ M.laws, ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω ≤ U t ω) ∧
      IsLUB ((fun P ↦ ∫ ω, V 0 ω ∂P) '' M.laws) (M.value T ξ) :=
  have h := M.isSnellEnvelope_envelope h𝓕 hξ
  ⟨M.envelope T ξ, M.rightValue T ξ, rfl, M.isCadlag_rightValue, M.adapted_rightValue h𝓕 hξ,
    M.rightValue_horizon, M.isOptionalProcess_envelope h𝓕 hξ, h,
    (M.isSnellEnvelope_completed_iff hξ).2 h,
    fun _ hP ↦ ⟨M.isStrongSupermartingale_envelope h𝓕 hξ hP, M.ae_tendsto_envelope h𝓕 hξ hP⟩,
    fun _ hV' ↦ (M.isSnellEnvelope_iff h𝓕 hξ hV').1,
    fun _ hU h _ hP ↦ M.ae_envelope_le h𝓕 hξ hP hU h,
    M.isLUB_integral_envelope h𝓕 hξ hne⟩

/-- **Right-continuous payoffs have a càdlàg Snell envelope.** If, in addition, almost every path of
the payoff is right-continuous before `T` under each law, then there is a Snell envelope whose paths
are all càdlàg. For such payoffs `V = W` in `exists_isSnellEnvelope`, up to `T` and almost surely
under every law (`ConditionalLaws.ae_envelope_eq_rightValue`). -/
theorem exists_isSnellEnvelope_isCadlag (M : ConditionalLaws 𝓕)
    (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) (hξ : M.IsReward T ξ)
    (hr : ∀ P ∈ M.laws, ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (ξ · ω) (Ioi t) t) :
    ∃ V : ℝ≥0 → Ω → ℝ, (∀ ω, IsCadlag (V · ω)) ∧ Adapted M.completedFiltration₊ V ∧
      IsSnellEnvelope 𝓕₊ M.laws T ξ V ∧ ∀ P ∈ M.laws, IsStrongSupermartingale 𝓕₊ T V P := by
  have hV := isOptionalProcess_of_isCadlag (M.adapted_rightValue h𝓕 hξ) M.isCadlag_rightValue
  exact ⟨M.rightValue T ξ, M.isCadlag_rightValue, M.adapted_rightValue h𝓕 hξ,
    (M.isSnellEnvelope_iff h𝓕 hξ hV).2 fun _ hP ↦
      (M.ae_envelope_eq_rightValue h𝓕 hξ hP (hr _ hP)).mono fun _ h t ht ↦ (h t ht).symm,
    fun _ hP ↦ (M.isStrongSupermartingale_envelope h𝓕 hξ hP).congr
      (M.ae_envelope_eq_rightValue h𝓕 hξ hP (hr _ hP))⟩

end Aggregation

/-! ### One law -/

section OneLaw

variable {Ω : Type*}

/-- For one law the conditional rewards at `τ` are the conditional expectations of the rewards of
the stopping times after `τ`. -/
theorem conditionalRewards_singleton {m : MeasurableSpace Ω} (𝓗 : Filtration ℝ≥0 m) (T : ℝ≥0)
    (ξ : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓗 0 T) :
    conditionalRewards 𝓗 {P} T ξ P hτ =
      {X | ∃ ρ ∈ stoppingTimes 𝓗 0 T, τ ≤ ρ ∧ X = P[fun ω ↦ ξ (ρ ω) ω | hτ.1.measurableSpace]} := by
  ext X
  simp [conditionalRewards]

variable [mΩ : MeasurableSpace Ω]

/-- **One law.** Let `P` be a probability measure on a standard Borel space, and let the payoff `ξ`
be optional for `𝓕₊`, integrable at each stopping time and with bounded expectations. Then `ξ` has a
Snell envelope `V` under `P`, which is optional for the filtration `𝓖₊` of the family `{P}` and a
strong supermartingale above `ξ`, and the expectation of `V_0` is the value
`stoppingValue P 𝓕₊ ξ T` of the stopping problem. Nothing is assumed about the paths of `ξ`. -/
theorem exists_isSnellEnvelope_of_measure [StandardBorelSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsOptionalProcess 𝓕₊ ξ)
    (hi : ∀ τ ∈ stoppingTimes 𝓕₊ 0 T, Integrable (fun ω ↦ ξ (τ ω) ω) P) {C : ℝ}
    (hC : ∀ τ ∈ stoppingTimes 𝓕₊ 0 T, ∫ ω, ξ (τ ω) ω ∂P ≤ C) :
    ∃ V : ℝ≥0 → Ω → ℝ, (∀ t ω, ξ t ω ≤ V t ω) ∧
      IsOptionalProcess (ConditionalLaws.ofMeasure P h𝓕).completedFiltration₊ V ∧
      IsSnellEnvelope 𝓕₊ {P} T ξ V ∧ IsStrongSupermartingale 𝓕₊ T V P ∧
      ∫ ω, V 0 ω ∂P = stoppingValue P 𝓕₊ ξ T := by
  let M := ConditionalLaws.ofMeasure P h𝓕
  have hM : M.IsReward T ξ := {
    isOptional := hξ
    integrable := by
      intro P' (hP' : P' = P)
      subst P'
      exact hi
    bddAbove := by
      refine ⟨C, ?_⟩
      rintro _ ⟨P', (hP' : P' = P), τ, hτ, rfl⟩
      subst P'
      exact hC τ hτ }
  obtain ⟨V, W, hVW, -, -, -, hVo, hV, -, hS, -, -, hval⟩ :=
    exists_isSnellEnvelope M h𝓕 (singleton_nonempty P) hM
  refine ⟨V, fun t ω ↦ hVW ▸ le_max_left _ _, hVo, hV, (hS P rfl).1, ?_⟩
  have h1 := hM.isLUB_stoppingValue (singleton_nonempty P)
  rw [show M.laws = {P} from rfl, image_singleton] at h1 hval
  exact (isLUB_singleton.unique hval).trans (h1.unique isLUB_singleton)

/-- **The library's Snell envelope is the case of one law and discrete time.** Let `Z` be an adapted
integrable reward for a filtration `𝓖` in discrete time, read in continuous time along the number
`⌊t / h⌋₊` of steps of length `h`. Then `snellEnvelope P 𝓖 univ Z ⌊T / h⌋₊`, read in the same way,
is a Snell envelope of the reward for the family `{P}`. -/
theorem isSnellEnvelope_snellEnvelope {𝓖 : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (ha : Adapted 𝓖 Z) (hi : ∀ i, Integrable (Z i) P) {h : ℝ} (hh : 0 < h)
    (T : ℝ≥0) :
    IsSnellEnvelope (𝓖.indexComap (monotone_floor_div hh.le)) {P} T (fun t ω ↦ Z ⌊(t : ℝ) / h⌋₊ ω)
      fun t ω ↦ snellEnvelope P 𝓖 univ Z ⌊(T : ℝ) / h⌋₊ ⌊(t : ℝ) / h⌋₊ ω := by
  intro P' (hP' : P' = P) τ hτ
  subst P'
  rw [conditionalRewards_singleton]
  have hφ := monotone_floor_div hh.le
  -- the last grid date before `τ`, and the first contact after it
  let θ : StoppingRule (𝓖.indexComap hφ) T := ⟨τ, hτ.1, fun ω ↦ (hτ.2 ω).2⟩
  have hs (η : StoppingRule (𝓖.indexComap hφ) T) :
      IsStoppingTime 𝓖 fun ω ↦ (((η.floorDiv hφ hh).time ω : ℕ) : ℕ∞) := (η.floorDiv hφ hh).stopping
  have hσ := hs θ
  have hσT (ω : Ω) : (((θ.floorDiv hφ hh).time ω : ℕ) : ℕ∞) ≤ (⌊(T : ℝ) / h⌋₊ : ℕ) :=
    Nat.cast_le.2 ((θ.floorDiv hφ hh).le_horizon ω)
  have hm : hσ.measurableSpace = hτ.1.measurableSpace := θ.measurableSpace_floorDiv hφ hh
  have hU := stoppedValue_natCast (snellEnvelope P 𝓖 univ Z ⌊(T : ℝ) / h⌋₊) (θ.floorDiv hφ hh).time
  refine ⟨?_, ?_, fun Y hY hle ↦ ?_⟩
  · have h1 := (measurable_stoppedValue (snellEnvelope_stronglyAdapted (P := P) (X := univ) ha
      ⌊(T : ℝ) / h⌋₊).isStronglyProgressive_of_discrete hσ).mono hσ.measurableSpace_le le_rfl
    rw [hU] at h1
    exact h1.aemeasurable
  · rintro _ ⟨ρ, hρ, hτρ, rfl⟩
    let η : StoppingRule (𝓖.indexComap hφ) T := ⟨ρ, hρ.1, fun ω ↦ (hρ.2 ω).2⟩
    have h1 := condExp_stoppedValue_le_snellEnvelope (P := P) ha hi hσ (hs η)
      (fun ω ↦ Nat.cast_le.2 (hφ (hτρ ω))) fun ω ↦ Nat.cast_le.2 ((η.floorDiv hφ hh).le_horizon ω)
    rw [hU, stoppedValue_natCast, hm] at h1
    exact h1
  · -- the reward at the first contact is the envelope
    let c : StoppingRule 𝓖 ⌊(T : ℝ) / h⌋₊ := ⟨snellContactAfter P 𝓖 univ Z ⌊(T : ℝ) / h⌋₊
      fun ω ↦ (((θ.floorDiv hφ hh).time ω : ℕ) : ℕ∞), snellContactAfter_stopping ha hσ hσT,
      snellContactAfter_le _ _⟩
    have hc (ω : Ω) : (θ.floorDiv hφ hh).time ω ≤ c.time ω :=
      Nat.cast_le.1 (le_snellContactAfter (P := P) (𝓕 := 𝓖) (Z := Z) hσT ω)
    have hρ := max_mem_stoppingTimes hτ (σ := τ) (τ := (c.mulStep hφ hh).time)
      ⟨(c.mulStep hφ hh).stopping, fun ω ↦ ⟨zero_le, (c.mulStep hφ hh).le_horizon ω⟩⟩
    have hρc (ω : Ω) : ⌊((max (τ ω) ((c.mulStep hφ hh).time ω) : ℝ≥0) : ℝ) / h⌋₊ = c.time ω :=
      (hφ.map_max).trans
        ((congrArg (max _) (c.floorDiv_mulStep hφ hh ω)).trans (max_eq_right (hc ω)))
    have h1 := condExp_stoppedValue_snellContactAfter (P := P) ha hi hσ hσT
    rw [hU, stoppedValue_natCast, hm] at h1
    refine h1.symm.le.trans (hle _ ⟨_, hρ, fun ω ↦ le_max_left _ _, ?_⟩)
    simp only [hρc]
    rfl

end OneLaw

end MathFinLib
