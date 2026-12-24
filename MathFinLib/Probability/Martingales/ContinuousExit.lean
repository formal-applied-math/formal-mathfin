/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.LocalProperty

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exit times of continuous adapted processes

A closed level set is hit at its infimum. On each compact interval the running maximum
can be tested on a countable dense set of dates. This proves the stopping-time property
without right continuity of the filtration. The norm levels then give a localizing
sequence with a deterministic pathwise bound at each level.

## Main results

* `StronglyAdapted.isStoppingTime_hittingAfter_norm` proves the stopping-time property.
* `norm_stoppedIndicator_hittingAfter_le` bounds the stopped process when trading is
  suppressed on paths already stopped at the initial time.
* `StronglyAdapted.isLocalizingSequence_hittingAfter_norm` assembles a localising sequence.

## Tags

first exit, stopping time, continuous adapted process, MSC 60G40, MSC 60G44
-/

@[expose] public section

open Filter Set TopologicalSpace ProbabilityTheory

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] {𝓕 : Filtration ι m} {S : ι → Ω → E}

/-- A continuous path belongs to the closed target at the first hit,
provided the hit has occurred by a finite date. -/
lemma hittingAfter_mem_of_le_of_continuous [TopologicalSpace E] {B : Set E}
    {ω : Ω} {n t : ι} (hc : Continuous (fun u ↦ S u ω)) (hB : IsClosed B)
    (h : hittingAfter S B n ω ≤ t) :
    n ≤ (hittingAfter S B n ω).untopA ∧ S (hittingAfter S B n ω).untopA ω ∈ B := by
  rw [hittingAfter] at h ⊢
  split at h
  next hx =>
    have hcl : IsClosed {u | n ≤ u ∧ S u ω ∈ B} :=
      (isClosed_Ici (a := n)).inter (hB.preimage hc)
    rw [ite_eq_left hx]
    simpa using hcl.csInf_mem hx (OrderBot.bddBelow _)
  next => exact ((WithTop.coe_lt_top t).not_ge h).elim

lemma hittingAfter_bot_mem_of_le_of_continuous [TopologicalSpace E] {B : Set E}
    {ω : Ω} {t : ι} (hc : Continuous (fun u ↦ S u ω)) (hB : IsClosed B)
    (h : hittingAfter S B ⊥ ω ≤ t) :
    S (hittingAfter S B ⊥ ω).untopA ω ∈ B :=
  (hittingAfter_mem_of_le_of_continuous hc hB h).2

/-- A continuous path has hit a closed set by `t` iff it belongs to the set at some
date at or before `t`. The empty hit set gives the extra point at infinity. -/
lemma hittingAfter_bot_le_iff_of_continuous [TopologicalSpace E] {B : Set E}
    {ω : Ω} {t : ι} (hc : Continuous (fun u ↦ S u ω)) (hB : IsClosed B) :
    hittingAfter S B ⊥ ω ≤ t ↔ ∃ u ≤ t, S u ω ∈ B := by
  constructor
  · intro h
    exact ⟨_, WithTop.untopA_le h, hittingAfter_bot_mem_of_le_of_continuous hc hB h⟩
  · rintro ⟨u, hu, hB'⟩
    exact (hittingAfter_le_of_mem bot_le hB').trans (WithTop.coe_le_coe.mpr hu)

variable [NormedAddCommGroup E]

lemma exists_max_norm (hc : ∀ ω, Continuous (fun u ↦ S u ω)) (ω : Ω) (t : ι) :
    ∃ u ≤ t, ∀ s ≤ t, ‖S s ω‖ ≤ ‖S u ω‖ := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (bot_le : ⊥ ≤ t))
    (hc ω).norm.continuousOn
  exact ⟨u, hu.2, fun s hs ↦ hm ⟨bot_le, hs⟩⟩

/-- The first time the norm reaches a level is a stopping time. The filtration need
only make the continuous process adapted. -/
theorem StronglyAdapted.isStoppingTime_hittingAfter_norm [SecondCountableTopology ι]
    (ha : StronglyAdapted 𝓕 S) (hc : ∀ ω, Continuous (fun u ↦ S u ω)) (c : ℝ) :
    IsStoppingTime 𝓕 (hittingAfter S {x | c ≤ ‖x‖} ⊥) := by
  intro t
  let : Nonempty (Iic t) := ⟨⟨t, le_rfl⟩⟩
  let d := denseSeq (Iic t)
  have hd : DenseRange d := denseRange_denseSeq _
  have hB : IsClosed {x : E | c ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have he : {ω | hittingAfter S {x | c ≤ ‖x‖} ⊥ ω ≤ t}ᶜ =
      ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < c), ⋂ k, {ω | ‖S (d k) ω‖ ≤ q} := by
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_iInter,
      hittingAfter_bot_le_iff_of_continuous (hc ω) hB]
    constructor
    · intro h
      obtain ⟨u, hu, hm⟩ := exists_max_norm hc ω t
      obtain ⟨q, hq, hqc⟩ := exists_rat_btwn (show ‖S u ω‖ < c from
        lt_of_not_ge fun h' ↦ h ⟨u, hu, h'⟩)
      exact ⟨q, hqc, fun k ↦ (hm _ (d k).2).trans hq.le⟩
    · rintro ⟨q, hq, hdq⟩ ⟨u, hu, h⟩
      have huq : ∀ v : Iic t, ‖S v ω‖ ≤ q := fun v ↦
        hd.induction_on (p := fun v ↦ ‖S v ω‖ ≤ q) v
          (isClosed_le ((hc ω).comp continuous_subtype_val).norm continuous_const) hdq
      exact hq.not_ge (h.trans (huq ⟨u, hu⟩))
  rw [← MeasurableSet.compl_iff, he]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun k ↦ ?_
  exact 𝓕.mono (d k).2 _ (measurableSet_le (ha _).norm.measurable measurable_const)

/-- With the convention of `Locally`, exiting the ball at the initial time gives a
zero process. At a later exit, continuity rules out any overshoot. -/
theorem norm_stoppedIndicator_hittingAfter_le [DenselyOrdered ι]
    (hc : ∀ ω, Continuous (fun u ↦ S u ω)) {c : ℝ} (hc₀ : 0 ≤ c) (t : ι) (ω : Ω) :
    let τ := hittingAfter S {x | c ≤ ‖x‖} ⊥
    ‖stoppedProcess (fun s ↦ {ω | ⊥ < τ ω}.indicator (S s)) τ t ω‖ ≤ c := by
  let τ := hittingAfter S {x | c ≤ ‖x‖} ⊥
  change ‖stoppedProcess (fun s ↦ {ω | ⊥ < τ ω}.indicator (S s)) τ t ω‖ ≤ c
  rw [stoppedProcess_indicator_comm]
  by_cases h : ω ∈ {ω | ⊥ < τ ω}
  · rw [indicator_of_mem h]
    have hbot : ‖S ⊥ ω‖ < c := by
      refine lt_of_not_ge fun hn ↦ (show ⊥ < τ ω from h).not_ge ?_
      exact hittingAfter_le_of_mem bot_le hn
    let u := (min (↑t) (τ ω)).untopA
    change ‖S u ω‖ ≤ c
    by_contra! hu
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc (bot_le : ⊥ ≤ u)
      (hc ω).norm.continuousOn (show c ∈ Icc (‖S ⊥ ω‖) (‖S u ω‖) from ⟨hbot.le, hu.le⟩)
    have hsu : s < u := lt_of_le_of_ne hs.2 (by rintro rfl; exact hu.ne he.symm)
    have hle : τ ω ≤ s := hittingAfter_le_of_mem bot_le (le_of_eq he.symm)
    exact hsu.not_ge (WithTop.untopA_le ((min_le_right _ _).trans hle))
  · rw [indicator_of_notMem h, norm_zero]
    exact hc₀

/-- Exits from the balls of integer radius form a localizing sequence for any law.
They tend to infinity on every path. -/
theorem StronglyAdapted.isLocalizingSequence_hittingAfter_norm
    [SecondCountableTopology ι] (ha : StronglyAdapted 𝓕 S)
    (hc : ∀ ω, Continuous (fun u ↦ S u ω)) (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun n : ℕ ↦ hittingAfter S {x | n ≤ ‖x‖} ⊥) P := by
  let τ := fun n : ℕ ↦ hittingAfter S {x | n ≤ ‖x‖} ⊥
  have he (ω : Ω) (n : ℕ) (t : ι) : τ n ω ≤ t ↔ ∃ u ≤ t, (n : ℝ) ≤ ‖S u ω‖ :=
    hittingAfter_bot_le_iff_of_continuous (hc ω) (isClosed_le continuous_const continuous_norm)
  refine ⟨⟨fun n ↦ ha.isStoppingTime_hittingAfter_norm hc n, ae_of_all P fun ω ↦ ?_⟩,
    ae_of_all P fun ω i j hij ↦ ?_⟩
  · refine tendsto_order.mpr ⟨?_, fun _ h ↦ (not_top_lt h).elim⟩
    intro a ha'
    cases a using WithTop.recTopCoe with
    | top => exact (lt_irrefl _ ha').elim
    | coe t =>
      obtain ⟨u, _, hm⟩ := exists_max_norm hc ω t
      obtain ⟨N, hN⟩ := exists_nat_gt ‖S u ω‖
      filter_upwards [eventually_ge_atTop N] with n hn
      refine lt_of_not_ge fun h ↦ ?_
      obtain ⟨s, hs, hns⟩ := (he ω n t).mp h
      exact hN.not_ge ((Nat.cast_le.mpr hn).trans (hns.trans (hm s hs)))
  · change τ i ω ≤ τ j ω
    cases h : τ j ω using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      obtain ⟨s, hs, hjs⟩ := (he ω j t).mp h.le
      exact (he ω i t).mpr ⟨s, hs, (Nat.cast_le.mpr hij).trans hjs⟩

end MeasureTheory
