/-
Copyright (c) 2026 axknxla, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hitting times of closed and open sets

A continuous path is in a closed set `s` at the first time it hits it, so the hitting time is at
most `i` exactly when the path is in `s` at some time up to `i`. Mathlib's `hittingAfter_le_iff`
asks for a well-founded order of the times, which `ℝ≥0` is not; closedness of `s` and continuity of
the path take its place.

The event that a continuous path meets `s` during `[n, i]` can be read from countably many of its
values in `[n, i]`: for every `m` one of them is within `1 / (m + 1)` of `s`. So the hitting time
of a closed set by a continuous adapted process is a stopping time for any filtration, with no right
continuity. For an open set only `{τ < i}` is described by countably many values, which needs right
continuity of the paths alone and gives a stopping time when the filtration is right-continuous.

The hitting times of `{x | n ≤ ‖x‖}` for `n = 0, 1, …` localise a continuous adapted process: at
positive times up to the `n`-th one its norm is at most `n`.

## Main results

* `hittingAfter_le_iff_of_isClosed`, `hittingAfter_mem_of_isClosed`: the hitting time of a closed
  set is attained.
* `mem_of_le_hittingAfter`: at the times after `n` up to the hitting time of `s` after `n`, that
  time included, the path is in every closed set that contains the complement of `s`.
* `isStoppingTime_hittingAfter_of_open`: the hitting time of an open set by an adapted process with
  right-continuous paths is a stopping time of a right-continuous filtration.
* `exists_measurableSet_iff_exists_mem_of_isClosed`: meeting a closed set during `[n, i]` is an
  event of the values in `[n, i]`.
* `isStoppingTime_hittingAfter_of_isClosed`: the hitting time of a closed set by a continuous
  adapted process is a stopping time.
* `nullMeasurableSet_hittingAfter_le`, `exists_measurableSet_ae_eq_exists_le_mem`: the same events
  for paths that are continuous almost surely.
* `StronglyAdapted.isLocalizingSequence_hittingAfter_norm`: the hitting times of the levels of the
  norm form a localizing sequence.
* `norm_stoppedIndicator_hittingAfter_le`: the process stopped at such a time, and set to zero when
  it starts beyond the level, is bounded by the level.
* `norm_stoppedProcess_hittingAfter_le`: the stopped process itself is bounded by the level, if it
  starts there.
* `le_hittingAfter_norm_of_forall_lt`: the hitting time of a level is at least `T` if the norm stays
  below the level up to `T`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 4.3.6

## Tags

hitting time, first exit, stopping time, localizing sequence, continuous adapted process, MSC 60G40,
MSC 60G44
-/

@[expose] public section

open Filter Set TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology

namespace MathFinLib

variable {Ω ι β : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] {X : ι → Ω → β} {s : Set β} {ω : Ω}

/-! ### One path -/

section Path

variable [TopologicalSpace β]

/-- **The hitting time of a closed set by a continuous path is attained**, so its `≤` events are
path events: `hittingAfter X s n ω ≤ i ↔ ∃ t ∈ [n, i], X t ω ∈ s`. -/
lemma hittingAfter_le_iff_of_isClosed (hs : IsClosed s) (hX : Continuous fun t ↦ X t ω) (n i : ι) :
    hittingAfter X s n ω ≤ i ↔ ∃ t ∈ Icc n i, X t ω ∈ s := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ⟨hnt, hti⟩, ht⟩ ↦
    (hittingAfter_le_of_mem hnt ht).trans (WithTop.coe_le_coe.2 hti)⟩
  rw [hittingAfter] at h
  split at h
  next hx =>
    have hcl : IsClosed {u | n ≤ u ∧ X u ω ∈ s} := isClosed_Ici.inter (hs.preimage hX)
    have hmem := hcl.csInf_mem hx ⟨n, fun _ hu ↦ hu.1⟩
    exact ⟨_, ⟨hmem.1, WithTop.coe_le_coe.1 h⟩, hmem.2⟩
  next => exact ((WithTop.coe_lt_top i).not_ge h).elim

/-- **A continuous path is in a closed set at its finite hitting time.** -/
lemma hittingAfter_mem_of_isClosed (hs : IsClosed s) (hX : Continuous fun t ↦ X t ω) {n σ : ι}
    (hσ : hittingAfter X s n ω = σ) : X σ ω ∈ s := by
  obtain ⟨u, ⟨hnu, huσ⟩, hu⟩ := (hittingAfter_le_iff_of_isClosed hs hX n σ).1 hσ.le
  obtain rfl : u = σ := huσ.antisymm <| not_lt.1 fun h ↦
    notMem_of_lt_hittingAfter (hσ ▸ WithTop.coe_lt_coe.2 h) hnu hu
  exact hu

/-- `hittingAfter_mem_of_isClosed` with the time written as `stoppedProcess` writes it. -/
lemma hittingAfter_untopA_mem_of_isClosed [Nonempty ι] (hs : IsClosed s)
    (hX : Continuous fun t ↦ X t ω) {n : ι} (h : hittingAfter X s n ω ≠ ⊤) :
    X (hittingAfter X s n ω).untopA ω ∈ s :=
  hittingAfter_mem_of_isClosed hs hX (by rw [WithTop.untopA_eq_untop h, WithTop.coe_untop])

/-- **A continuous path does not jump over a boundary.** At a time after `n` that is at most the
hitting time of `s` after `n`, the path is in every closed set that contains the complement of
`s`. -/
theorem mem_of_le_hittingAfter [DenselyOrdered ι] {K : Set β} (hK : IsClosed K) (hsK : sᶜ ⊆ K)
    (hX : Continuous fun t ↦ X t ω) {n t : ι} (hnt : n < t) (ht : t ≤ hittingAfter X s n ω) :
    X t ω ∈ K := by
  have h : closure (Ico n t) ⊆ {u | X u ω ∈ K} :=
    (hK.preimage hX).closure_subset_iff.2 fun u hu ↦
      hsK (notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.2 hu.2).trans_le ht) hu.1)
  rw [closure_Ico hnt.ne] at h
  exact h (right_mem_Icc.2 hnt.le)

end Path

/-- The hitting times of the levels `{x | n ≤ ‖x‖}` by a continuous path tend to infinity: the path
is bounded on every compact interval. -/
theorem tendsto_hittingAfter_norm_atTop [SeminormedAddGroup β] (hX : Continuous fun t ↦ X t ω)
    (a : ι) : Tendsto (fun n : ℕ ↦ hittingAfter X {x | n ≤ ‖x‖} a ω) atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := t)).exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← not_le, hittingAfter_le_iff_of_isClosed (isClosed_le continuous_const continuous_norm) hX]
  rintro ⟨u, hu, hnu : (n : ℝ) ≤ ‖X u ω‖⟩
  exact (hN.trans_le (Nat.cast_le.2 hn)).not_ge (hnu.trans (hC u hu))

/-! ### The hitting events -/

section Event

variable [SecondCountableTopology ι] [PseudoMetricSpace β] [MeasurableSpace β]
  [OpensMeasurableSpace β]

/-- **Meeting a closed set during `[n, i]` is an event of the values in `[n, i]`.** In any σ-algebra
for which `X t` is measurable at the times `t ∈ [n, i]` there is an event `A` such that a path that
is continuous on `[n, i]` is in `A` exactly when it is in the closed set `s` at a time of `[n, i]`.

`A` asks, for every `m`, for a time in a countable dense subset of `[n, i]` at which the path is
within `1 / (m + 1)` of `s`. On a continuous path the distance to `s` then attains the value `0`. -/
theorem exists_measurableSet_iff_exists_mem_of_isClosed {m₀ : MeasurableSpace Ω} (hs : IsClosed s)
    {n i : ι} (hX : ∀ t ∈ Icc n i, Measurable (X t)) :
    ∃ A, MeasurableSet A ∧ ∀ ω, ContinuousOn (fun t ↦ X t ω) (Icc n i) →
      (ω ∈ A ↔ ∃ t ∈ Icc n i, X t ω ∈ s) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, .empty, by simp⟩
  obtain ⟨D, hD, hd⟩ := exists_countable_dense (Icc n i)
  refine ⟨⋂ m : ℕ, ⋃ t ∈ D, {ω | Metric.infDist (X t ω) s < 1 / (m + 1)},
    .iInter fun m ↦ .biUnion hD fun t _ ↦ measurableSet_lt
      ((Metric.continuous_infDist_pt s).measurable.comp (hX t t.2)) measurable_const,
    fun ω hω ↦ ?_⟩
  have hg : Continuous fun t : Icc n i ↦ Metric.infDist (X t ω) s :=
    (Metric.continuous_infDist_pt s).comp hω.restrict
  simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · intro h
    have : Nonempty (Icc n i) := ⟨(h 0).choose⟩
    obtain ⟨t, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
    refine ⟨t, t.2, (hs.mem_iff_infDist_zero hne).2 (le_antisymm ?_ Metric.infDist_nonneg)⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨u, -, hu⟩ := h m
    rw [zero_add]
    exact (isMinOn_iff.1 hmin u (mem_univ u)).trans_lt (hu.trans hm)
  · rintro ⟨t, ht, hts⟩ m
    refine hd.exists_mem_open (isOpen_lt hg continuous_const) ⟨⟨t, ht⟩, ?_⟩
    rw [mem_ofPred_eq, Metric.infDist_zero_of_mem hts]
    positivity

variable {m₀ : MeasurableSpace Ω} {𝓕 : Filtration ι m₀} {μ : Measure Ω}

/-- **The hitting time of a closed set by a continuous adapted process is a stopping time**, for any
filtration. -/
theorem isStoppingTime_hittingAfter_of_isClosed (hXm : Adapted 𝓕 X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hs : IsClosed s) {n : ι} :
    IsStoppingTime 𝓕 (hittingAfter X s n) := by
  intro i
  obtain ⟨A, hA, hAi⟩ := exists_measurableSet_iff_exists_mem_of_isClosed (m₀ := 𝓕 i) hs
    (n := n) (i := i) fun t ht ↦ (hXm t).mono (𝓕.mono ht.2) le_rfl
  convert hA using 1
  ext ω
  exact (hittingAfter_le_iff_of_isClosed hs (hXc ω) n i).trans (hAi ω (hXc ω).continuousOn).symm

/-- **The hitting events of an almost surely continuous process are null-measurable.** This is the
form a Brownian motion (`IsBrownianReal`, continuous paths almost surely) supplies. -/
lemma nullMeasurableSet_hittingAfter_le (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) (hs : IsClosed s) (n i : ι) :
    NullMeasurableSet {ω | hittingAfter X s n ω ≤ i} μ := by
  obtain ⟨A, hA, hAi⟩ := exists_measurableSet_iff_exists_mem_of_isClosed hs
    (n := n) (i := i) fun t _ ↦ hXm t
  refine hA.nullMeasurableSet.congr ?_
  rw [eventuallyEqSet_iff]
  filter_upwards [hXc] with ω hω
  exact (hAi ω hω.continuousOn).trans (hittingAfter_le_iff_of_isClosed hs hω n i).symm

end Event

/-- **The hitting time of an open set is a stopping time** of a right-continuous filtration, for an
adapted process with right-continuous paths: `{τ < i}` is the union of the events `{X q ∈ s}` over
the times `q ∈ [n, i)` of a countable dense set. -/
theorem isStoppingTime_hittingAfter_of_open [SecondCountableTopology ι] [DenselyOrdered ι]
    [NoMaxOrder ι] [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {m₀ : MeasurableSpace Ω} {𝓕 : Filtration ι m₀} [𝓕.IsRightContinuous] (hXa : Adapted 𝓕 X)
    (hXr : ∀ ω, IsRightContinuous fun t ↦ X t ω) (hs : IsOpen s) (n : ι) :
    IsStoppingTime 𝓕 (hittingAfter X s n) := by
  obtain ⟨D, hD, hd⟩ := exists_countable_dense ι
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun i ↦ ?_
  have : {ω | hittingAfter X s n ω < i} = ⋃ q ∈ {q ∈ D | n ≤ q ∧ q < i}, X q ⁻¹' s := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop, hittingAfter_lt_iff]
    constructor
    · rintro ⟨r, hr, hrs⟩
      obtain ⟨b, hb, hbs⟩ := (nhdsGT_basis_of_exists_gt ⟨i, hr.2⟩).eventually_iff.1
        ((hXr ω r).eventually (hs.mem_nhds hrs))
      obtain ⟨q, hqD, hq⟩ := hd.exists_between (lt_min hb hr.2)
      exact ⟨q, ⟨hqD, hr.1.trans hq.1.le, hq.2.trans_le (min_le_right _ _)⟩,
        hbs ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩⟩
    · rintro ⟨q, hq, hqs⟩
      exact ⟨q, hq.2, hqs⟩
  rw [this]
  exact MeasurableSet.biUnion (hD.mono fun q hq ↦ hq.1) fun q hq ↦
    𝓕.mono hq.2.2.le _ (hXa q hs.measurableSet)

/-- **Touching a closed set by time `t` is known at time `t`, up to a null event.** For an adapted
process with almost surely continuous paths and a closed set `s`, the event `{∃ u ≤ t, X u ∈ s}`
agrees almost surely with an event of `𝓕 t`. -/
theorem exists_measurableSet_ae_eq_exists_le_mem {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [PseudoMetricSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {m₀ : MeasurableSpace Ω} {𝓕 : Filtration ι m₀}
    {μ : Measure Ω} {X : ι → Ω → β} (hXm : Adapted 𝓕 X)
    (hXc : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) (hs : IsClosed s) (t : ι) :
    ∃ A, MeasurableSet[𝓕 t] A ∧ {ω | ∃ u ≤ t, X u ω ∈ s} =ᵐ[μ] A := by
  obtain ⟨A, hA, hAt⟩ := exists_measurableSet_iff_exists_mem_of_isClosed (m₀ := 𝓕 t) hs
    (n := ⊥) (i := t) fun u hu ↦ (hXm u).mono (𝓕.mono hu.2) le_rfl
  refine ⟨A, hA, ?_⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [hXc] with ω hω
  simpa only [mem_ofPred_eq, mem_Icc, bot_le, true_and] using (hAt ω hω.continuousOn).symm

end MathFinLib

namespace MeasureTheory

open MathFinLib

/-! ### The levels of the norm -/

section Norm

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {𝓕 : Filtration ι m}
  {S : ι → Ω → E} [SeminormedAddCommGroup E]

/-- The first time after `a` at which the norm reaches a level is a stopping time. The filtration
need only make the continuous process adapted. -/
theorem StronglyAdapted.isStoppingTime_hittingAfter_norm (ha : StronglyAdapted 𝓕 S)
    (hc : ∀ ω, Continuous fun t ↦ S t ω) (c : ℝ) (a : ι) :
    IsStoppingTime 𝓕 (hittingAfter S {x | c ≤ ‖x‖} a) :=
  isStoppingTime_hittingAfter_of_isClosed (X := fun t ω ↦ ‖S t ω‖) (s := Ici c)
    (fun t ↦ (ha t).norm.measurable) (fun ω ↦ (hc ω).norm) isClosed_Ici

/-- The hitting times of the levels `0, 1, 2, …` of the norm form a localizing sequence for any law.
They tend to infinity on every path. -/
theorem StronglyAdapted.isLocalizingSequence_hittingAfter_norm (ha : StronglyAdapted 𝓕 S)
    (hc : ∀ ω, Continuous fun t ↦ S t ω) (a : ι) (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun n : ℕ ↦ hittingAfter S {x | n ≤ ‖x‖} a) P where
  isStoppingTime n := ha.isStoppingTime_hittingAfter_norm hc n a
  tendsto_top := ae_of_all P fun ω ↦ tendsto_hittingAfter_norm_atTop (hc ω) a
  mono := ae_of_all P fun ω i j hij ↦ hittingAfter_apply_anti S a ω
    fun x (hx : (j : ℝ) ≤ ‖x‖) ↦ show (i : ℝ) ≤ ‖x‖ from (Nat.cast_le.2 hij).trans hx

end Norm

/-- With the convention of `Locally`, exiting the ball at the initial time gives a
zero process. At a later exit, continuity rules out any overshoot. -/
theorem norm_stoppedIndicator_hittingAfter_le {Ω ι E : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [DenselyOrdered ι] [SeminormedAddCommGroup E] {S : ι → Ω → E}
    (hc : ∀ ω, Continuous fun t ↦ S t ω) {c : ℝ} (hc₀ : 0 ≤ c) (t : ι) (ω : Ω) :
    let τ := hittingAfter S {x | c ≤ ‖x‖} ⊥
    ‖stoppedProcess (fun s ↦ {ω | ⊥ < τ ω}.indicator (S s)) τ t ω‖ ≤ c := by
  intro τ
  rw [stoppedProcess_indicator_comm]
  by_cases h : ω ∈ {ω | ⊥ < τ ω}
  · rw [indicator_of_mem h, stoppedProcess]
    have hu : ((min (t : WithTop ι) (τ ω)).untopA : WithTop ι) ≤ τ ω := by
      rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)),
        WithTop.coe_untop]
      exact min_le_right _ _
    rcases (bot_le (a := (min (t : WithTop ι) (τ ω)).untopA)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact (not_le.1 fun hn ↦ (show ⊥ < τ ω from h).not_ge (hittingAfter_le_of_mem bot_le hn)).le
    · have hs : {x : E | c ≤ ‖x‖}ᶜ ⊆ {x | ‖x‖ ≤ c} := fun x hx ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
        exact hx.le
      exact mem_of_le_hittingAfter (isClosed_le continuous_norm continuous_const) hs (hc ω) h0 hu
  · rw [indicator_of_notMem h, norm_zero]
    exact hc₀

/-- A continuous process stopped when its norm reaches the level `c` stays in the ball of radius
`c`, if it starts there. -/
theorem norm_stoppedProcess_hittingAfter_le {Ω ι E : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι] [SeminormedAddCommGroup E]
    {S : ι → Ω → E} (hc : ∀ ω, Continuous fun t ↦ S t ω) {c : ℝ} {ω : Ω} (h0 : ‖S ⊥ ω‖ ≤ c)
    (t : ι) : ‖stoppedProcess S (hittingAfter S {x | c ≤ ‖x‖} ⊥) t ω‖ ≤ c := by
  have h := norm_stoppedIndicator_hittingAfter_le hc ((norm_nonneg _).trans h0) t ω
  dsimp only at h
  rw [stoppedProcess_indicator_comm] at h
  by_cases hω : ω ∈ {ω | ⊥ < hittingAfter S {x | c ≤ ‖x‖} ⊥ ω}
  · rwa [indicator_of_mem hω] at h
  · have h1 : hittingAfter S {x | c ≤ ‖x‖} ⊥ ω = ⊥ := le_bot_iff.1 (not_lt.1 hω)
    rwa [stoppedProcess, h1, min_eq_right bot_le]

/-- If the norm of a continuous path is below the level `c` at all times up to `T`, the path does
not reach the level before `T`. -/
theorem le_hittingAfter_norm_of_forall_lt {Ω ι E : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SeminormedAddCommGroup E] {S : ι → Ω → E} {ω : Ω}
    (hc : Continuous fun t ↦ S t ω) {c : ℝ} {T : ι} (h : ∀ t ≤ T, ‖S t ω‖ < c) :
    (T : WithTop ι) ≤ hittingAfter S {x | c ≤ ‖x‖} ⊥ ω := by
  by_contra h1
  obtain ⟨t, ht, hct⟩ := (hittingAfter_le_iff_of_isClosed
    (isClosed_le continuous_const continuous_norm) hc _ _).1 (not_le.1 h1).le
  exact (h t ht.2).not_ge hct

end MeasureTheory
