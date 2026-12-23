/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.StoppedProcessPaths
public import MathFinLib.Probability.Martingales.StoppingRule
public import BrownianMotion.StochasticIntegral.LocalMartingale
public import Mathlib.Probability.Process.HittingTime
import MathFinLib.Probability.Martingales.ContinuousExit

/-! # Exit times of a continuous process — the localization toolkit

The first genuine **localizing sequence** for the repo's Itô tower: the exit time of the closed
exterior `{x : N ≤ |x|}`,

  `exitTime N ω = inf {t : N ≤ |B_t ω|}`  (`⊤` if `|B|` never reaches `N`),

as a stopping time for the **raw** Brownian filtration — no right-continuity needed, because the
hit set `{x : N ≤ |x|}` is *closed*. The argument is the one for any closed set `s`
(`hittingAfter_le_iff_of_isClosed`, `isStoppingTime_hittingAfter_of_isClosed`): by continuity
of paths the `sInf` is attained, making `{hittingAfter X s 0 ≤ i}` the event
`{∃ t ∈ [0,i], X_t ∈ s}`, which is the measurable rational
`⋂ₘ ⋃_{q ≤ i} {dist(X_q, s) < 1/(m+1)}` (continuity again, using only times `q ≤ i`). The
closed set is essential: the open-exterior `{N < |x|}` route only characterizes
`{exitTime < i}`, which lands in `𝓕_{i⁺}` — the right-continuous filtration the Brownian
natural filtration does not provide.

For continuous paths the exit times escape to infinity (each path is bounded on every compact
`[0,T]`), so `exitTime N ↑ ⊤` as `N → ∞` — a genuine `IsLocalizingSequence`. This is the gating
piece for the unrestricted-`C³` Itô formula (Summit C): it localizes the bounded-derivative
process formula to general `C³` `f`.

## Main definitions

* `exitTime`: the exit time `inf {t : N ≤ |B_t ω|}` of a process from `(−N, N)`, valued in
  `WithTop ℝ≥0` (`⊤` if `|B|` never reaches `N`).
* `exitCap`: the exit time of a process from a set, capped at a horizon `T`.
* `exitRule`: for a continuous adapted process and an open set, that time as a stopping rule.

## Main results

* `hittingAfter_le_iff_of_isClosed`: for a continuous path and a closed set, the hitting time is
  attained, so `hittingAfter X s n ω ≤ i` iff `X_t ω ∈ s` for some `t ∈ [n, i]`.
* `isStoppingTime_hittingAfter_of_isClosed`: the hitting time of a closed set by a continuous
  adapted process (with values in a pseudometric space) is a stopping time, for any filtration.
* `isStoppingTime_exitCap`, `mem_of_lt_exitCap`, `mem_of_le_exitCap`, `exitCap_cases`: the capped
  exit time from an open set `V` is a stopping time, the process is in `V` before it and in the
  closure of `V` up to it, and at that time it is outside `V` unless it stayed inside up to `T`.
* `measurableSet_forall_mem_of_isOpen`: for such a process and an open set `V`, the event
  `{X_s ∈ V for all s ≤ t}` is known at time `t`.
* `nullMeasurableSet_hittingAfter_le`: for a measurable process with values in a pseudometric
  space and almost surely continuous paths, and a closed set `s`, the event
  `{hittingAfter X s 0 ≤ i}` is null-measurable.
* `exists_measurableSet_ae_eq_exists_le_mem`: for an adapted process with almost surely continuous
  paths and a closed set `s`, the event `{∃ u ≤ t, X_u ∈ s}` agrees almost surely with an event
  known at time `t`.
* `exitTime_le_iff`: for a process with continuous paths, `exitTime B N ω ≤ i` iff
  `|B_s ω| ≥ N` for some `s ≤ i`.
* `isStoppingTime_exitTime_of_measurable`: for a continuous adapted process the exit time is a
  stopping time.
* `exitTime_mono`, `exitTime_tendsto_top`: exit times increase with `N` and tend to `⊤`.
* `isLocalizingSequence_exitTime_of_measurable`: the exit times of a continuous adapted process
  form a localizing sequence.
* `abs_le_of_le_exitTime`: up to a positive exit time the path stays in `[−N, N]`.
* `bot_lt_exitTime_succ`, `isLocalizingSequence_exitTime_succ`,
  `abs_stoppedProcess_exitTime_le`: for a continuous process started at `0`, the exit times from
  `(−n−1, n+1)` are positive, localise, and the process stopped there is bounded by `n + 1`.
* `martingale_stoppedProcess_of_ae_eq`: if an adapted right-continuous `B` agrees almost surely
  with a right-continuous martingale `M` on `[0, τ]` when `τ > 0`, then `B` stopped at `τ` (zeroed
  on `{τ = 0}`) is a martingale.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Prop. 4.3.6

## Tags

exit time, stopping time, localizing sequence, localization, hitting time, Itô formula, MSC 60G40,
MSC 60J65
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- The exit time of the closed exterior `{x : N ≤ |x|}`: the first time `|B|` reaches `N`,
`⊤` if it never does. -/
noncomputable def exitTime (B : ℝ≥0 → Ω → ℝ) (N : ℕ) : Ω → WithTop ℝ≥0 :=
  hittingAfter B {x : ℝ | (N : ℝ) ≤ |x|} 0

/-- A rational time `Real.toNNReal q ≤ i` within `δ` of any `s ≤ i` (approaching from below, so the
constraint `≤ i` is automatic). The boundary case `s = 0` is handled by `q = 0`. -/
lemma exists_rat_time_below {i s : ℝ≥0} (hsi : s ≤ i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, Real.toNNReal q ≤ i ∧ dist (Real.toNNReal q) s < δ := by
  rcases eq_or_lt_of_le (zero_le: (0 : ℝ≥0) ≤ s) with hs0 | hs0
  · refine ⟨0, ?_, ?_⟩
    · simp
    · rw [← hs0]; simpa using hδ
  · -- `0 < s`: pick a real rational `q` with `(s - δ) < toNNReal q < s`
    have hlt : Real.toNNReal ((s : ℝ) - δ) < s := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
      have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
      rw [max_lt_iff]; exact ⟨by linarith, this⟩
    obtain ⟨q, _, haq, hqs⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp hlt
    refine ⟨q, (le_of_lt hqs).trans hsi, ?_⟩
    rw [NNReal.dist_eq]
    have h1 : (Real.toNNReal q : ℝ) < (s : ℝ) := by exact_mod_cast hqs
    have h2 : (s : ℝ) - δ < (Real.toNNReal q : ℝ) := by
      have hc : ((Real.toNNReal ((s : ℝ) - δ) : ℝ≥0) : ℝ) < (Real.toNNReal q : ℝ) :=
        by exact_mod_cast haq
      rw [Real.coe_toNNReal'] at hc
      exact lt_of_le_of_lt (le_max_left _ _) hc
    rw [abs_of_nonpos (by linarith)]; linarith

/-- **The hitting time of a closed set by a continuous path is attained**, so its `≤` events are
path events: `hittingAfter X s n ω ≤ i ↔ ∃ t ∈ [n, i], X_t ω ∈ s`. Mathlib's `hittingAfter_le_iff`
asks for `WellFoundedLT`, which `ℝ≥0` is not; closedness of `s` and continuity of the path take its
place (`IsClosed.csInf_mem`). -/
lemma hittingAfter_le_iff_of_isClosed {β : Type*} [TopologicalSpace β] {X : ℝ≥0 → Ω → β}
    {s : Set β} (hs : IsClosed s) {ω : Ω} (hX : Continuous fun t ↦ X t ω) (n i : ℝ≥0) :
    hittingAfter X s n ω ≤ (i : WithTop ℝ≥0) ↔ ∃ t ∈ Set.Icc n i, X t ω ∈ s := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ⟨hnt, hti⟩, ht⟩ ↦
    (hittingAfter_le_of_mem hnt ht).trans (WithTop.coe_le_coe.2 hti)⟩
  have hmem := MeasureTheory.hittingAfter_mem_of_le_of_continuous hX hs h
  exact ⟨_, ⟨hmem.1, WithTop.untopA_le h⟩, hmem.2⟩

/-- **The hitting event of a closed set, at rational times.** For a continuous path and a nonempty
closed set `s`, `hittingAfter X s 0 ω ≤ i` iff for every `m` some rational time `q ≤ i` brings the
path within `1/(m+1)` of `s`: forward by continuity at the hitting time, backward because
`dist(X_t, s)` attains its minimum on the compact `[0, i]`. -/
lemma hittingAfter_le_iff_forall_infDist_lt {β : Type*} [PseudoMetricSpace β]
    {X : ℝ≥0 → Ω → β} {s : Set β} (hs : IsClosed s) (hne : s.Nonempty) {ω : Ω}
    (hX : Continuous fun t ↦ X t ω) (i : ℝ≥0) :
    hittingAfter X s 0 ω ≤ (i : WithTop ℝ≥0) ↔ ∀ m : ℕ, ∃ q : ℚ, Real.toNNReal q ≤ i ∧
      Metric.infDist (X (Real.toNNReal q) ω) s < 1 / (m + 1) := by
  rw [hittingAfter_le_iff_of_isClosed hs hX]
  have hg : Continuous fun t ↦ Metric.infDist (X t ω) s :=
    (Metric.continuous_infDist_pt s).comp hX
  constructor
  · rintro ⟨t, ⟨-, hti⟩, ht⟩ m
    obtain ⟨δ, hδ, hδc⟩ :=
      Metric.continuousAt_iff.mp hg.continuousAt (1 / (m + 1)) (by positivity)
    obtain ⟨q, hqi, hq⟩ := exists_rat_time_below hti hδ
    refine ⟨q, hqi, ?_⟩
    have h := hδc hq
    rw [Real.dist_eq, Metric.infDist_zero_of_mem ht, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  · intro h
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ i)) hg.continuousOn
    refine ⟨t, ht, (hs.mem_iff_infDist_zero hne).2 (le_antisymm ?_ Metric.infDist_nonneg)⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hqi, hq⟩ := h m
    have : Metric.infDist (X t ω) s ≤ Metric.infDist (X (Real.toNNReal q) ω) s :=
      hmin (Set.mem_Icc.mpr ⟨zero_le, hqi⟩)
    linarith

/-- The rational event of `hittingAfter_le_iff_forall_infDist_lt` is `𝓕 i`-measurable when the
process is adapted: it reads the process only at times `q ≤ i`. -/
lemma measurableSet_forall_infDist_lt {β : Type*} [PseudoMetricSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {m₀ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → β} (s : Set β) (i : ℝ≥0)
    (hXmeas : ∀ t ≤ i, Measurable[m₀] (X t)) :
    MeasurableSet[m₀] {ω | ∀ m : ℕ, ∃ q : ℚ, Real.toNNReal q ≤ i ∧
      Metric.infDist (X (Real.toNNReal q) ω) s < 1 / (m + 1)} := by
  simp only [Set.ofPred_forall, Set.ofPred_exists, ← exists_prop]
  refine .iInter fun m ↦ .iUnion fun q ↦ .iUnion fun hq ↦ ?_
  simpa using measurableSet_lt
    ((Metric.continuous_infDist_pt s).measurable.comp (hXmeas _ hq)) measurable_const

/-- **A continuous path is in a closed set at its finite hitting time.** If the hitting time of
`s` after `n` is a finite time `σ`, the path is in `s` at `σ`. Mathlib's `hittingAfter_mem_set`
needs a well-founded time order; here continuity and closedness replace it. -/
lemma hittingAfter_mem_of_isClosed {β : Type*} [TopologicalSpace β] {X : ℝ≥0 → Ω → β}
    {s : Set β} (hs : IsClosed s) {ω : Ω} (hX : Continuous fun t ↦ X t ω) {n σ : ℝ≥0}
    (hσ : hittingAfter X s n ω = σ) : X σ ω ∈ s := by
  obtain ⟨u, ⟨hnu, huσ⟩, hu⟩ := (hittingAfter_le_iff_of_isClosed hs hX n σ).1 hσ.le
  obtain rfl : u = σ := huσ.antisymm <| not_lt.1 fun h ↦
    notMem_of_lt_hittingAfter (hσ ▸ WithTop.coe_lt_coe.2 h) hnu hu
  exact hu

/-- **The hitting time of a closed set by a continuous adapted process is a stopping time**, for
any filtration: no right-continuity is needed. By `hittingAfter_le_iff_forall_infDist_lt` the event
`{τ ≤ i}` is the countable `⋂ₘ ⋃_{q ≤ i rational} {dist(X_q, s) < 1/(m+1)}`. Mathlib's
`isStoppingTime_hittingAfter_of_open` gives the open-set result for right-continuous filtrations. -/
theorem isStoppingTime_hittingAfter_of_isClosed {β : Type*} [PseudoMetricSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → β}
    (hXmeas : Adapted 𝓕 X) (hXcont : ∀ ω, Continuous fun t ↦ X t ω)
    {s : Set β} (hs : IsClosed s) : IsStoppingTime 𝓕 (hittingAfter X s 0) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [hittingAfter_empty]
    exact fun i ↦ by simp
  intro i
  convert measurableSet_forall_infDist_lt s i fun t ht ↦ (hXmeas t).mono (𝓕.mono ht) le_rfl
    using 1
  ext ω
  exact hittingAfter_le_iff_forall_infDist_lt hs hne (hXcont ω) i

/-! ### The exit time from an open set, capped at a horizon -/

section ExitCap

variable {E : Type*} {T : ℝ≥0} {X : ℝ≥0 → Ω → E} {V : Set E} {ω : Ω}

/-- The first time at which the path is outside `V`, capped at `T`. For a continuous path and an
open `V` it is attained. A first contact is a case: the exit from `{0}ᶜ`. -/
noncomputable def exitCap (T : ℝ≥0) (X : ℝ≥0 → Ω → E) (V : Set E) (ω : Ω) : ℝ≥0 :=
  (min (T : WithTop ℝ≥0) (hittingAfter X Vᶜ 0 ω)).untopA

theorem coe_exitCap (T : ℝ≥0) (X : ℝ≥0 → Ω → E) (V : Set E) (ω : Ω) :
    (exitCap T X V ω : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) (hittingAfter X Vᶜ 0 ω) :=
  coe_untopA_min _ _

theorem exitCap_le (X : ℝ≥0 → Ω → E) (V : Set E) (ω : Ω) : exitCap T X V ω ≤ T :=
  WithTop.coe_le_coe.1 ((coe_exitCap T X V ω).le.trans (min_le_left _ _))

theorem mem_of_lt_exitCap {s : ℝ≥0} (hs : s < exitCap T X V ω) : X s ω ∈ V := by
  by_contra h
  have h1 := hittingAfter_le_of_mem (zero_le (a := s)) (show X s ω ∈ Vᶜ from h)
  have h2 := (coe_exitCap T X V ω).le.trans (min_le_right _ _)
  exact hs.not_ge (WithTop.coe_le_coe.1 (h2.trans h1))

variable [TopologicalSpace E]

/-- Up to and including its exit time from `V` the process is in each closed set that contains `V`
and the starting point. -/
theorem mem_of_le_exitCap {K : Set E} (hc : Continuous fun t ↦ X t ω) (hK : IsClosed K)
    (hVK : V ⊆ K) (h0 : X 0 ω ∈ K) {s : ℝ≥0} (hs : s ≤ exitCap T X V ω) : X s ω ∈ K := by
  rcases hs.lt_or_eq with h | h
  · exact hVK (mem_of_lt_exitCap h)
  rcases eq_or_ne s 0 with rfl | hs0
  · exact h0
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs0⟩
  refine hK.mem_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio s)))
    (eventually_nhdsWithin_of_forall fun r hr ↦ hVK (mem_of_lt_exitCap (T := T) (ω := ω) ?_))
  exact h ▸ hr

/-- A time up to which the process is in the open set `V` is at most the exit time. -/
theorem le_exitCap (hV : IsOpen V) (hc : Continuous fun t ↦ X t ω) {t : ℝ≥0} (ht : t ≤ T)
    (h : ∀ s ≤ t, X s ω ∈ V) : t ≤ exitCap T X V ω := by
  apply WithTop.coe_le_coe.1
  rw [coe_exitCap, le_min_iff]
  refine ⟨WithTop.coe_le_coe.2 ht, le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨s, hs, hsV⟩ := (hittingAfter_le_iff_of_isClosed hV.isClosed_compl hc 0 t).1 hlt.le
  exact hsV (h s hs.2)

/-- If the process has not left `V` by the time `T`, the capped exit time is `T`; otherwise it is
outside `V` at that time. -/
theorem exitCap_cases (hV : IsOpen V) (hc : Continuous fun t ↦ X t ω) :
    (exitCap T X V ω = T ∧ ∀ s ≤ T, X s ω ∈ V) ∨ X (exitCap T X V ω) ω ∉ V := by
  by_cases h : ∀ s ≤ T, X s ω ∈ V
  · exact Or.inl ⟨le_antisymm (exitCap_le X V ω) (le_exitCap hV hc le_rfl h), h⟩
  · refine Or.inr ?_
    push Not at h
    obtain ⟨s, hs, hsV⟩ := h
    have hle : hittingAfter X Vᶜ 0 ω ≤ T :=
      (hittingAfter_le_of_mem (zero_le (a := s)) hsV).trans (WithTop.coe_le_coe.2 hs)
    exact hittingAfter_mem_of_isClosed hV.isClosed_compl hc (n := 0)
      ((coe_exitCap T X V ω).trans (min_eq_right hle)).symm

/-- A process that is outside `V` at the horizon is outside `V` at its capped exit time. -/
theorem notMem_exitCap (hV : IsOpen V) (hc : Continuous fun t ↦ X t ω) (hT : X T ω ∉ V) :
    X (exitCap T X V ω) ω ∉ V :=
  (exitCap_cases hV hc).resolve_left fun h ↦ hT (h.2 T le_rfl)

/-- A time before `T` up to which the process is in the open set `V` is strictly before the exit
time. -/
theorem lt_exitCap (hV : IsOpen V) (hc : Continuous fun t ↦ X t ω) {t : ℝ≥0} (ht : t < T)
    (h : ∀ s ≤ t, X s ω ∈ V) : t < exitCap T X V ω := by
  rcases exitCap_cases (T := T) hV hc with h1 | h1
  · exact ht.trans_eq h1.1.symm
  · exact lt_of_not_ge fun hle ↦ h1 (h _ hle)

/-- A process that starts in the open set `V` leaves it at a positive time. -/
theorem exitCap_pos (hV : IsOpen V) (hc : Continuous fun t ↦ X t ω) (hT : 0 < T)
    (h0 : X 0 ω ∈ V) : 0 < exitCap T X V ω :=
  lt_exitCap hV hc hT fun s hs ↦ by rwa [le_antisymm hs zero_le]

end ExitCap

section ExitRule

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {V : Set E}

/-- The capped exit time of a continuous adapted process from an open set is a stopping time, for
any filtration. -/
theorem isStoppingTime_exitCap (hV : IsOpen V) (ha : Adapted 𝓕 X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (T : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω ↦ (exitCap T X V ω : WithTop ℝ≥0) := by
  simpa only [coe_exitCap] using (isStoppingTime_const 𝓕 T).min
    (isStoppingTime_hittingAfter_of_isClosed ha hc hV.isClosed_compl)

/-- **The exit from an open set as a stopping rule** with horizon `T`: stop when the continuous
adapted process leaves `V`, and at `T` if it has not. -/
noncomputable def exitRule (hV : IsOpen V) (ha : Adapted 𝓕 X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (T : ℝ≥0) : StoppingRule 𝓕 T where
  time := exitCap T X V
  stopping := isStoppingTime_exitCap hV ha hc T
  le_horizon := exitCap_le X V

end ExitRule

/-- That a continuous adapted process stays in an open set up to time `t` is known at time `t`. -/
theorem measurableSet_forall_mem_of_isOpen {β : Type*} [PseudoMetricSpace β] [MeasurableSpace β]
    [BorelSpace β] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → β} (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) {V : Set β} (hV : IsOpen V) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | ∀ s ≤ t, X s ω ∈ V} := by
  have hset : {ω | ∀ s ≤ t, X s ω ∈ V} = {ω | hittingAfter X Vᶜ 0 ω ≤ t}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff,
      hittingAfter_le_iff_of_isClosed hV.isClosed_compl (hXc ω) 0 t]
    push Not
    exact ⟨fun h s hs ↦ h s hs.2, fun h s hs ↦ h s ⟨zero_le, hs⟩⟩
  rw [hset]
  exact (isStoppingTime_hittingAfter_of_isClosed hX hXc hV.isClosed_compl t).compl

/-- **Almost surely continuous paths: the hitting event is null-measurable.** For a measurable
process whose paths are continuous almost surely, `{hittingAfter X s 0 ≤ i}` agrees almost
everywhere with the measurable rational event of `hittingAfter_le_iff_forall_infDist_lt`. This is
the form a Brownian motion (`IsBrownianReal`, continuous paths almost surely) supplies. -/
lemma nullMeasurableSet_hittingAfter_le {β : Type*} [PseudoMetricSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {X : ℝ≥0 → Ω → β} (hXmeas : ∀ t, Measurable (X t))
    (hXcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) {s : Set β} (hs : IsClosed s) (i : ℝ≥0) :
    NullMeasurableSet {ω | hittingAfter X s 0 ω ≤ (i : WithTop ℝ≥0)} μ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [hittingAfter_empty]
  refine (measurableSet_forall_infDist_lt s i fun t _ ↦ hXmeas t).nullMeasurableSet.congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hXcont] with ω hω
  exact (hittingAfter_le_iff_forall_infDist_lt hs hne hω i).symm

/-- **Touching a closed set by time `t` is known at time `t`, up to a null event.** For an adapted
process with almost surely continuous paths and a closed set `s`, the event `{∃ u ≤ t, X_u ∈ s}`
agrees almost surely with an event of `𝓕 t`. For continuous paths it is itself in `𝓕 t`
(`measurableSet_forall_mem_of_isOpen`, for the complement). -/
theorem exists_measurableSet_ae_eq_exists_le_mem {β : Type*} [PseudoMetricSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → β}
    (hX : ∀ t, Measurable[𝓕 t] (X t)) (hXc : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) {s : Set β}
    (hs : IsClosed s) (t : ℝ≥0) :
    ∃ A, MeasurableSet[𝓕 t] A ∧ {ω | ∃ u ≤ t, X u ω ∈ s} =ᵐ[μ] A := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, @MeasurableSet.empty _ (𝓕 t), by simp⟩
  have hXt : ∀ u ≤ t, Measurable[𝓕 t] (X u) := fun u hu ↦ (hX u).mono (𝓕.mono hu) le_rfl
  refine ⟨_, measurableSet_forall_infDist_lt s t hXt, ?_⟩
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hXc] with ω hω
  refine Iff.trans ?_ (hittingAfter_le_iff_forall_infDist_lt hs hne hω t)
  simp only [hittingAfter_le_iff_of_isClosed hs hω, Set.mem_Icc, zero_le, true_and]

/-- **The closed-set `≤` characterization** (continuity ⇒ the `sInf` is attained):
`exitTime N ω ≤ i ↔ ∃ s ∈ [0,i], N ≤ |B_s ω|`. -/
lemma exitTime_le_iff (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (N : ℕ) (i : ℝ≥0) (ω : Ω) :
    exitTime B N ω ≤ (i : WithTop ℝ≥0) ↔ ∃ s ∈ Set.Icc (0 : ℝ≥0) i, (N : ℝ) ≤ |B s ω| :=
  hittingAfter_le_iff_of_isClosed (isClosed_le continuous_const continuous_abs) (hBcont ω) 0 i

/-- **The exit time of a continuous adapted process is a stopping time**, for any filtration: no
right-continuity, the hit set `{x : N ≤ |x|}` being closed
(`isStoppingTime_hittingAfter_of_isClosed`). -/
theorem isStoppingTime_exitTime_of_measurable {𝓕 : Filtration ℝ≥0 mΩ}
    (hBmeas : ∀ t, Measurable[𝓕 t] (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (N : ℕ) : IsStoppingTime 𝓕 (exitTime B N) :=
  isStoppingTime_hittingAfter_of_isClosed hBmeas hBcont
    (isClosed_le continuous_const continuous_abs)

/-- **The exit times increase with `N`** (the closed exterior shrinks, so the hit comes later or
never): `N ≤ M → exitTime N ω ≤ exitTime M ω`, pointwise in `ω`. -/
lemma exitTime_mono (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {N M : ℕ} (hNM : N ≤ M)
    (ω : Ω) : exitTime B N ω ≤ exitTime B M ω := by
  rcases eq_or_ne (exitTime B M ω) ⊤ with h | h
  · rw [h]; exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← ht, exitTime_le_iff hBcont]
    obtain ⟨s, hs_mem, hs⟩ := (exitTime_le_iff hBcont M t ω).mp ht.ge
    exact ⟨s, hs_mem, le_trans (by exact_mod_cast hNM) hs⟩

/-- `N ↦ exitTime N ω` is monotone, pointwise in `ω`. -/
lemma exitTime_monotone (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (ω : Ω) :
    Monotone fun N : ℕ ↦ exitTime B N ω :=
  fun _ _ hNM ↦ exitTime_mono hBcont hNM ω

/-- **The exit times escape to infinity.** A continuous path is bounded on every compact `[0,c]`, so
once `N` exceeds that bound the exterior is never reached before `c`; hence `exitTime N ω ↑ ⊤`. -/
lemma exitTime_tendsto_top (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (ω : Ω) :
    Tendsto (fun N : ℕ ↦ exitTime B N ω) atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro c
  obtain ⟨s, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ c))
    (continuous_abs.comp (hBcont ω)).continuousOn
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt |B s ω|
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  rw [← not_le, exitTime_le_iff hBcont]
  rintro ⟨u, hu_mem, hu⟩
  have h1 : |B u ω| ≤ |B s ω| := hs_max hu_mem
  have h2 : |B s ω| < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  linarith

/-- **The exit times of a continuous adapted process form a localizing sequence**: each is a
stopping time (closed-set route, no right-continuity), the sequence is monotone, and it escapes to
`⊤` (continuous paths are bounded on compacts). -/
theorem isLocalizingSequence_exitTime_of_measurable {𝓕 : Filtration ℝ≥0 mΩ}
    (hBmeas : ∀ t, Measurable[𝓕 t] (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) :
    IsLocalizingSequence 𝓕 (fun N ↦ exitTime B N) μ where
  isStoppingTime := isStoppingTime_exitTime_of_measurable hBmeas hBcont
  tendsto_top := Filter.Eventually.of_forall (exitTime_tendsto_top hBcont)
  mono := Filter.Eventually.of_forall (exitTime_monotone hBcont)

/-- **The path stays confined up to the exit time.** On `{s ≤ τ_N}` with `0 < s`, `|B_s| ≤ N`:
for `u < s ≤ τ_N` the exit has not happened (`|B_u| < N`), and left-continuity carries the bound
to the boundary value at `s`. -/
lemma abs_le_N_of_le_exitTime (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    {N : ℕ} {s : ℝ≥0} {ω : Ω} (hs0 : 0 < s)
    (h : (s : WithTop ℝ≥0) ≤ exitTime B N ω) : |B s ω| ≤ (N : ℝ) := by
  have hbelow : ∀ u : ℝ≥0, u < s → |B u ω| < (N : ℝ) := by
    intro u hu
    by_contra hN
    rw [not_lt] at hN
    have hle : exitTime B N ω ≤ (u : WithTop ℝ≥0) :=
      (exitTime_le_iff hBcont N u ω).mpr ⟨u, ⟨zero_le, le_refl u⟩, hN⟩
    exact absurd hle (not_le.mpr (lt_of_lt_of_le (by exact_mod_cast hu) h))
  have htend : Tendsto (fun u : ℝ≥0 ↦ |B u ω|) (𝓝[<] s) (𝓝 (|B s ω|)) :=
    (continuous_abs.comp (hBcont ω)).continuousWithinAt
  have : (𝓝[<] s).NeBot := nhdsWithin_Iio_neBot' ⟨0, hs0⟩ le_rfl
  exact le_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun u hu ↦ le_of_lt (hbelow u hu))

/-- **Up to a positive exit time the path stays in `[−N, N]`**, the time `0` included: there the
exit has not yet happened. -/
lemma abs_le_of_le_exitTime (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    {N : ℕ} {s : ℝ≥0} {ω : Ω} (hpos : ⊥ < exitTime B N ω)
    (h : (s : WithTop ℝ≥0) ≤ exitTime B N ω) : |B s ω| ≤ (N : ℝ) := by
  rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs0
  · by_contra hN
    exact hpos.not_ge <| (exitTime_le_iff hBcont N 0 ω).mpr ⟨0, ⟨le_rfl, le_rfl⟩, (not_le.mp hN).le⟩
  · exact abs_le_N_of_le_exitTime hBcont hs0 h

/-- A continuous path started at `0` leaves `(−n−1, n+1)` at a positive time. -/
lemma bot_lt_exitTime_succ (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (hB0 : ∀ ω, B 0 ω = 0) (n : ℕ) (ω : Ω) : ⊥ < exitTime B (n + 1) ω := by
  refine lt_of_not_ge fun h ↦ ?_
  obtain ⟨s, hs, hge⟩ := (exitTime_le_iff hBcont (n + 1) 0 ω).1 h
  rw [le_antisymm hs.2 zero_le, hB0, abs_zero] at hge
  exact absurd hge (not_le.2 (by positivity))

/-- The exit times from `(−n−1, n+1)` form a localizing sequence. -/
theorem isLocalizingSequence_exitTime_succ {𝓕 : Filtration ℝ≥0 mΩ}
    (hBmeas : ∀ t, Measurable[𝓕 t] (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) :
    IsLocalizingSequence 𝓕 (fun n ↦ exitTime B (n + 1)) μ where
  isStoppingTime n := isStoppingTime_exitTime_of_measurable hBmeas hBcont (n + 1)
  tendsto_top := .of_forall fun ω ↦
    (exitTime_tendsto_top hBcont ω).comp (tendsto_add_atTop_nat 1)
  mono := .of_forall fun ω _ _ h ↦ exitTime_mono hBcont (Nat.add_le_add_right h 1) ω

/-- A continuous process started at `0`, stopped when it leaves `(−n−1, n+1)`, is bounded by
`n + 1`. -/
lemma abs_stoppedProcess_exitTime_le (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (hB0 : ∀ ω, B 0 ω = 0) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stoppedProcess B (exitTime B (n + 1)) t ω| ≤ ((n + 1 : ℕ) : ℝ) :=
  abs_le_of_le_exitTime hBcont (bot_lt_exitTime_succ hBcont hB0 n ω)
    ((coe_untopA_min t _).le.trans (min_le_right _ _))

/-- **A process that is a martingale up to a stopping time, stopped there, is a martingale.** If
the adapted right-continuous `X` is almost surely the right-continuous martingale `M` on the
stochastic interval `[0, τ]` (when `τ > 0`), then `X` stopped at `τ` (and zeroed on `{τ = 0}`) is,
at each time, almost surely `M` stopped the same way, a martingale
(`Martingale.stoppedProcess_indicator`), and it is adapted
(`StronglyAdapted.stoppedProcess_indicator`). -/
theorem martingale_stoppedProcess_of_ae_eq [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hB : StronglyAdapted 𝓕 B)
    (hBc : ∀ ω, IsRightContinuous fun t ↦ B t ω) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 μ)
    (hMc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hBM : ∀ᵐ ω ∂μ, ⊥ < τ ω → ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ ω → B u ω = M u ω) :
    Martingale (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (B i)) τ) 𝓕 μ := by
  have hstop (i : ℝ≥0) :
      (fun ω ↦ stoppedProcess (fun j ↦ {ω | ⊥ < τ ω}.indicator (B j)) τ i ω)
        =ᵐ[μ] fun ω ↦ stoppedProcess (fun j ↦ {ω | ⊥ < τ ω}.indicator (M j)) τ i ω := by
    filter_upwards [hBM] with ω hω
    by_cases hpos : ⊥ < τ ω
    · have hmem : ω ∈ {ω | ⊥ < τ ω} := hpos
      rcases le_total (i : WithTop ℝ≥0) (τ ω) with hle | hge
      · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle,
          Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        exact hω hpos i hle
      · rw [stoppedProcess_eq_of_ge hge, stoppedProcess_eq_of_ge hge,
          Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hge)
        refine hω hpos (τ ω).untopA (le_of_eq ?_)
        rw [← hv]; rfl
    · have hnmem : ω ∉ {ω | ⊥ < τ ω} := hpos
      have hle : τ ω ≤ (i : WithTop ℝ≥0) := (not_lt.mp hpos).trans bot_le
      rw [stoppedProcess_eq_of_ge hle, stoppedProcess_eq_of_ge hle,
        Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem]
  refine ⟨hB.stoppedProcess_indicator hBc hτ, fun i j hij ↦ ?_⟩
  exact (condExp_congr_ae (hstop j)).trans <|
    ((hM.stoppedProcess_indicator hMc hτ).2 i j hij).trans (hstop i).symm

end MathFinLib
