/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.ContinuousExit
public import MathFinLib.Probability.Martingales.StoppedProcessPaths
public import MathFinLib.Probability.Martingales.StoppingRule
public import BrownianMotion.StochasticIntegral.LocalMartingale

/-!
# Exit times of a continuous process

Two times at which a continuous adapted process `X : ℝ≥0 → Ω → E` leaves a set.

* `exitCap T X V`: the first time the process is outside the set `V`, or `T` if it stays in `V` up
  to `T`. For an open `V` the process is outside `V` at that time unless it stayed inside up to `T`.
  It is a finite stopping time, a stopping rule with horizon `T` (`exitRule`), and the time to use
  when a problem names a region: a barrier, a continuation region, the domain of a function.
* `exitTime B N`: the first time `|B|` reaches the level `N`, with no horizon and the value `⊤` if
  it never does. The times for `N = 0, 1, 2, …` are a localizing sequence, and at positive times up
  to the `N`-th one the process is in `[−N, N]`. This is the sequence that localises a continuous
  local martingale.

The second, and the first for an open `V`, are hitting times of a closed set, so they are stopping
times for any filtration (`isStoppingTime_hittingAfter_of_isClosed`).

## Main definitions

* `exitCap`: the exit time of a process from a set, capped at a horizon `T`.
* `exitRule`: for a continuous adapted process and an open set, that time as a stopping rule.
* `exitTime`: the first time `|B|` reaches the level `N`, valued in `WithTop ℝ≥0`.

## Main results

* `isStoppingTime_exitCap`, `mem_of_lt_exitCap`, `mem_of_le_exitCap`, `exitCap_cases`: the capped
  exit time from an open set `V` is a stopping time, the process is in `V` before it and, if it
  starts in the closure of `V`, in the closure up to it, and at that time it is outside `V` unless
  it stayed inside up to `T`.
* `exitCap_mono`: the exit time grows with the horizon and with the set.
* `exists_forall_le_exitCap_ball`: the exit times from large balls pass every fixed time.
* `measurableSet_forall_mem_of_isOpen`: for such a process and an open set `V`, the event
  `{X_s ∈ V for all s ≤ t}` is known at time `t`.
* `isStoppingTime_exitTime_of_measurable`, `isLocalizingSequence_exitTime_of_measurable`: the exit
  times of a continuous adapted process are stopping times and form a localizing sequence.
* `exitTime_mono`, `exitTime_tendsto_top`: exit times increase with `N` and tend to `⊤`.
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

/-- The capped exit time grows with the horizon and with the set. -/
theorem exitCap_mono {T' : ℝ≥0} (hT : T ≤ T') {V' : Set E} (hV : V ⊆ V') (X : ℝ≥0 → Ω → E) (ω : Ω) :
    exitCap T X V ω ≤ exitCap T' X V' ω := by
  rw [← WithTop.coe_le_coe, coe_exitCap, coe_exitCap]
  exact min_le_min (WithTop.coe_le_coe.2 hT)
    (hittingAfter_apply_anti X 0 ω (Set.compl_subset_compl.2 hV))

theorem mem_of_lt_exitCap {s : ℝ≥0} (hs : s < exitCap T X V ω) : X s ω ∈ V := by
  by_contra h
  have h1 := hittingAfter_le_of_mem (zero_le (a := s)) (show X s ω ∈ Vᶜ from h)
  have h2 := (coe_exitCap T X V ω).le.trans (min_le_right _ _)
  exact hs.not_ge (WithTop.coe_le_coe.1 (h2.trans h1))

variable [TopologicalSpace E]

/-- At a positive time that is at most its exit time from `V`, the process is in each closed set
that contains `V`. -/
theorem mem_of_pos_of_le_exitCap {K : Set E} (hc : Continuous fun t ↦ X t ω) (hK : IsClosed K)
    (hVK : V ⊆ K) {s : ℝ≥0} (h0 : 0 < s) (hs : s ≤ exitCap T X V ω) : X s ω ∈ K :=
  mem_of_le_hittingAfter hK (by rwa [compl_compl]) hc h0
    ((WithTop.coe_le_coe.2 hs).trans ((coe_exitCap T X V ω).le.trans (min_le_right _ _)))

/-- Up to and including its exit time from `V` the process is in each closed set that contains `V`
and the starting point. -/
theorem mem_of_le_exitCap {K : Set E} (hc : Continuous fun t ↦ X t ω) (hK : IsClosed K)
    (hVK : V ⊆ K) (h0 : X 0 ω ∈ K) {s : ℝ≥0} (hs : s ≤ exitCap T X V ω) : X s ω ∈ K := by
  rcases eq_or_ne s 0 with rfl | hs0
  · exact h0
  · exact mem_of_pos_of_le_exitCap hc hK hVK (pos_iff_ne_zero.2 hs0) hs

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

/-- A continuous path is in a large enough ball up to a given time `t`, so its exit time from the
ball is at least `t`. -/
theorem exists_forall_le_exitCap_ball {E : Type*} [SeminormedAddCommGroup E] {X : ℝ≥0 → Ω → E}
    (hc : Continuous fun t ↦ X t ω) (t : ℝ≥0) :
    ∃ C : ℝ, ∀ r > C, ∀ T ≥ t, t ≤ exitCap T X (Metric.ball 0 r) ω := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun r hr T hT ↦ le_exitCap Metric.isOpen_ball hc hT fun s hs ↦
    mem_ball_zero_iff.2 ((hC s ⟨zero_le, hs⟩).trans_lt hr)⟩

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

/-! ### The exit times from the intervals `(−N, N)` -/

/-- The first time `|B|` reaches `N`, `⊤` if it never does. -/
noncomputable def exitTime (B : ℝ≥0 → Ω → ℝ) (N : ℕ) : Ω → WithTop ℝ≥0 :=
  hittingAfter B {x : ℝ | (N : ℝ) ≤ |x|} 0

/-- A continuous path has left `(−N, N)` by time `i` exactly when `N ≤ |B_s|` for some
`s ∈ [0, i]`. -/
lemma exitTime_le_iff (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (N : ℕ) (i : ℝ≥0) (ω : Ω) :
    exitTime B N ω ≤ (i : WithTop ℝ≥0) ↔ ∃ s ∈ Set.Icc (0 : ℝ≥0) i, (N : ℝ) ≤ |B s ω| :=
  hittingAfter_le_iff_of_isClosed (isClosed_le continuous_const continuous_abs) (hBcont ω) 0 i

/-- **The exit time of a continuous adapted process is a stopping time**, for any filtration. -/
theorem isStoppingTime_exitTime_of_measurable {𝓕 : Filtration ℝ≥0 mΩ}
    (hBmeas : ∀ t, Measurable[𝓕 t] (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (N : ℕ) : IsStoppingTime 𝓕 (exitTime B N) :=
  isStoppingTime_hittingAfter_of_isClosed hBmeas hBcont
    (isClosed_le continuous_const continuous_abs)

/-- `N ↦ exitTime N ω` is monotone: the set `{x | N ≤ |x|}` shrinks as `N` grows. -/
lemma exitTime_mono (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone fun N : ℕ ↦ exitTime B N ω :=
  fun N M hNM ↦ hittingAfter_apply_anti B 0 ω
    fun x (hx : (M : ℝ) ≤ |x|) ↦ show (N : ℝ) ≤ |x| from (Nat.cast_le.2 hNM).trans hx

/-- **The exit times tend to infinity**: a continuous path is bounded on every compact `[0, c]`. -/
lemma exitTime_tendsto_top (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (ω : Ω) :
    Tendsto (fun N : ℕ ↦ exitTime B N ω) atTop (𝓝 ⊤) :=
  tendsto_hittingAfter_norm_atTop (hBcont ω) 0

/-- **The exit times of a continuous adapted process form a localizing sequence.** -/
theorem isLocalizingSequence_exitTime_of_measurable {𝓕 : Filtration ℝ≥0 mΩ}
    (hBmeas : ∀ t, Measurable[𝓕 t] (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) :
    IsLocalizingSequence 𝓕 (fun N ↦ exitTime B N) μ :=
  StronglyAdapted.isLocalizingSequence_hittingAfter_norm
    (fun t ↦ (hBmeas t).stronglyMeasurable) hBcont 0 μ

/-- **The path stays in `[−N, N]` up to the exit time**, at every positive time. -/
lemma abs_le_of_pos_of_le_exitTime (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    {N : ℕ} {s : ℝ≥0} {ω : Ω} (hs0 : 0 < s)
    (h : (s : WithTop ℝ≥0) ≤ exitTime B N ω) : |B s ω| ≤ (N : ℝ) := by
  have hK : {x : ℝ | (N : ℝ) ≤ |x|}ᶜ ⊆ {x | |x| ≤ (N : ℝ)} := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    exact hx.le
  exact mem_of_le_hittingAfter (isClosed_le continuous_abs continuous_const) hK (hBcont ω) hs0 h

/-- **Up to a positive exit time the path stays in `[−N, N]`**, the time `0` included: there the
exit has not yet happened. -/
lemma abs_le_of_le_exitTime (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    {N : ℕ} {s : ℝ≥0} {ω : Ω} (hpos : ⊥ < exitTime B N ω)
    (h : (s : WithTop ℝ≥0) ≤ exitTime B N ω) : |B s ω| ≤ (N : ℝ) := by
  rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs0
  · by_contra hN
    exact hpos.not_ge <| (exitTime_le_iff hBcont N 0 ω).mpr ⟨0, ⟨le_rfl, le_rfl⟩, (not_le.mp hN).le⟩
  · exact abs_le_of_pos_of_le_exitTime hBcont hs0 h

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
  mono := .of_forall fun ω _ _ h ↦ exitTime_mono B ω (Nat.add_le_add_right h 1)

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
