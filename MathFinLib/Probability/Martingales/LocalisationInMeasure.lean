/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.LocalProperty
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Localisation in the sample space

A statement about a process with continuous paths is often proved first on the event that the
path stays in `[−N, N]` up to `T`, where the process may be replaced by a bounded one, and then
on all of `Ω`. This file collects what that needs, almost all of it without stopping times.

* **Convergence in measure is local** (`tendstoInMeasure_of_ae_eqOn`, `tendstoInMeasure_of_eqOn`):
  if, on each of a sequence of events whose complements have measure tending to `0`, the sequence
  agrees with one converging in measure, and the limit agrees with the other limit, the sequence
  converges in measure. The events need not be measurable.
* **Limits in measure are local** (`ae_eq_of_tendstoInMeasure_of_eqOn`): two sequences converging
  in measure that agree on an event have limits that agree almost everywhere on it. This is
  Mathlib's `tendstoInMeasure_ae_unique` on an event.
* **Continuous paths stay bounded** (`tendsto_measure_compl_abs_le`): the events "the path stays
  in `[−N, N]` up to `T`" exhaust `Ω` in probability.
* **Continuous modifications are indistinguishable** (`ae_forall_eq_of_continuousOn`) on
  `[0, T]`: the analogue, for a closed interval, of Degenne's
  `indistinguishable_of_modification_on`, which is stated on an open set. On events that shrink
  with time the paths agree up to a random time (`ae_forall_eq_of_continuousOn_of_antitone`), and
  two processes with continuous paths that are, at each time, limits in measure of the same
  sequence are indistinguishable (`ae_forall_eq_of_tendstoInMeasure`).
* **Reading a process at a random level** (`measurableSet_forall_abs_le`,
  `measurable_apply_countable`): for continuous paths "bounded by `R` on `[0, T]`" is an event, and
  `ω ↦ f (n ω) ω` is measurable for a measurable `n` with countably many values.
* **Localising by stopping times** (`ProbabilityTheory.IsPreLocalizingSequence.tendsto_measure_le`):
  for a finite measure, stopping times that tend to infinity almost surely come before `T` with a
  probability that tends to `0`.

## Main results

* `tendstoInMeasure_of_ae_eqOn`, `tendstoInMeasure_of_eqOn`: convergence in measure is local, on a
  sequence of events whose complements have measure tending to `0`.
* `ae_eq_of_tendstoInMeasure_of_eqOn`: two sequences converging in measure that agree on an event
  have limits that agree almost everywhere on it.
* `ae_forall_eq_of_continuousOn`: two processes with a.e. continuous paths on `[0, T]` that agree
  a.e. at each time of `[0, T]` agree on all of `[0, T]` almost surely.
* `ae_forall_eq_of_continuousOn_of_antitone`: the same on a shrinking family of events, up to a
  random time.
* `ae_forall_eq_of_tendstoInMeasure`: two such processes that are, at each time, limits in measure
  of the same sequence are indistinguishable on `[0, T]`.
* `measurableSet_forall_abs_le`: for a process with continuous paths, "stays in `[−R, R]` on
  `[0, T]`" is an event.
* `tendsto_measure_compl_abs_le`, `tendsto_measure_compl_abs_le_of_stronglyAdapted`: the measure
  of the complement of `{∀ t ∈ [0, T], |X t| ≤ N}` tends to `0` as `N → ∞`.
* `exists_isPreLocalizingSequence_forall_le`: an adapted increasing process is locally bounded.
* `exists_nat_forall_measure_le`: a finite measurable function reaches a high level with small
  probability only.
* `ae_eventually_lt_two_inv_pow`: Borel–Cantelli for functions that exceed `2⁻ᵏ` with probability at
  most `2⁻ᵏ`.
* `exists_subseq_ae_tendsto_zero`, `exists_subseq_ae_tendsto`: countably many sequences which
  converge in measure converge almost everywhere along one common subsequence.

## Tags

convergence in measure, localisation, continuous paths, indistinguishable processes, modification,
sample space event, MSC 60G07, MSC 28A25
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

/-! ### Localising sequences, and Borel–Cantelli along powers of `1/2` -/

/-- Let stopping times tend to infinity almost surely, for a finite measure. The probability that
the `n`-th of them comes no later than `T` tends to `0`. -/
theorem _root_.ProbabilityTheory.IsPreLocalizingSequence.tendsto_measure_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsPreLocalizingSequence 𝓕 σ P) (T : ℝ≥0) :
    Tendsto (fun n ↦ P {ω | σ n ω ≤ T}) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := ∅) (As := fun n ↦ {ω | σ n ω ≤ T}) MeasurableSet.empty
    (fun n ↦ (𝓕.le T) _ (hσ.isStoppingTime n T))
    (hσ.tendsto_top.mono fun ω hω ↦ by
      filter_upwards [hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))] with n hn
      exact iff_of_false hn.not_ge (Set.notMem_empty ω))
  simpa using h

/-- For a finite measure a finite measurable function reaches a high level with small probability
only. -/
theorem exists_nat_forall_measure_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ ω, f ω ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ n : ℕ, ∀ a : ℝ≥0∞, n ≤ a → P {ω | a ≤ f ω} ≤ ε := by
  have hlim : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ≥0∞) ≤ f ω}) atTop
      (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) ≤ f ω}))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hf measurableSet_Ici).nullMeasurableSet)
      (fun m n h ω (hω : (n : ℝ≥0∞) ≤ f ω) ↦ (Nat.cast_le.2 h : (m : ℝ≥0∞) ≤ n).trans hω)
      ⟨0, measure_ne_top _ _⟩
  have h0 : ⋂ n : ℕ, {ω | (n : ℝ≥0∞) ≤ f ω} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hfin ω)
    exact (mem_iInter.1 hω n).not_gt hn
  rw [h0, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, fun a ha ↦ (measure_mono fun ω h ↦ ha.trans h).trans hn⟩

/-- **An adapted increasing process is locally bounded**: there are stopping times `ρ n` of `𝓕₊`
which tend to infinity such that `K ≤ n` strictly before `ρ n`. The paths of `K` need not be
right-continuous. -/
theorem exists_isPreLocalizingSequence_forall_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {𝓕 : Filtration ℝ≥0 mΩ} {K : ℝ≥0 → Ω → ℝ≥0}
    (hK : ∀ t, Measurable[𝓕 t] (K t)) (hKm : ∀ ω, Monotone (K · ω)) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsPreLocalizingSequence 𝓕₊ ρ P ∧
      ∀ n ω (s : ℝ≥0), (s : WithTop ℝ≥0) < ρ n ω → K s ω ≤ n := by
  classical
  let d := TopologicalSpace.denseSeq ℝ≥0
  let τ (n m : ℕ) (ω : Ω) : WithTop ℝ≥0 := if (n : ℝ≥0) < K (d m) ω then (d m : WithTop ℝ≥0) else ⊤
  have hiff (n m : ℕ) (ω : Ω) (t : ℝ≥0) : τ n m ω ≤ t ↔ (n : ℝ≥0) < K (d m) ω ∧ d m ≤ t := by
    by_cases hω : (n : ℝ≥0) < K (d m) ω
    · simp only [τ, ite_eq_left hω, hω, true_and]
      exact WithTop.coe_le_coe
    · simp only [τ, ite_eq_right hω, hω, false_and, iff_false]
      exact not_le.2 (WithTop.coe_lt_top t)
  have hτ (n m : ℕ) : IsStoppingTime 𝓕₊ (τ n m) := fun t ↦ by
    simp only [hiff]
    by_cases h : d m ≤ t
    · simp only [h, and_true]
      refine 𝓕.le_rightCont t _ (𝓕.mono h _ ?_)
      exact (hK (d m)) measurableSet_Ioi
    · simp only [h, and_false]
      exact @MeasurableSet.empty _ (𝓕₊ t)
  refine ⟨fun n ω ↦ ⨅ m, τ n m ω, ⟨fun n ↦ .iInf (hτ n), .of_forall fun ω ↦ ?_⟩, fun n ω s hs ↦ ?_⟩
  · refine (WithTop.tendsto_nhds_top_iff _).2 fun T ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (K (T + 1) ω)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (WithTop.coe_lt_coe.2 (lt_add_one T)).trans_le (le_iInf fun m ↦ ?_)
    by_cases hω : (n : ℝ≥0) < K (d m) ω
    · simp only [τ, hω, ite_true]
      refine WithTop.coe_le_coe.2 (le_of_not_gt fun h ↦ hω.not_ge ?_)
      exact (hKm ω h.le).trans (hN.trans (Nat.cast_le.2 hn))
    · simp only [τ, hω, ite_false, le_top]
  · by_contra! h
    obtain ⟨u, hu, hu'⟩ := WithTop.lt_iff_exists_coe_btwn.1 hs
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (WithTop.coe_lt_coe.1 hu))
    have h1 : τ n m ω = (d m : WithTop ℝ≥0) := ite_eq_left (h.trans_le (hKm ω hm.1.le))
    exact absurd ((iInf_le (fun m ↦ τ n m ω) m).trans_eq h1)
      (not_le.2 ((WithTop.coe_lt_coe.2 hm.2).trans hu'))

/-- Borel–Cantelli along the powers of `1/2`: if `fₖ` exceeds `2⁻ᵏ` with probability at most `2⁻ᵏ`,
then almost surely `fₖ < 2⁻ᵏ` for all large `k`. -/
theorem ae_eventually_lt_two_inv_pow {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞}
    (h : ∀ k, P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ f k ω} ≤ 2⁻¹ ^ k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, f k ω < 2⁻¹ ^ k := by
  have hs : ∑' k, P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ f k ω} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  exact (ae_eventually_notMem hs).mono fun ω hω ↦ hω.mono fun k hk ↦ not_le.1 hk

/-- **One subsequence for countably many sequences.** If each of countably many sequences of
functions converges to `0` in measure, then all of them converge to `0` almost everywhere along one
common subsequence. The functions need not be measurable. -/
theorem exists_subseq_ae_tendsto_zero {Ω κ : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [Countable κ] {f : κ → ℕ → Ω → ℝ≥0∞}
    (h : ∀ k, ∀ ε, 0 < ε → Tendsto (fun n ↦ P {ω | ε ≤ f k n ω}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ k, Tendsto (fun m ↦ f k (φ m) ω) atTop (𝓝 0) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat κ
  have h2 (m : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ m := ENNReal.pow_pos (by simp) m
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_eventually fun m : ℕ ↦
    ((finite_Iic m).preimage he.injOn).eventually_all.2 fun k _ ↦
      ENNReal.tendsto_nhds_zero.1 (h k _ (h2 m)) _ (h2 m)
  refine ⟨φ, hφ, ae_all_iff.2 fun k ↦ ?_⟩
  have h3 := ae_eventually_lt_two_inv_pow (P := P)
    (f := fun m ω ↦ if e k ≤ m then f k (φ m) ω else 0) fun m ↦ by
      by_cases hk : e k ≤ m
      · simpa [hk] using hP m k hk
      · simp [hk]
  filter_upwards [h3] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hω, eventually_ge_atTop (e k)] with m h1 h3
  simpa [h3] using h1.le

/-- Countably many sequences which converge in measure converge almost everywhere along one common
subsequence. -/
theorem exists_subseq_ae_tendsto {Ω κ E : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [PseudoEMetricSpace E] [Countable κ] {f : κ → ℕ → Ω → E} {g : κ → Ω → E}
    (h : ∀ k, TendstoInMeasure P (f k) atTop (g k)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ k, Tendsto (fun m ↦ f k (φ m) ω) atTop (𝓝 (g k ω)) :=
  have ⟨φ, hφ, h1⟩ := exists_subseq_ae_tendsto_zero h
  ⟨φ, hφ, h1.mono fun _ h2 k ↦ tendsto_iff_edist_tendsto_0.2 (h2 k)⟩

namespace LocalisationInMeasure

/-! ### Limits in measure are local -/

/-- **Convergence in measure is local.** If on each of a sequence of events `A N`, whose
complements have measure tending to `0`, the sequence `g` agrees almost everywhere with a
sequence `G N` that converges in measure to `H N`, and `h` agrees with `H N` almost everywhere on
`A N`, then `g` converges in measure to `h`. The events need not be measurable. -/
theorem tendstoInMeasure_of_ae_eqOn {Ω E : Type*} [MeasurableSpace Ω] [EDist E] {μ : Measure Ω}
    {g : ℕ → Ω → E} {h : Ω → E} {A : ℕ → Set Ω} (hA : Tendsto (fun N ↦ μ (A N)ᶜ) atTop (𝓝 0))
    {G : ℕ → ℕ → Ω → E} {H : ℕ → Ω → E} (hGH : ∀ N, TendstoInMeasure μ (G N) atTop (H N))
    (hg : ∀ N n, ∀ᵐ ω ∂μ, ω ∈ A N → g n ω = G N n ω)
    (hh : ∀ N, ∀ᵐ ω ∂μ, ω ∈ A N → h ω = H N ω) :
    TendstoInMeasure μ g atTop h := by
  intro ε hε
  refine ENNReal.tendsto_atTop_zero.2 fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hA (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨n₀, hn₀⟩ := ENNReal.tendsto_atTop_zero.1 (hGH N ε hε) (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hgh : ∀ᵐ ω ∂μ, ω ∈ A N → g n ω = G N n ω ∧ h ω = H N ω :=
    ((hg N n).and (hh N)).mono fun ω hp hω ↦ ⟨hp.1 hω, hp.2 hω⟩
  calc μ {ω | ε ≤ edist (g n ω) (h ω)}
      ≤ μ ((A N)ᶜ ∪ {ω | ε ≤ edist (G N n ω) (H N ω)}
          ∪ {ω | ¬(ω ∈ A N → g n ω = G N n ω ∧ h ω = H N ω)}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_cases hωA : ω ∈ A N
        · by_cases hωe : g n ω = G N n ω ∧ h ω = H N ω
          · exact Or.inl (Or.inr (by simpa only [mem_ofPred_eq, hωe.1, hωe.2] using hω))
          · exact Or.inr fun h' ↦ hωe (h' hωA)
        · exact Or.inl (Or.inl hωA)
    _ ≤ μ (A N)ᶜ + μ {ω | ε ≤ edist (G N n ω) (H N ω)} + 0 := by
        rw [← ae_iff.1 hgh]
        exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ δ / 2 + δ / 2 + 0 := by gcongr; exacts [hN N le_rfl, hn₀ n hn]
    _ = δ := by rw [add_zero, ENNReal.add_halves]

/-- **Convergence in measure is local**, for sequences that agree everywhere on the events:
`tendstoInMeasure_of_ae_eqOn`. -/
theorem tendstoInMeasure_of_eqOn {Ω E : Type*} [MeasurableSpace Ω] [EDist E] {μ : Measure Ω}
    {g : ℕ → Ω → E} {h : Ω → E} {A : ℕ → Set Ω} (hA : Tendsto (fun N ↦ μ (A N)ᶜ) atTop (𝓝 0))
    {G : ℕ → ℕ → Ω → E} {H : ℕ → Ω → E} (hGH : ∀ N, TendstoInMeasure μ (G N) atTop (H N))
    (hg : ∀ N n, EqOn (g n) (G N n) (A N)) (hh : ∀ N, ∀ᵐ ω ∂μ, ω ∈ A N → h ω = H N ω) :
    TendstoInMeasure μ g atTop h :=
  tendstoInMeasure_of_ae_eqOn hA hGH (fun N n ↦ Eventually.of_forall (hg N n)) hh

/-- **Limits in measure are local.** Two sequences that agree on an event and converge in measure
have limits that agree almost everywhere on the event: along a common subsequence both converge
almost surely. On `A = univ` this is `tendstoInMeasure_ae_unique`. -/
theorem ae_eq_of_tendstoInMeasure_of_eqOn {Ω E : Type*} [MeasurableSpace Ω] [EMetricSpace E]
    {μ : Measure Ω} {g g' : ℕ → Ω → E} {h h' : Ω → E} {A : Set Ω}
    (hg : TendstoInMeasure μ g atTop h) (hg' : TendstoInMeasure μ g' atTop h')
    (heq : ∀ n, EqOn (g n) (g' n) A) :
    ∀ᵐ ω ∂μ, ω ∈ A → h ω = h' ω := by
  obtain ⟨n₁, hn₁, h1⟩ := hg.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, h2⟩ := (hg'.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h1, h2] with ω h1 h2 hω
  exact tendsto_nhds_unique (h1.comp hn₂.tendsto_atTop)
    (h2.congr fun i ↦ (heq _ hω).symm)

/-! ### Bounded paths -/

/-- `[0, T]` has a countable dense subset. -/
theorem exists_countable_dense_Icc (T : ℝ≥0) :
    ∃ D ⊆ Icc (0 : ℝ≥0) T, D.Countable ∧ Icc 0 T ⊆ closure D :=
  (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset

/-- A path continuous on `[0, T]` and bounded by `R` on a dense subset is bounded by `R` on
`[0, T]`. -/
theorem abs_le_of_dense {T : ℝ≥0} {D : Set ℝ≥0} (hDI : D ⊆ Icc 0 T) (hDd : Icc 0 T ⊆ closure D)
    {x : ℝ≥0 → ℝ} (hx : ContinuousOn x (Icc 0 T)) {R : ℝ} (h : ∀ t ∈ D, |x t| ≤ R) {t : ℝ≥0}
    (ht : t ∈ Icc 0 T) : |x t| ≤ R :=
  abs_le.2 ((hx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc).closure_subset_iff.2
    (fun s hs ↦ ⟨hDI hs, abs_le.1 (h s hs)⟩) (hDd ht)).2

/-- A path continuous on `[0, T]` is bounded there by an integer. -/
theorem exists_nat_abs_le_Icc {T : ℝ≥0} {x : ℝ≥0 → ℝ} (hx : ContinuousOn x (Icc 0 T)) :
    ∃ N : ℕ, ∀ t ∈ Icc 0 T, |x t| ≤ N := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  obtain ⟨N, hN⟩ := exists_nat_ge R
  exact ⟨N, fun t ht ↦ (hR t ht).trans hN⟩

/-- **Two processes with continuous paths that agree at each time agree as paths, up to a random
time.** If almost every path of `Y` and of `Y'` is continuous on `[0, T]`, the event `A t` shrinks
as `t` grows, and at each `t ∈ [0, T]` the processes agree almost everywhere on `A t`, then almost
everywhere they agree at every `t ∈ [0, T]` with `ω ∈ A t`: at `0` and on a countable dense set of
times, and so at `t`, approached from the left, by continuity. The events need not be
measurable. -/
theorem ae_forall_eq_of_continuousOn_of_antitone {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [T2Space E] {μ : Measure Ω} {T : ℝ≥0} {Y Y' : ℝ≥0 → Ω → E}
    (hY : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T))
    (hY' : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y' t ω) (Icc 0 T)) {A : ℝ≥0 → Set Ω} (hA : Antitone A)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂μ, ω ∈ A t → Y t ω = Y' t ω) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, ω ∈ A t → Y t ω = Y' t ω := by
  obtain ⟨D, hDI, hDc, hDd⟩ := exists_countable_dense_Icc T
  filter_upwards [hY, hY', (ae_ball_iff hDc).2 fun t ht ↦ h t (hDI ht),
    h 0 (left_mem_Icc.2 zero_le)] with ω h1 h2 hD h0 t ht hAt
  rcases eq_zero_or_pos t with rfl | htpos
  · exact h0 hAt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact EqOn.of_subset_closure (s := Ioo 0 t ∩ D) (fun s hs ↦ hD s hs.2 (hA hs.1.2.le hAt))
    (h1.mono hsub) (h2.mono hsub) (fun s hs ↦ Ioo_subset_Icc_self hs.1)
    ((closure_Ioo htpos.ne).symm.subset.trans (closure_minimal (fun s hs ↦
      isOpen_Ioo.inter_closure ⟨hs, hDd ⟨zero_le, hs.2.le.trans ht.2⟩⟩) isClosed_closure))
    (right_mem_Icc.2 zero_le)

/-- **Two modifications with continuous paths are indistinguishable on `[0, T]`.** If almost every
path of `Y` and of `Y'` is continuous on `[0, T]` and `Y t = Y' t` almost everywhere at each
`t ∈ [0, T]`, then almost everywhere `Y t = Y' t` at every `t ∈ [0, T]`. -/
theorem ae_forall_eq_of_continuousOn {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [T2Space E] {μ : Measure Ω} {T : ℝ≥0} {Y Y' : ℝ≥0 → Ω → E}
    (hY : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T))
    (hY' : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y' t ω) (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, Y t =ᵐ[μ] Y' t) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, Y t ω = Y' t ω :=
  (ae_forall_eq_of_continuousOn_of_antitone (A := fun _ ↦ univ) hY hY' antitone_const
    fun t ht ↦ (h t ht).mono fun _ h _ ↦ h).mono fun ω h t ht ↦ h t ht (mem_univ ω)

/-- **Two processes with continuous paths that are, at each time, limits in measure of the same
sequence are indistinguishable** on `[0, T]`. -/
theorem ae_forall_eq_of_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω] [EMetricSpace E]
    {μ : Measure Ω} {T : ℝ≥0} {Y Y' : ℝ≥0 → Ω → E}
    (hY : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T))
    (hY' : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y' t ω) (Icc 0 T)) {g : ℝ≥0 → ℕ → Ω → E}
    (hg : ∀ t ∈ Icc 0 T, TendstoInMeasure μ (g t) atTop (Y t))
    (hg' : ∀ t ∈ Icc 0 T, TendstoInMeasure μ (g t) atTop (Y' t)) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, Y t ω = Y' t ω :=
  ae_forall_eq_of_continuousOn hY hY' fun t ht ↦ tendstoInMeasure_ae_unique (hg t ht) (hg' t ht)

/-- "The path stays in `[−R, R]` on a countable set of times" is an event. -/
theorem measurableSet_forall_abs_le_of_countable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {D : Set ℝ≥0} (hD : D.Countable) {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t ∈ D, Measurable (X t))
    (R : ℝ) : MeasurableSet {ω | ∀ t ∈ D, |X t ω| ≤ R} := by
  simp only [ofPred_forall]
  exact .biInter hD fun t ht ↦
    measurableSet_le (continuous_abs.measurable.comp (hXm t ht)) measurable_const

/-- For a process with continuous paths, "the path stays in `[−R, R]` on `[0, T]`" is an event:
it is the event "bounded by `R` on a countable dense set of times" (`abs_le_of_dense`). -/
theorem measurableSet_forall_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t ∈ Icc 0 T, Measurable (X t))
    (hXc : ∀ ω, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) (R : ℝ) :
    MeasurableSet {ω | ∀ t ∈ Icc 0 T, |X t ω| ≤ R} := by
  obtain ⟨D, hDI, hDc, hDd⟩ := exists_countable_dense_Icc T
  refine (measurableSet_forall_abs_le_of_countable hDc (fun t ht ↦ hXm t (hDI ht)) R).congr ?_
  ext ω
  simp only [mem_ofPred_eq]
  exact ⟨fun h t ht ↦ abs_le_of_dense hDI hDd (hXc ω) h ht, fun h t ht ↦ h t (hDI ht)⟩

/-- **A family read at a random index is measurable**: for a countable index, `ω ↦ f (n ω) ω` is
measurable when `n` and each `f i` are. It is the first step of Mathlib's `Measurable.find`. -/
theorem measurable_apply_countable {Ω ι β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] [MeasurableSpace β] {f : ι → Ω → β}
    (hf : ∀ i, Measurable (f i)) {n : Ω → ι} (hn : Measurable n) :
    Measurable fun ω ↦ f (n ω) ω :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ι ↦ f p.2 p.1) hf).comp
    (measurable_id.prodMk hn)

/-- **A process with continuous paths stays in `[−N, N]` up to `T` with probability tending to
`1`.** The events are not assumed measurable. Their complements are covered by the
non-continuity null set and the complements of the measurable events "bounded by `N` on a
countable dense set", which decrease to a null set. -/
theorem tendsto_measure_compl_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) :
    Tendsto (fun N : ℕ ↦ μ {ω | ∀ t ∈ Icc 0 T, |X t ω| ≤ N}ᶜ) atTop (𝓝 0) := by
  obtain ⟨D, hDI, hDc, hDd⟩ := exists_countable_dense_Icc T
  set G : ℕ → Set Ω := fun N ↦ {ω | ∀ t ∈ D, |X t ω| ≤ N}
  have hGm (N : ℕ) : MeasurableSet (G N) :=
    measurableSet_forall_abs_le_of_countable hDc (fun t _ ↦ hXm t) N
  have hGlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun N ↦ (G N)ᶜ)
    (fun N ↦ (hGm N).compl.nullMeasurableSet)
    (fun N M hNM ↦ compl_subset_compl.2 fun ω hω t ht ↦ (hω t ht).trans (Nat.cast_le.2 hNM))
    ⟨0, measure_ne_top _ _⟩
  have hnull : μ {ω | ¬ContinuousOn (fun t ↦ X t ω) (Icc 0 T)} = 0 := ae_iff.1 hXc
  have hinter : μ (⋂ N, (G N)ᶜ) = 0 := by
    refine measure_mono_null ?_ hnull
    intro ω hω hc
    obtain ⟨N, hN⟩ := exists_nat_abs_le_Icc hc
    exact mem_iInter.1 hω N fun t ht ↦ hN t (hDI ht)
  rw [hinter] at hGlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim (fun _ ↦ bot_le)
    fun N ↦ ?_
  calc μ {ω | ∀ t ∈ Icc 0 T, |X t ω| ≤ N}ᶜ
      ≤ μ ({ω | ¬ContinuousOn (fun t ↦ X t ω) (Icc 0 T)} ∪ (G N)ᶜ) := by
        refine measure_mono fun ω hω ↦ ?_
        by_cases hc : ContinuousOn (fun t ↦ X t ω) (Icc 0 T)
        · exact Or.inr fun hG ↦ hω fun t ht ↦ abs_le_of_dense hDI hDd hc hG ht
        · exact Or.inl hc
    _ ≤ μ {ω | ¬ContinuousOn (fun t ↦ X t ω) (Icc 0 T)} + μ (G N)ᶜ := measure_union_le _ _
    _ = μ (G N)ᶜ := by rw [hnull, zero_add]

/-- **An adapted process with continuous paths stays in `[−N, N]` up to `T` with probability
tending to `1`** (`tendsto_measure_compl_abs_le`). -/
theorem tendsto_measure_compl_abs_le_of_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    Tendsto (fun N : ℕ ↦ μ {ω | ∀ t ∈ Icc 0 T, |X t ω| ≤ N}ᶜ) atTop (𝓝 0) :=
  tendsto_measure_compl_abs_le (fun t ↦ ((hX t).mono (𝓕.le t)).measurable)
    (.of_forall fun ω ↦ (hXc ω).continuousOn)

section InMeasure

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A sequence converging in measure has, inside any subsequence, a further subsequence
converging almost everywhere. -/
theorem exists_seq_tendsto_ae_comp [PseudoEMetricSpace E] {g : ℕ → Ω → E} {g' : Ω → E}
    (h : TendstoInMeasure μ g atTop g') {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i ↦ g (ns (ms i)) ω) atTop (𝓝 (g' ω)) :=
  (h.comp hns).exists_seq_tendsto_ae

/-- Convergence in `L¹`, stated on integrals of norms of differences, gives convergence in
measure. -/
theorem tendstoInMeasure_of_tendsto_integral_norm [NormedAddCommGroup E] {g : ℕ → Ω → E}
    {g' : Ω → E} (hint : ∀ n, Integrable (fun ω ↦ g n ω - g' ω) μ)
    (h : Tendsto (fun n ↦ ∫ ω, ‖g n ω - g' ω‖ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ g atTop g' := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  refine h'.congr fun n ↦ ?_
  exact (ofReal_integral_norm_eq_lintegral_eNorm (hint n)).trans
    (eLpNorm_one_eq_lintegral_eNorm (hint n).aestronglyMeasurable).symm

end InMeasure

end LocalisationInMeasure
end MathFinLib
