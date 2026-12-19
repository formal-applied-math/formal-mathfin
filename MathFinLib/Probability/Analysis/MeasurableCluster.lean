/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Compact

/-!
# Measurable cluster points and measurable minimisers

Two selection lemmas for functions that are measurable for an arbitrary sigma-algebra `m` on the
sample space (a sub-sigma-algebra of some ambient one, as in conditional expectations and
M-estimation), with values in a finite-dimensional real normed space `E`.

A pointwise bounded sequence of `m`-measurable maps has an `m`-measurable cluster point
(`exists_measurable_mapClusterPt`): the point is built as the limit of the centres of a nested
sequence of balls of radius `2⁻ʲ`, each centre the first point of a fixed dense sequence whose
ball the sequence visits infinitely often. "Infinitely often in a Borel set" is an `m`-measurable
event (a limsup of measurable sets), and the first admissible index of a countable family of
measurable events is a measurable choice, so no completeness of the sigma-algebra is used.

A family of continuous coercive functions that is `m`-measurable in the parameter has an
`m`-measurable minimiser (`exists_measurable_isMinOn`): near-minimisers chosen over the dense
sequence are measurable and stay in a compact sublevel set, and a cluster point of them is a
minimiser by continuity.

## Main results

* `IsCompact.exists_frequently_mem_inter_closedBall`: a sequence frequently in a compact set is
  frequently in its intersection with a ball of any radius around a point of a dense sequence.
* `measurableSet_frequently_mem`: "the sequence is infinitely often in `S`" is a measurable event.
* `exists_measurable_nat_find`: the first index of a countable family of measurable events that
  holds is a measurable function.
* `exists_measurable_mapClusterPt`: a measurable cluster point of a pointwise bounded sequence of
  measurable maps into a finite-dimensional real normed space.
* `exists_measurable_isMinOn`: a measurable minimiser of a family of continuous coercive
  functions, measurable in the parameter.

## Tags

measurable selection, cluster point, Bolzano-Weierstrass, measurable minimiser, argmin,
M-estimator, coercive function, MSC 28B20
-/

@[expose] public section

open Filter Metric Topology

/-- A sequence that is frequently in a compact set `K` is frequently in `K` intersected with a
closed ball of radius `r` around one of the points of a dense sequence `d`: finitely many such
open balls cover `K`. -/
theorem IsCompact.exists_frequently_mem_inter_closedBall {X ι : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {l : Filter ι} {x : ι → X} (hx : ∃ᶠ i in l, x i ∈ K)
    {d : ℕ → X} (hd : DenseRange d) {r : ℝ} (hr : 0 < r) :
    ∃ n, ∃ᶠ i in l, x i ∈ closedBall (d n) r ∩ K := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun n ↦ ball (d n) r) (fun _ ↦ isOpen_ball)
    fun y _ ↦ by
      obtain ⟨n, hn⟩ := hd.exists_dist_lt y hr
      exact Set.mem_iUnion.2 ⟨n, mem_ball.2 hn⟩
  by_contra hcon
  simp only [not_exists, Filter.not_frequently] at hcon
  have hall : ∀ᶠ i in l, ∀ n ∈ t, x i ∉ closedBall (d n) r ∩ K :=
    (Filter.eventually_all_finset t).2 fun n _ ↦ hcon n
  obtain ⟨i, hiK, hi⟩ := (hx.and_eventually hall).exists
  obtain ⟨n, hn, hin⟩ := Set.mem_iUnion₂.1 (ht hiK)
  exact hi n hn ⟨mem_closedBall.2 (mem_ball.1 hin).le, hiK⟩

section Selection

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- "The sequence `f k ω` is infinitely often in the Borel set `S`" is a measurable event: it is
`⋂ N, ⋃ k ≥ N, f k ⁻¹' S`. -/
theorem measurableSet_frequently_mem {β : Type*} [MeasurableSpace β] {f : ℕ → Ω → β}
    (hf : ∀ k, Measurable (f k)) {S : Set β} (hS : MeasurableSet S) :
    MeasurableSet {ω | ∃ᶠ k in atTop, f k ω ∈ S} := by
  have : {ω | ∃ᶠ k in atTop, f k ω ∈ S} = ⋂ N, ⋃ k ≥ N, f k ⁻¹' S := by
    ext ω; simp [Filter.frequently_atTop]
  rw [this]
  exact .iInter fun N ↦ .iUnion fun k ↦ .iUnion fun _ ↦ hf k hS

/-- The first index at which a countable family of measurable events holds is a measurable
function of the point, where it holds at some index. -/
theorem exists_measurable_nat_find (P : Ω → ℕ → Prop) (hP : ∀ i, MeasurableSet {ω | P ω i}) :
    ∃ f : Ω → ℕ, Measurable f ∧ ∀ ω, (∃ i, P ω i) → P ω (f ω) := by
  classical
  have hex ω : ∃ i, P ω i ∨ ¬∃ j, P ω j := by
    by_cases h : ∃ j, P ω j
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, .inl hj⟩
    · exact ⟨0, .inr h⟩
  refine ⟨fun ω ↦ Nat.find (hex ω), measurable_find hex fun i ↦ ?_, fun ω h ↦ ?_⟩
  · have : {ω | P ω i ∨ ¬∃ j, P ω j} = {ω | P ω i} ∪ (⋃ j, {ω | P ω j})ᶜ := by
      ext ω; simp
    rw [this]
    exact (hP i).union (.compl (.iUnion hP))
  · exact (Nat.find_spec (hex ω)).resolve_right (not_not.2 h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A pointwise bounded sequence of `m`-measurable maps into a finite-dimensional real normed
space has an `m`-measurable cluster point: a map `v` with `v ω` a cluster point of
`k ↦ u k ω` for every `ω`. The bound on the sequence may depend on `ω`, and no sigma-algebra
other than `m` is involved. -/
theorem exists_measurable_mapClusterPt (u : ℕ → Ω → E) (hu : ∀ k, Measurable (u k))
    (hb : ∀ ω, Bornology.IsBounded (Set.range fun k ↦ u k ω)) :
    ∃ v : Ω → E, Measurable v ∧ ∀ ω, MapClusterPt (v ω) atTop (fun k ↦ u k ω) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  -- the first dense point whose ball of radius `1` the sequence visits infinitely often
  obtain ⟨T₀, hT₀m, hT₀s⟩ := exists_measurable_nat_find
    (fun ω n ↦ ∃ᶠ k in atTop, u k ω ∈ closedBall (d n) ((1 / 2 : ℝ) ^ 0))
    fun n ↦ measurableSet_frequently_mem hu measurableSet_closedBall
  -- from the centre `d a` of level `j`, the first dense point of level `j + 1`
  choose T hTm hTs using fun (j a : ℕ) ↦ exists_measurable_nat_find
    (fun ω n ↦ ∃ᶠ k in atTop,
      u k ω ∈ closedBall (d n) ((1 / 2 : ℝ) ^ (j + 1)) ∩ closedBall (d a) ((1 / 2 : ℝ) ^ j))
    fun n ↦ measurableSet_frequently_mem hu
      (measurableSet_closedBall.inter measurableSet_closedBall)
  obtain ⟨idx, hidx0, hidxS⟩ : ∃ idx : ℕ → Ω → ℕ,
      idx 0 = T₀ ∧ ∀ j, idx (j + 1) = fun ω ↦ T j (idx j ω) ω :=
    ⟨fun j ↦ Nat.rec (motive := fun _ ↦ Ω → ℕ) T₀ (fun j f ω ↦ T j (f ω) ω) j, rfl,
      fun _ ↦ rfl⟩
  have hidxm (j : ℕ) : Measurable (idx j) := by
    induction j with
    | zero => rw [hidx0]; exact hT₀m
    | succ j ih =>
      rw [hidxS j]
      refine measurable_to_countable' fun n ↦ ?_
      have : (fun ω ↦ T j (idx j ω) ω) ⁻¹' {n} = ⋃ a, idx j ⁻¹' {a} ∩ T j a ⁻¹' {n} := by
        ext ω; simp
      rw [this]
      exact .iUnion fun a ↦
        (ih (measurableSet_singleton a)).inter (hTm j a (measurableSet_singleton n))
  -- the chosen balls are visited infinitely often, and consecutive ones meet
  have hlink (j : ℕ) (ω : Ω)
      (h : ∃ᶠ k in atTop, u k ω ∈ closedBall (d (idx j ω)) ((1 / 2 : ℝ) ^ j)) :
      ∃ᶠ k in atTop, u k ω ∈ closedBall (d (idx (j + 1) ω)) ((1 / 2 : ℝ) ^ (j + 1)) ∩
        closedBall (d (idx j ω)) ((1 / 2 : ℝ) ^ j) := by
    rw [hidxS j]
    obtain ⟨n, hn⟩ := (isCompact_closedBall (d (idx j ω))
      ((1 / 2 : ℝ) ^ j)).exists_frequently_mem_inter_closedBall h hd
      (r := (1 / 2 : ℝ) ^ (j + 1)) (by positivity)
    exact hTs j (idx j ω) ω ⟨n, hn⟩
  have hB (j : ℕ) (ω : Ω) :
      ∃ᶠ k in atTop, u k ω ∈ closedBall (d (idx j ω)) ((1 / 2 : ℝ) ^ j) := by
    induction j with
    | zero =>
      rw [hidx0]
      have hK := (hb ω).isCompact_closure
      obtain ⟨n, hn⟩ := hK.exists_frequently_mem_inter_closedBall
        (Eventually.frequently (Eventually.of_forall fun k ↦ subset_closure ⟨k, rfl⟩ :
          ∀ᶠ k in atTop, u k ω ∈ closure (Set.range fun k ↦ u k ω))) hd
        (show (0 : ℝ) < (1 / 2) ^ 0 by positivity)
      exact hT₀s ω ⟨n, hn.mono fun k hk ↦ hk.1⟩
    | succ j ih => exact (hlink j ω ih).mono fun k hk ↦ hk.1
  have hdist (ω : Ω) (j : ℕ) :
      dist (d (idx j ω)) (d (idx (j + 1) ω)) ≤ 2 * (1 / 2 : ℝ) ^ j := by
    obtain ⟨k, h1, h2⟩ := (hlink j ω (hB j ω)).exists
    have h3 := mem_closedBall.1 h1
    have h4 := mem_closedBall'.1 h2
    have hp : (0 : ℝ) < (1 / 2) ^ j := by positivity
    rw [pow_succ] at h3
    linarith [dist_triangle (d (idx j ω)) (u k ω) (d (idx (j + 1) ω))]
  -- the centres converge, and the limit is a cluster point
  choose v hv using fun ω ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) (hdist ω))
  refine ⟨v, measurable_of_tendsto_metrizable (f := fun j ω ↦ d (idx j ω))
    (fun j ↦ measurable_from_nat.comp (hidxm j)) (tendsto_pi_nhds.2 hv),
    fun ω ↦ mapClusterPt_iff_frequently.2 fun s hs ↦ ?_⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 5 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hd1 := dist_le_of_le_geometric_of_tendsto (1 / 2) 2 (by norm_num) (hdist ω) (hv ω) j
  refine (hB j ω).mono fun k hk ↦ hεs (mem_ball.2 ?_)
  have h2 := mem_closedBall.1 hk
  have h4 : 2 * (1 / 2 : ℝ) ^ j / (1 - 1 / 2) = 4 * (1 / 2) ^ j := by ring
  linarith [dist_triangle (u k ω) (d (idx j ω)) (v ω)]

/-- A family of continuous coercive functions `f ω : E → ℝ`, `m`-measurable in the parameter,
has an `m`-measurable minimiser: a map `θ` with `θ ω` a global minimiser of `f ω` for every `ω`.
Coercive means `f ω` tends to `+∞` along the cocompact filter. -/
theorem exists_measurable_isMinOn {f : Ω → E → ℝ} (hf : ∀ θ, Measurable fun ω ↦ f ω θ)
    (hc : ∀ ω, Continuous (f ω)) (hcoer : ∀ ω, Tendsto (f ω) (cocompact E) atTop) :
    ∃ θ : Ω → E, Measurable θ ∧ ∀ ω, IsMinOn (f ω) Set.univ (θ ω) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  -- the dense sequence has points within `ε` of the infimum
  have hex (ω : Ω) (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ k, f ω (d n) ≤ f ω (d k) + ε := by
    obtain ⟨y, hy⟩ := (hc ω).exists_forall_le (hcoer ω)
    have ho : IsOpen {θ | f ω θ < f ω y + ε} := isOpen_lt (hc ω) continuous_const
    obtain ⟨n, hn⟩ := hd.exists_mem_open ho ⟨y, lt_add_of_pos_right _ hε⟩
    refine ⟨n, fun k ↦ ?_⟩
    have h1 := hy (d k)
    have h2 : f ω (d n) < f ω y + ε := hn
    linarith
  -- the first such point, for `ε = 1 / (k + 1)`, is a measurable choice
  choose q hqm hqs using fun k : ℕ ↦ exists_measurable_nat_find
    (fun ω n ↦ ∀ j, f ω (d n) ≤ f ω (d j) + 1 / ((k : ℝ) + 1))
    fun n ↦ by
      simpa only [Set.ofPred_forall] using MeasurableSet.iInter fun j ↦
        measurableSet_le (hf (d n)) ((hf (d j)).add_const (1 / ((k : ℝ) + 1)))
  have hnear (k : ℕ) (ω : Ω) (y : E) : f ω (d (q k ω)) ≤ f ω y + 1 / ((k : ℝ) + 1) := by
    have hcl : IsClosed {y | f ω (d (q k ω)) ≤ f ω y + 1 / ((k : ℝ) + 1)} :=
      isClosed_le continuous_const ((hc ω).add continuous_const)
    have hsub : Set.range d ⊆ {y | f ω (d (q k ω)) ≤ f ω y + 1 / ((k : ℝ) + 1)} := by
      rintro _ ⟨j, rfl⟩
      exact hqs k ω (hex ω _ (by positivity)) j
    have := hcl.closure_subset_iff.2 hsub
    rw [hd.closure_range] at this
    exact this (Set.mem_univ y)
  -- the near-minimisers stay in a compact sublevel set, so they have a measurable cluster point
  obtain ⟨v, hvm, hv⟩ := exists_measurable_mapClusterPt (fun k ω ↦ d (q k ω))
    (fun k ↦ measurable_from_nat.comp (hqm k)) fun ω ↦ by
      obtain ⟨t, ht, hts⟩ := mem_cocompact'.1 ((hcoer ω).eventually_gt_atTop (f ω 0 + 1))
      refine ht.isBounded.subset ?_
      rintro _ ⟨k, rfl⟩
      refine hts (Set.mem_compl fun h ↦ ?_)
      have h1 := hnear k ω 0
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h3 : f ω 0 + 1 < f ω (d (q k ω)) := h
      linarith
  -- a cluster point of near-minimisers is a minimiser, by continuity
  refine ⟨v, hvm, fun ω ↦ isMinOn_univ_iff.2 fun y ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra hlt
  have ho : IsOpen {θ | f ω y + ε < f ω θ} := isOpen_lt continuous_const (hc ω)
  have hfreq := mapClusterPt_iff_frequently.1 (hv ω) _ (ho.mem_nhds (not_le.1 hlt))
  have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
    (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  have hk3 : f ω y + ε < f ω (d (q k ω)) := hk1
  linarith [hnear k ω y]

end Selection
