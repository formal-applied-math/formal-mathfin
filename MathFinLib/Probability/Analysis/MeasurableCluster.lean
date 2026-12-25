/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Compact
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-!
# Measurable cluster points, minimisers, projections, square roots and inverses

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

Three constructions of linear algebra are measurable too: the orthogonal projection on the span of
countably many measurable vectors (`MathFinLib.stronglyMeasurable_starProjection_span`), a square
root of a positive semidefinite matrix (`MathFinLib.exists_measurable_matrixSqrt`), and the inverse
of a matrix (`MathFinLib.measurable_matrix_inv_apply`). So the solution of a linear system depends
measurably on the matrix and the right-hand side
(`MathFinLib.exists_measurable_sum_mul_eq_iff`).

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
* `MathFinLib.stronglyMeasurable_starProjection_span`: the orthogonal projection on the span of
  countably many measurable vectors is measurable.
* `MathFinLib.exists_measurable_matrixSqrt`: a measurable map sends each positive semidefinite
  matrix `C` to a matrix `R` with `R * Rᵀ = C`.
* `MathFinLib.measurable_matrix_inv_apply`: the entries of an inverse matrix are measurable.
* `MathFinLib.exists_measurable_sum_mul_eq_iff`: the measurable solution of a linear system.

## Tags

measurable selection, cluster point, Bolzano-Weierstrass, measurable minimiser, argmin,
M-estimator, coercive function, orthogonal projection, Gram-Schmidt, matrix square root,
matrix inverse, linear system, MSC 28B20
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

/-! ### The projection on a measurable span -/

section Projection

namespace MathFinLib

open MeasureTheory Set Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projection on `U ⊔ ℝ ∙ v` adds to that on `U` the component along `v - U.starProjection v`.
If `v ∈ U` the added term is zero. -/
theorem starProjection_sup_span_singleton (U : Submodule ℝ E) (v e : E) :
    (U ⊔ ℝ ∙ v).starProjection e = U.starProjection e
      + (⟪v - U.starProjection v, e⟫_ℝ / ‖v - U.starProjection v‖ ^ 2)
        • (v - U.starProjection v) := by
  set w := v - U.starProjection v with hw
  have hU {u : E} (hu : u ∈ U) : ⟪w, u⟫_ℝ = 0 := starProjection_inner_eq_zero v u hu
  have hmem {u : E} (hu : u ∈ U) : u ∈ U ⊔ ℝ ∙ v := le_sup_left (a := U) hu
  have hwm : w ∈ U ⊔ ℝ ∙ v := sub_mem (le_sup_right (a := U) (mem_span_singleton_self v))
    (hmem (starProjection_apply_mem U v))
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (add_mem (hmem (starProjection_apply_mem U e)) (smul_mem _ _ hwm)) fun y hy ↦ ?_
  obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.1 hy
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hz
  have hsplit : u + c • v = (u + c • U.starProjection v) + c • w := by
    rw [hw, smul_sub]
    abel
  have hu' : u + c • U.starProjection v ∈ U :=
    add_mem hu (smul_mem _ _ (starProjection_apply_mem U v))
  have h1 : ⟪e - U.starProjection e, u + c • U.starProjection v⟫_ℝ = 0 :=
    starProjection_inner_eq_zero e _ hu'
  have h2 : ⟪e - U.starProjection e, w⟫_ℝ = ⟪w, e⟫_ℝ := by
    rw [real_inner_comm, inner_sub_right, hU (starProjection_apply_mem U e), sub_zero]
  rw [hsplit, ← sub_sub, inner_sub_left, inner_add_right, h1, inner_smul_right, h2,
    inner_smul_left, inner_add_right, hU hu', inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h0]
  · have : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
    simp only [conj_trivial]
    field_simp
    ring

/-- **The projection on the span of measurable vectors is measurable.** For finitely many vectors
it is built one vector at a time (`starProjection_sup_span_singleton`); in finite dimension the span
of countably many vectors is that of finitely many of them, so the general case is a limit. -/
theorem stronglyMeasurable_starProjection_span {X ι : Type*} {m : MeasurableSpace X} [Countable ι]
    {v : ι → X → E} (hv : ∀ i, StronglyMeasurable (v i)) {e : X → E} (he : StronglyMeasurable e) :
    StronglyMeasurable fun x ↦ (span ℝ (range fun i ↦ v i x)).starProjection (e x) := by
  classical
  have hfin (s : Finset ι) : ∀ e : X → E, StronglyMeasurable e →
      StronglyMeasurable fun x ↦ (span ℝ ((fun i ↦ v i x) '' s)).starProjection (e x) := by
    induction s using Finset.induction_on with
    | empty =>
      intro e _
      simp only [Finset.coe_empty, image_empty, span_empty, starProjection_bot,
        zero_apply]
      exact stronglyMeasurable_const
    | insert i s _ ih =>
      intro e he
      have hspan (x : X) : span ℝ ((fun i ↦ v i x) '' (insert i s : Finset ι))
          = span ℝ ((fun i ↦ v i x) '' s) ⊔ span ℝ {v i x} := by
        rw [Finset.coe_insert, image_insert_eq, span_insert, sup_comm]
      simp only [hspan, starProjection_sup_span_singleton]
      have hw := (hv i).sub (ih (v i) (hv i))
      exact (ih e he).add (((hw.inner he).div (hw.norm.pow 2)).smul hw)
  obtain ⟨s, hs, hst⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hfin (s n) e he) ?_
  rw [tendsto_pi_nhds]
  intro x
  let U : ℕ →o Submodule ℝ E :=
    ⟨fun n ↦ span ℝ ((fun i ↦ v i x) '' s n), fun a b h ↦ span_mono (image_mono (hs h))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian ℝ E) U
  have hUn : span ℝ (range fun i ↦ v i x) = U n := by
    refine le_antisymm (span_le.2 ?_) (span_mono (image_subset_range _ _))
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := (hst.eventually (eventually_ge_atTop {i})).exists_forall_of_atTop
    have hmem : v i x ∈ U (max n k) := subset_span
      ⟨i, Finset.singleton_subset_iff.1 (hk _ (le_max_right n k)), rfl⟩
    rwa [← hn _ (le_max_left n k)] at hmem
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  simp only [hUn.trans (hn k hk)]
  rfl

end MathFinLib

end Projection

/-! ### Square roots of matrices -/

section MatrixSqrt

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

/-- **A measurable square root.** There is a measurable map `R` on the square matrices with
`R C * (R C)ᵀ = C` for every positive semidefinite `C`: the positive semidefinite square root. -/
theorem MathFinLib.exists_measurable_matrixSqrt (ι : Type*) [Fintype ι] :
    ∃ R : Matrix ι ι ℝ → Matrix ι ι ℝ, Measurable R ∧
      ∀ C : Matrix ι ι ℝ, C.PosSemidef → R C * (R C)ᵀ = C := by
  classical
  refine ⟨CFC.sqrt, CFC.measurable_sqrt, fun C hC ↦ ?_⟩
  have h : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian
  rw [h]
  exact CFC.sqrt_mul_sqrt_self C hC.nonneg

end MatrixSqrt

/-! ### Inverse matrices -/

/-- **The entries of the inverse matrix are measurable** if the entries of the matrix are. Where the
matrix is not invertible, the inverse is `0`. -/
theorem MathFinLib.measurable_matrix_inv_apply {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    [DecidableEq ι] {R : E → Matrix ι ι ℝ} (hR : ∀ i k, Measurable fun z ↦ R z i k) (i k : ι) :
    Measurable fun z ↦ (R z)⁻¹ i k := by
  have h : Measurable R := .of_eval_matrix R hR
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (continuous_id.matrix_det.measurable.comp h).inv.mul
    ((continuous_id.matrix_adjugate.matrix_elem i k).measurable.comp h)

/-- **The solution of a linear system is measurable in the data.** For a square matrix `A` and a
vector `b` with measurable entries there is a measurable `x` that is the only solution of `x A = b`
wherever `A` is invertible. -/
theorem MathFinLib.exists_measurable_sum_mul_eq_iff {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    [DecidableEq ι] {A : E → Matrix ι ι ℝ} (hA : ∀ i j, Measurable fun z ↦ A z i j)
    {b : ι → E → ℝ} (hb : ∀ j, Measurable (b j)) :
    ∃ x : ι → E → ℝ, (∀ i, Measurable (x i)) ∧ ∀ z, (A z).det ≠ 0 → ∀ y : ι → ℝ,
      (∀ j, ∑ i, y i * A z i j = b j z) ↔ ∀ i, y i = x i z := by
  refine ⟨fun i z ↦ ∑ j, b j z * (A z)⁻¹ j i, fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (hb j).mul (MathFinLib.measurable_matrix_inv_apply hA j i), fun z hz y ↦ ?_⟩
  have hu : IsUnit (A z).det := isUnit_iff_ne_zero.2 hz
  change (∀ j, (Matrix.vecMul y (A z)) j = (fun j ↦ b j z) j) ↔
    ∀ i, y i = (Matrix.vecMul (fun j ↦ b j z) (A z)⁻¹) i
  rw [← funext_iff, ← funext_iff]
  constructor
  · intro h
    rw [← h, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  · intro h
    rw [h, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
