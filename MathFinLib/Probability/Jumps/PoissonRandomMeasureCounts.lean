/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Jumps.PoissonCompensatedIsometryAdapted
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureLaplace
public import MathFinLib.Probability.Jumps.PoissonWaitingTimes
public import Mathlib.Order.SuccPred.IntervalSucc

/-!
# The jumps of a Poisson random measure in time

Let `N` be a Poisson random measure on `[0, ∞) × E` of intensity `dt ν(dx)`: a point `(s, x)` is a
jump at the time `s` with the mark `x`.

* **The counts are Poisson processes.** For a set `A` of marks with `ν A < ∞`, the number
  `N((0, t] × A)` of jumps up to `t` with a mark in `A` is a Poisson process of rate `ν A`
  (`PoissonRandomMeasure.exists_isPoissonProcess_count`), and for pairwise disjoint sets of marks
  these processes are independent (`PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess`).

  The paths of an `IsPoissonProcess` are counting paths for *every* outcome, but `N((0, t] × A)` may
  be infinite, or not a whole number, on a null set. So the statement gives a Poisson process `K`,
  measurable for the given `σ`-algebra, which is almost surely equal to `N((0, t] × A)` for all
  times `t` at once.
* **No two jumps share an instant.** Almost surely, at every time there is at most one jump
  (`PoissonRandomMeasure.ae_count_instant`). Here the marks may have infinite intensity. For
  `ν A < ∞` this is the fact that a Poisson process has jumps of size one, and `E` is a countable
  union of such sets.
* **The first jump.** For `ν A < ∞` there is almost surely a first jump with a mark in `A`, if there
  is one at all, and it is alone at its time (`PoissonRandomMeasure.ae_exists_first_jump`).

## Main results

* `exists_countingPath_of_dense`: a right-continuous increasing function with natural values at a
  dense set of times is a counting path.
* `PoissonRandomMeasure.exists_isPoissonProcess_count`,
  `PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess`: the counts are Poisson processes.
* `PoissonRandomMeasure.ae_count_instant`: no two jumps share an instant.
* `PoissonRandomMeasure.ae_exists_first_jump`: the first jump.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §2.3
* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Proposition 6.9 and
  Theorem 7.2

## Tags

Poisson random measure, Poisson process, jump times, simple point process, marked point process,
MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

/-- **A right-continuous increasing function with natural values on a dense set is a counting
path**: all its values are natural numbers, and as a function to `ℕ` it is increasing and
right-continuous. -/
theorem exists_countingPath_of_dense {F : ℝ≥0 → ℝ≥0∞} (hF : Monotone F)
    (hrc : ∀ t, ContinuousWithinAt F (Ioi t) t) {D : Set ℝ≥0} (hD : Dense D)
    (h : ∀ t ∈ D, ∃ n : ℕ, F t = n) :
    ∃ n : ℝ≥0 → ℕ, (∀ t, F t = n t) ∧ Monotone n ∧
      ∀ t, ContinuousWithinAt n (Ici t) t := by
  have hfin (t : ℝ≥0) : F t ≠ ⊤ := by
    obtain ⟨d, hd, htd⟩ := hD.exists_gt t
    obtain ⟨n, hn⟩ := h d hd
    exact ne_top_of_le_ne_top (hn ▸ ENNReal.natCast_ne_top n) (hF htd.le)
  -- after `t` the function stays below the next natural number
  have key (t : ℝ≥0) : ∃ n : ℕ, F t = n ∧ ∀ᶠ s in 𝓝[>] t, F s < n + 1 := by
    set n := ⌊(F t).toNNReal⌋₊
    have h1 : (n : ℝ≥0∞) ≤ F t := by
      rw [← ENNReal.coe_toNNReal (hfin t), ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
      exact Nat.floor_le zero_le
    have h2 : F t < n + 1 := by
      rw [← ENNReal.coe_toNNReal (hfin t)]
      exact_mod_cast Nat.lt_floor_add_one (F t).toNNReal
    have h3 : ∀ᶠ s in 𝓝[>] t, F s < n + 1 := (hrc t).eventually (gt_mem_nhds h2)
    refine ⟨n, le_antisymm ?_ h1, h3⟩
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h3
    obtain ⟨d, hd, hd'⟩ := hD.exists_between hu
    obtain ⟨k, hk⟩ := h d hd
    have h4 : (k : ℝ≥0∞) < n + 1 := hk ▸ hu' hd'
    have h5 : k ≤ n := Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    exact (hF hd'.1.le).trans (hk.trans_le (by exact_mod_cast h5))
  choose n hn hn' using key
  have hmono : Monotone n := fun s t hst ↦ by
    have h1 := hF hst
    rw [hn, hn] at h1
    exact_mod_cast h1
  refine ⟨n, hn, hmono, fun t ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, ← Ioi_union_left, nhdsWithin_union, eventually_sup]
  refine ⟨?_, by simp⟩
  filter_upwards [hn' t, self_mem_nhdsWithin] with s hs hts
  refine le_antisymm (hmono (le_of_lt hts)) (Nat.lt_succ_iff.1 ?_)
  rw [hn] at hs
  exact_mod_cast hs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

namespace PoissonRandomMeasure

/-- **The number of the jumps is a Poisson process.** Let `ν A` be finite. There is a Poisson
process `K` of rate `ν A` such that almost surely, for all times `t` at once, `K t` is the number of
the jumps in `(0, t]` with a mark in `A`.

The process `K` is measurable for the given σ-algebra of the probability space, and on a null set it
may differ from the number of the jumps. It is not shown to be adapted to the history of the jumps
(`PoissonRandomMeasure.history`), nor its increments to be independent of that history. -/
theorem exists_isPoissonProcess_count (N : PoissonRandomMeasure P ν) {A : Set E}
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) :
    ∃ K : ℝ≥0 → Ω → ℕ, IsPoissonProcess K (ν A).toNNReal P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N.N ω (Ioc (0 : ℝ) t ×ˢ A) = K t ω := by
  have hN := N.isPoissonRandomMeasure
  have hbox (s t : ℝ) : MeasurableSet (Ioc s t ×ˢ A) := measurableSet_Ioc.prod hA
  have hfin (s t : ℝ) : referenceIntensity ν (Ioc s t ×ˢ A) ≠ ⊤ :=
    referenceIntensity_box_ne_top hν
  -- almost surely the numbers of jumps are a counting path
  have h1 : ∀ᵐ ω ∂P, ∃ n : ℝ≥0 → ℕ, (∀ t : ℝ≥0, N.N ω (Ioc (0 : ℝ) t ×ˢ A) = n t) ∧
      Monotone n ∧ ∀ t, ContinuousWithinAt n (Ici t) t := by
    filter_upwards [ae_all_iff.2 fun k ↦ hN.ae_exists_nat_count_eq
      (hbox 0 (TopologicalSpace.denseSeq ℝ≥0 k)) (hfin 0 _)] with ω hω
    have hD := TopologicalSpace.denseRange_denseSeq ℝ≥0
    have hmono : Monotone fun t : ℝ≥0 ↦ N.N ω (Ioc (0 : ℝ) t ×ˢ A) := fun s t hst ↦
      measure_mono (prod_mono_left (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hst)))
    refine exists_countingPath_of_dense hmono (fun t ↦ ?_) hD (forall_mem_range.2 hω)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hD.exists_gt t
    obtain ⟨n, hn⟩ := hω k
    exact continuousWithinAt_measure_box hA hk (hn ▸ ENNReal.natCast_ne_top n)
  -- a version whose paths are all counting paths
  obtain ⟨K, hKm, hK0, hKmono, hKrc, hK⟩ := exists_countingPath_ae_eq (μ := P)
    (M := fun t ω ↦ ⌊(N.N ω (Ioc (0 : ℝ) t ×ˢ A)).toReal⌋₊)
    (fun t ↦ Nat.measurable_floor.comp (N.measurable_eval (hbox 0 t)).ennreal_toReal) (by
      filter_upwards [h1] with ω ⟨n, hn, hn1, hn2⟩
      simp only [hn, ENNReal.toReal_natCast, Nat.floor_natCast]
      refine ⟨?_, hn1, hn2⟩
      have h2 := hn 0
      simp only [NNReal.coe_zero, Ioc_self, empty_prod, measure_empty] at h2
      exact_mod_cast h2.symm)
  have hKN : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N.N ω (Ioc (0 : ℝ) t ×ˢ A) = K t ω := by
    filter_upwards [h1, hK] with ω ⟨n, hn, _⟩ h2 t
    rw [← h2 t, hn, ENNReal.toReal_natCast, Nat.floor_natCast]
  -- the increments are the numbers of jumps in disjoint boxes
  have hinc : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      N.N ω (Ioc (s : ℝ) t ×ˢ A) = ((K t ω - K s ω : ℕ) : ℝ≥0∞) := by
    filter_upwards [hKN] with ω hω s t hst
    have h2 : Ioc (0 : ℝ) t ×ˢ A = Ioc (0 : ℝ) s ×ˢ A ∪ Ioc (s : ℝ) t ×ˢ A := by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.2 hst)]
    have h3 := measure_union (μ := N.N ω) (disjoint_prod.2 (.inl (Ioc_disjoint_Ioc_of_le le_rfl)) :
      Disjoint (Ioc (0 : ℝ) s ×ˢ A) (Ioc (s : ℝ) t ×ˢ A)) (hbox s t)
    rw [← h2, hω, hω] at h3
    rw [ENNReal.natCast_sub, h3, ENNReal.add_sub_cancel_left (ENNReal.natCast_ne_top _)]
  refine ⟨K, ⟨hKm, hK0, hKmono, hKrc, .of_nat fun τ hτ _ ↦ ?_, fun s t hst ↦ ?_⟩, hKN⟩
  · have h2 : iIndepFun (fun k ω ↦ N.N ω (Ioc (τ k : ℝ) (τ (k + 1)) ×ˢ A)) P :=
      hN.iIndepFun_count (fun k ↦ hbox _ _) fun i j hij ↦ Set.disjoint_prod.2 (.inl
        (Monotone.pairwise_disjoint_on_Ioc_succ (f := fun k ↦ (τ k : ℝ))
          (fun _ _ h ↦ NNReal.coe_le_coe.2 (hτ h)) hij))
    refine (h2.comp (fun _ x ↦ ⌊x.toReal⌋₊) fun _ ↦
      Nat.measurable_floor.comp ENNReal.measurable_toReal).congr fun k ↦ ?_
    filter_upwards [hinc] with ω hω
    rw [comp_apply, hω _ _ (hτ k.le_succ), ENNReal.toReal_natCast, Nat.floor_natCast]
  · refine (MeasurableEmbedding.natCast (α := ℝ≥0∞)).map_injective ?_
    have h2 := N.poisson_law (hbox s t) (hfin s t)
    have h3 : (referenceIntensity ν (Ioc (s : ℝ) t ×ˢ A)).toNNReal = (ν A).toNNReal * (t - s) := by
      ext
      rw [ENNReal.coe_toNNReal_eq_toReal, referenceIntensity_box_toReal s.coe_nonneg
        (NNReal.coe_le_coe.2 hst), NNReal.coe_mul, NNReal.coe_sub hst,
        ENNReal.coe_toNNReal_eq_toReal, mul_comm]
    rw [h3] at h2
    rw [Measure.map_map measurable_from_nat (show Measurable fun ω ↦ K t ω - K s ω from
      (hKm t).sub (hKm s))]
    refine (Measure.map_congr ?_).trans h2
    filter_upwards [hinc] with ω hω using (hω s t hst).symm

/-- **The jumps with marks in disjoint sets are independent Poisson processes.** Let the sets `A k`
be pairwise disjoint with `ν (A k)` finite. There are independent Poisson processes `K k` of rates
`ν (A k)` such that for each `k`, almost surely, for all times `t` at once, `K k t` is the number of
the jumps in `(0, t]` with a mark in `A k`. -/
theorem exists_iIndepFun_isPoissonProcess (N : PoissonRandomMeasure P ν) {κ : Type*}
    {A : κ → Set E} (hA : ∀ k, MeasurableSet (A k)) (hd : Pairwise (Disjoint on A))
    (hν : ∀ k, ν (A k) ≠ ⊤) : ∃ K : κ → ℝ≥0 → Ω → ℕ,
      (∀ k, IsPoissonProcess (K k) (ν (A k)).toNNReal P) ∧ iIndepFun (fun k ω t ↦ K k t ω) P ∧
      ∀ k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N.N ω (Ioc (0 : ℝ) t ×ˢ A k) = K k t ω := by
  choose K hK hKN using fun k ↦ N.exists_isPoissonProcess_count (hA k) (hν k)
  refine ⟨K, hK, ?_, hKN⟩
  have hR (k : κ) : MeasurableSet ((univ : Set ℝ) ×ˢ A k) := MeasurableSet.univ.prod (hA k)
  have h := (N.isPoissonRandomMeasure.iIndepFun_restrict hR fun i j hij ↦
    Set.disjoint_prod.2 (.inr (hd hij))).comp
      (fun k μ (t : ℝ≥0) ↦ ⌊(μ (Ioc (0 : ℝ) t ×ˢ A k)).toReal⌋₊) fun k ↦ measurable_pi_iff.2
        fun t ↦ Nat.measurable_floor.comp
          (Measure.measurable_coe (measurableSet_Ioc.prod (hA k))).ennreal_toReal
  refine h.congr fun k ↦ ?_
  filter_upwards [hKN k] with ω hω
  funext t
  rw [comp_apply, Measure.restrict_apply (measurableSet_Ioc.prod (hA k)), inter_eq_left.2
    (prod_mono_left (subset_univ _)), hω, ENNReal.toReal_natCast, Nat.floor_natCast]

/-- The number of the jumps strictly before `s` is the left limit of the counting path. -/
private lemma count_Ioo_eq_leftLim {N : PoissonRandomMeasure P ν} {A : Set E} {K : ℝ≥0 → Ω → ℕ}
    {r : ℝ≥0} (hK : IsPoissonProcess K r P) {ω : Ω}
    (hω : ∀ t : ℝ≥0, N.N ω (Ioc (0 : ℝ) t ×ˢ A) = K t ω) {s : ℝ≥0} (hs : 0 < s) :
    N.N ω (Ioo (0 : ℝ) s ×ˢ A) = leftLim (K · ω) s := by
  -- just before `s` the count is constant
  obtain ⟨r, hrs, hr⟩ : ∃ r < s, ∀ u ∈ Ioo r s, K u ω = leftLim (K · ω) s := by
    have h1 := (hK.mono ω).tendsto_leftLim s
    rw [nhds_discrete, tendsto_pure] at h1
    obtain ⟨r, hr, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).1 h1
    exact ⟨r, hr, fun u hu ↦ h2 hu⟩
  obtain ⟨u, hu, hus, hu'⟩ := exists_seq_strictMono_tendsto' hrs
  have h1 : Ioo (0 : ℝ) s ×ˢ A = ⋃ n, Ioc (0 : ℝ) (u n) ×ˢ A := by
    rw [← iUnion_prod_const]
    congr 1
    ext x
    simp only [mem_Ioo, mem_iUnion, mem_Ioc, exists_and_left]
    refine and_congr_right fun hx ↦ ⟨fun hxs ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (hus n).2⟩
    have h2 : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 s) := NNReal.tendsto_coe.2 hu'
    exact ((h2.eventually (lt_mem_nhds hxs)).exists).imp fun n hn ↦ hn.le
  have h2 : Monotone fun n ↦ Ioc (0 : ℝ) (u n) ×ˢ A := fun i j hij ↦
    prod_mono_left (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 (hu.monotone hij)))
  rw [h1, h2.measure_iUnion]
  simp [hω, hr _ (hus _)]

/-- The number of the jumps at the time `s` is the jump of the counting path. -/
private lemma count_instant_eq {N : PoissonRandomMeasure P ν} {A : Set E} (hA : MeasurableSet A)
    {K : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hK : IsPoissonProcess K r P) {ω : Ω}
    (hω : ∀ t : ℝ≥0, N.N ω (Ioc (0 : ℝ) t ×ˢ A) = K t ω) {s : ℝ≥0} (hs : 0 < s) :
    N.N ω ({(s : ℝ)} ×ˢ A) = ((K s ω - leftLim (K · ω) s : ℕ) : ℝ≥0∞) := by
  have h1 : N.N ω (Ioc (0 : ℝ) s ×ˢ A) = leftLim (K · ω) s + N.N ω ({(s : ℝ)} ×ˢ A) := by
    rw [← count_Ioo_eq_leftLim hK hω hs, ← measure_union (Set.disjoint_prod.2 (.inl (by simp)))
      ((measurableSet_singleton _).prod hA), ← union_prod, Ioo_union_right (by exact_mod_cast hs)]
  rw [ENNReal.natCast_sub, ← hω, h1, ENNReal.add_sub_cancel_left (ENNReal.natCast_ne_top _)]

/-- The jumps at one time, for a set of marks of finite intensity. -/
private lemma ae_count_instant_of_ne_top (N : PoissonRandomMeasure P ν) {A : Set E}
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, N.N ω ({s} ×ˢ A) = 0 ∨ N.N ω ({s} ×ˢ A) = 1 := by
  obtain ⟨K, hK, hKN⟩ := N.exists_isPoissonProcess_count hA hν
  have h0 : referenceIntensity ν (Iic (0 : ℝ) ×ˢ univ) = 0 := by
    rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ici, Icc_self, Real.volume_singleton, zero_mul]
  filter_upwards [hKN, hK.ae_le_leftLim_add_one, N.isPoissonRandomMeasure.ae_count_eq_zero
    (measurableSet_Iic.prod .univ) h0] with ω h1 h2 h3 s
  rcases le_or_gt s 0 with hs | hs
  · exact .inl (measure_mono_null (prod_mono (singleton_subset_iff.2 hs) (subset_univ A)) h3)
  lift s to ℝ≥0 using hs.le
  rw [count_instant_eq hA hK h1 (by exact_mod_cast hs)]
  have h4 : K s ω - leftLim (K · ω) s = 0 ∨ K s ω - leftLim (K · ω) s = 1 := by
    have := h2 s
    omega
  exact h4.imp (fun h ↦ by simp [h]) fun h ↦ by simp [h]

/-- **Almost surely no two jumps share an instant**: outside one null set, at every time `s` there
is no jump or exactly one jump with a mark in `A`. The set `A` of marks may have infinite intensity;
for `A = univ` these are all jumps. -/
theorem ae_count_instant (N : PoissonRandomMeasure P ν) {A : Set E} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, N.N ω ({s} ×ˢ A) = 0 ∨ N.N ω ({s} ×ˢ A) = 1 := by
  filter_upwards [ae_all_iff.2 fun n ↦ N.ae_count_instant_of_ne_top
    (hA.inter (measurableSet_spanningSets ν n)) ((measure_mono inter_subset_right).trans_lt
      (measure_spanningSets_lt_top ν n)).ne] with ω hω s
  have h1 : ({s} : Set ℝ) ×ˢ A = ⋃ n, {s} ×ˢ (A ∩ spanningSets ν n) := by
    rw [← prod_iUnion, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  by_cases h : ∃ n, N.N ω ({s} ×ˢ (A ∩ spanningSets ν n)) = 1
  · obtain ⟨n, hn⟩ := h
    have h2 : Monotone fun n ↦ ({s} : Set ℝ) ×ˢ (A ∩ spanningSets ν n) := fun i j hij ↦
      prod_mono_right (inter_subset_inter_right A (monotone_spanningSets ν hij))
    refine .inr (le_antisymm ?_ (hn ▸ measure_mono (prod_mono_right inter_subset_left)))
    rw [h1, h2.measure_iUnion]
    exact iSup_le fun k ↦ by rcases hω k s with h3 | h3 <;> simp [h3]
  · push Not at h
    exact .inl (h1 ▸ measure_iUnion_null fun n ↦ (hω n s).resolve_right (h n))

/-- **The first jump.** Let `ν A` be finite. Almost surely, for all times `T` at once: if there is a
jump in `(0, T]` with a mark in `A`, then there is a first one. It is at a time `s ∈ (0, T]`,
exactly one jump with a mark in `A` is at the time `s`, and none is before it. -/
theorem ae_exists_first_jump (N : PoissonRandomMeasure P ν) {A : Set E} (hA : MeasurableSet A)
    (hν : ν A ≠ ⊤) : ∀ᵐ ω ∂P, ∀ T : ℝ, N.N ω (Ioc 0 T ×ˢ A) ≠ 0 →
      ∃ s ∈ Ioc 0 T, N.N ω (Ioo 0 s ×ˢ A) = 0 ∧ N.N ω ({s} ×ˢ A) = 1 := by
  obtain ⟨K, hK, hKN⟩ := N.exists_isPoissonProcess_count hA hν
  filter_upwards [hKN, N.ae_count_instant hA] with ω h1 h2 T hT
  have hT0 : 0 ≤ T := by
    by_contra h
    simp [Ioc_eq_empty_of_le (not_le.1 h).le] at hT
  lift T to ℝ≥0 using hT0
  have h3 (t : ℝ≥0) := countArrivalTime_le_iff (k := 1) (t := t) (hK.mono ω) (hK.rightCont ω)
  have h4 : 1 ≤ K T ω := by
    rw [h1] at hT
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hT)
  -- the time of the first jump
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1
    (ne_top_of_le_ne_top ENNReal.coe_ne_top ((h3 T).2 h4))
  change (s : ℝ≥0∞) = _ at hs
  simp only [← hs, ENNReal.coe_le_coe] at h3
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h ↦ ?_
    have h5 := (h3 0).1 h.le
    simp [hK.zero] at h5
  have h5 : leftLim (K · ω) s = 0 := by
    have := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    refine tendsto_nhds_unique ((hK.mono ω).tendsto_leftLim s) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (Nat.lt_one_iff.1 (not_le.1 fun h ↦ (not_le.2 hr) ((h3 r).2 h))).symm
  refine ⟨s, ⟨by exact_mod_cast hs0, by exact_mod_cast (h3 T).2 h4⟩, ?_, (h2 s).resolve_left ?_⟩
  · rw [count_Ioo_eq_leftLim hK h1 hs0, h5, Nat.cast_zero]
  · rw [count_instant_eq hA hK h1 hs0, h5, tsub_zero]
    exact_mod_cast Nat.one_le_iff_ne_zero.1 ((h3 s).1 le_rfl)

end PoissonRandomMeasure

end MathFinLib
