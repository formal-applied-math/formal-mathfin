/-
Copyright (c) 2026 axknxla, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.LocalisationInMeasure
public import MathFinLib.Probability.Martingales.QuadraticSums
public import MathFinLib.Probability.Martingales.StoppedProcessPaths
public import BrownianMotion.StochasticIntegral.DoobLp
public import BrownianMotion.StochasticIntegral.SimpleProcess
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Topology.Order.Cadlag

/-!
# The elementary integral and uniform convergence in probability

The elementary integral `∫₀ᵗ V dX` of a simple predictable process `V` against a process `X` is a
sum of holdings times increments. This module has the facts about it which need no assumption on
`X` beyond adapted or right-continuous paths, and the notions in which a general stochastic
integral is stated: locally bounded integrands, and convergence uniformly on bounded time intervals
in probability.

* **Grids.** The endpoints of the intervals of `V` and any further finite set of times lie on one
  increasing grid of `[0, T]`, on which the elementary integral is the transform of a discrete
  process (`IsGrid.simpleInt_eq`).
* **Boundedness.** `H` is locally bounded if it is bounded on `(0, ρₙ]` along stopping times `ρₙ`
  which increase to `∞`. Then almost every path of `H` is bounded on bounded time intervals.
* **Convergence.** The limit is unique up to indistinguishability, a subsequence converges almost
  surely, and a Cauchy sequence of adapted càdlàg processes has an adapted càdlàg limit when the
  filtration is complete.

## Main definitions

* `simpleInt`: the elementary integral of a real simple process.
* `bandProcess`: a bounded weight on one interval `(a, b]`, as a simple process.
* `endpoints`, `IsGrid`: the endpoints of a simple process, and grids of `[0, T]` through them.
* `IsLocallyBounded`, `IsPathBounded`: boundedness on `(0, ρₙ]` along a localising sequence, and
  boundedness of one path on bounded time intervals.
* `supUpTo`: the supremum of `|Y|` over `[0, T]`.
* `TendstoUcp`: convergence uniformly on bounded time intervals in probability.

## Main results

* `simpleIntegral_apply`, `martingale_simpleIntegral`, `memLp_simpleInt`: the elementary integral as
  a sum, against a martingale, and against a process in `Lᵖ`.
* `exists_isGrid`, `IsGrid.simpleInt_eq`: the elementary integral on a grid.
* `exists_simpleProcess_comp`: a bounded function of a simple process is simple.
* `measure_lt_supUpTo_le`: a bound for the supremum over finite sets of times is one over `[0, T]`.
* `TendstoUcp.ae_eq`, `TendstoUcp.exists_subseq`, `exists_tendstoUcp_of_cauchy`: uniqueness of the
  limit, almost sure convergence of a subsequence, completeness.
* `exists_subseq_ae_tendsto_of_tendstoUcp`: one subsequence for countably many such sequences.
* `exists_stronglyAdapted_forall_of_ae`, `IsLocallyBounded.congr_ae`: for a complete filtration a
  property of almost all paths can be had for all paths, and local boundedness does not see null
  sets.
* `tendstoUcp_iff_forall_exists_le`: the same convergence without the supremum.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

simple process, elementary integral, locally bounded process, uniform convergence in probability,
localisation, càdlàg process, MSC 60H05, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X Y Z M : ℝ≥0 → Ω → ℝ} {H G K : ℝ≥0 × Ω → ℝ} {S T : ℝ≥0} {ω : Ω}

/-! ### The elementary integral -/

/-- The elementary integral of a real simple process. -/
noncomputable abbrev simpleInt (V : SimpleProcess ℝ 𝓕) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V X

/-- The elementary integral of a simple process, written out. -/
theorem simpleIntegral_apply (V : SimpleProcess ℝ 𝓕) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V X t ω
      = ∑ p ∈ V.value.support, V.value p ω * (X (min p.2 t) ω - X (min p.1 t) ω) := by
  simp only [SimpleProcess.integral, ContinuousLinearMap.mul_apply', Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [stoppedProcess, ← WithTop.coe_min, coe_untopA]

/-- **The elementary integral against a martingale is a martingale.** -/
theorem martingale_simpleIntegral [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (V : SimpleProcess ℝ 𝓕) :
    Martingale (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M) 𝓕 P := by
  have e : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M
      = ∑ p ∈ V.value.support,
        fun t ω ↦ V.value p ω * (M (min p.2 t) ω - M (min p.1 t) ω) := by
    funext t ω
    simp only [simpleIntegral_apply, Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction _ (fun X ↦ Martingale X 𝓕 P) (fun _ _ ↦ Martingale.add)
    (martingale_zero _ _ _) fun p hp ↦
      martingale_mul_increment hM (V.le_of_mem_support_value p hp)
        (V.measurable_value p).stronglyMeasurable (C := V.valueBound)
        fun ω ↦ V.value_le_valueBound p ω

/-- The elementary integral at a fixed time is in `Lᵖ` if the integrator is. -/
theorem memLp_simpleInt {p : ℝ≥0∞} (hX : ∀ t, MemLp (X t) p P) (V : SimpleProcess ℝ 𝓕) (t : ℝ≥0) :
    MemLp (simpleInt V X t) p P := by
  have e : simpleInt V X t = fun ω ↦ ∑ q ∈ V.value.support,
      V.value q ω * (X (min q.2 t) ω - X (min q.1 t) ω) := funext (simpleIntegral_apply V X t)
  rw [e]
  exact memLp_finsetSum _ fun q _ ↦ MemLp.mul (r := p) (memLp_top_of_bound
    ((V.measurable_value q).mono (𝓕.le _) le_rfl).aestronglyMeasurable _
    (.of_forall (V.value_le_valueBound q))) ((hX _).sub (hX _))

/-- The elementary integral up to `t` depends only on the integrator up to `t`. -/
theorem simpleInt_congr_of_forall_le {Y : ℝ≥0 → Ω → ℝ} (V : SimpleProcess ℝ 𝓕) {t : ℝ≥0}
    (h : ∀ s ≤ t, X s ω = Y s ω) : simpleInt V X t ω = simpleInt V Y t ω := by
  simp only [simpleInt, simpleIntegral_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [h _ (min_le_right _ _), h _ (min_le_right _ _)]

/-- The elementary integral against a right-continuous path is right-continuous. -/
theorem isRightContinuous_simpleInt (V : SimpleProcess ℝ 𝓕) {ω : Ω}
    (hX : IsRightContinuous (X · ω)) : IsRightContinuous (simpleInt V X · ω) := by
  intro x
  have h (c : ℝ≥0) : IsRightContinuous fun t ↦ X (min c t) ω :=
    hX.comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_left c h)
      (continuous_const.min continuous_id)
  simp only [simpleInt, simpleIntegral_apply]
  exact tendsto_finsetSum _ fun p _ ↦ ((h p.2 x).sub (h p.1 x)).const_mul _

/-- The elementary integral against an adapted process is adapted. -/
theorem stronglyAdapted_simpleInt (V : SimpleProcess ℝ 𝓕) (ha : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (simpleInt V X) := fun t ↦ by
  have e : simpleInt V X t = fun ω ↦ ∑ p ∈ V.value.support,
      V.value p ω * (X (min p.2 t) ω - X (min p.1 t) ω) :=
    funext fun ω ↦ simpleIntegral_apply V X t ω
  rw [e]
  refine Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ?_
  rcases le_total p.1 t with h | h
  · exact ((V.measurable_value p).stronglyMeasurable.mono (𝓕.mono h)).mul
      (((ha _).mono (𝓕.mono (min_le_right _ _))).sub ((ha _).mono (𝓕.mono (min_le_right _ _))))
  · have h2 (hp : p ∈ V.value.support) : min p.2 t = t :=
      min_eq_right (h.trans (V.le_of_mem_support_value p hp))
    by_cases hp : p ∈ V.value.support
    · simp only [h2 hp, min_eq_right h, sub_self, mul_zero]
      exact stronglyMeasurable_const
    · simp only [Finsupp.notMem_support_iff.1 hp, Pi.zero_apply, zero_mul]
      exact stronglyMeasurable_const

/-- The elementary integral against a càdlàg path is càdlàg. -/
theorem isCadlag_simpleInt (V : SimpleProcess ℝ 𝓕) (hc : IsCadlag (X · ω)) :
    IsCadlag (simpleInt V X · ω) := by
  have e : (simpleInt V X · ω) = fun t ↦ ∑ p ∈ V.value.support,
      V.value p ω * (X (min p.2 t) ω - X (min p.1 t) ω) :=
    funext fun t ↦ simpleIntegral_apply V X t ω
  rw [e]
  have h (a : ℝ≥0) : IsCadlag fun t ↦ X (min a t) ω :=
    hc.comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min le_rfl h)
      (continuous_const.min continuous_id)
  induction V.value.support using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const
  | insert p s hp ih =>
    simp only [Finset.sum_insert hp]
    exact (((h p.2).sub (h p.1)).const_smul (V.value p ω)).add ih

/-- The simple process equal to `W` on `(a, b]`, for `W` bounded and known at `a`. -/
noncomputable def bandProcess (a b : ℝ≥0) (hab : a ≤ b) (W : Ω → ℝ)
    (hW : Measurable[𝓕 a] W) (hWb : ∃ C, ∀ ω, ‖W ω‖ ≤ C) : SimpleProcess ℝ 𝓕 where
  valueBot := 0
  value := Finsupp.single (a, b) W
  le_of_mem_support_value p hp := by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    exact hab
  measurable_valueBot := measurable_const
  measurable_value' p hp := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
    rwa [Finsupp.single_eq_same]
  bounded_valueBot := ⟨0, fun _ ↦ by simp⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := hWb
    refine ⟨C, fun p hp ω ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
    rw [Finsupp.single_eq_same]
    exact hC ω

theorem coe_bandProcess (a b : ℝ≥0) (hab : a ≤ b) (W : Ω → ℝ) (hW : Measurable[𝓕 a] W)
    (hWb : ∃ C, ∀ ω, ‖W ω‖ ≤ C) (s : ℝ≥0) (ω : Ω) :
    bandProcess a b hab W hW hWb s ω = (Ioc a b).indicator (fun _ ↦ W ω) s := by
  rw [SimpleProcess.apply_eq]
  change ({⊥} : Set ℝ≥0).indicator (fun _ ↦ (0 : ℝ)) s
    + (Finsupp.single (a, b) W).sum (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) s) = _
  rw [Finsupp.sum_single_index (by simp), indicator_zero, zero_add]

/-- The sum of the bands `W i` on `(t i, t (i+1)]`, `i < n`. -/
theorem exists_stepProcess (t : ℕ → ℝ≥0) (ht : Monotone t) (W : ℕ → Ω → ℝ)
    (hW : ∀ i, Measurable[𝓕 (t i)] (W i)) (hWb : ∀ i, ∃ C, ∀ ω, ‖W i ω‖ ≤ C) (n : ℕ) :
    ∃ V : SimpleProcess ℝ 𝓕,
      (∀ s ω, V s ω = ∑ i ∈ Finset.range n, (Ioc (t i) (t (i + 1))).indicator
        (fun _ ↦ W i ω) s) ∧
      ∀ (Z : ℝ≥0 → Ω → ℝ) u ω, SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V Z u ω
        = ∑ i ∈ Finset.range n, W i ω * (Z (min (t (i + 1)) u) ω - Z (min (t i) u) ω) := by
  induction n with
  | zero =>
    refine ⟨0, fun s ω ↦ by simp, fun Z u ω ↦ ?_⟩
    rw [simpleIntegral_apply]
    simp
  | succ n ih =>
    obtain ⟨V, hV, hVi⟩ := ih
    set U := bandProcess (t n) (t (n + 1)) (ht n.le_succ) (W n) (hW n) (hWb n) with hU
    refine ⟨V + U, fun s ω ↦ ?_, fun Z u ω ↦ ?_⟩
    · rw [SimpleProcess.coe_add, Finset.sum_range_succ, Pi.add_apply, Pi.add_apply, hV, hU,
        coe_bandProcess]
    · have h : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) U Z u ω
          = W n ω * (Z (min (t (n + 1)) u) ω - Z (min (t n) u) ω) := by
        rw [simpleIntegral_apply]
        change ∑ p ∈ (Finsupp.single (t n, t (n + 1)) (W n)).support,
          Finsupp.single (t n, t (n + 1)) (W n) p ω * (Z (min p.2 u) ω - Z (min p.1 u) ω) = _
        rw [Finset.sum_subset Finsupp.support_single_subset, Finset.sum_singleton,
          Finsupp.single_eq_same]
        intro p _ hp
        rw [Finsupp.notMem_support_iff.1 hp, Pi.zero_apply, zero_mul]
      rw [SimpleProcess.integral_add_left, Pi.add_apply, Pi.add_apply, hVi, h,
        Finset.sum_range_succ]

/-- A weight known at `a`, on the time band `(a, b]`, is predictable. -/
theorem stronglyMeasurable_predictable_band (a b : ℝ≥0) {W : Ω → ℝ}
    (hW : StronglyMeasurable[𝓕 a] W) :
    StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦
      (Ioc a b).indicator (fun _ ↦ W z.2) z.1 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine Measurable.stronglyMeasurable fun U hU ↦ ?_
  have hR := measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) a b (hW.measurable hU)
  by_cases h0 : (0 : ℝ) ∈ U
  · have e : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ W z.2) z.1) ⁻¹' U
        = (Ioc a b ×ˢ (W ⁻¹' U)) ∪ (Ioc a b ×ˢ univ)ᶜ := by
      ext ⟨t, ω⟩
      by_cases ht : t ∈ Ioc a b <;> simp [-mem_Ioc, ht, h0]
    rw [e]
    exact hR.union (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ).compl
  · have e : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ W z.2) z.1) ⁻¹' U
        = Ioc a b ×ˢ (W ⁻¹' U) := by
      ext ⟨t, ω⟩
      by_cases ht : t ∈ Ioc a b <;> simp [-mem_Ioc, ht, h0]
    rw [e]
    exact hR

/-! ### Simple processes on a grid -/

/-- The times at which a simple process can change its value. -/
noncomputable def endpoints (V : SimpleProcess ℝ 𝓕) : Finset ℝ≥0 :=
  V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd

/-- A **grid** on `[0, T]` that contains the times of `E` in `[0, T]`: a nondecreasing sequence from
`0` to `T`, constant from the index `N` on, that jumps over no point of `E`. -/
structure IsGrid (E : Finset ℝ≥0) (T : ℝ≥0) (t : ℕ → ℝ≥0) (N : ℕ) : Prop where
  mono : Monotone t
  zero : t 0 = 0
  le : ∀ n, t n ≤ T
  eq_of_le : ∀ n, N ≤ n → t n = T
  le_or_le : ∀ s ∈ E, ∀ n, s ≤ t n ∨ t (n + 1) ≤ s

/-- Each point of `E` in `[0, T]` is a point of the grid. -/
theorem IsGrid.exists_eq {E : Finset ℝ≥0} {T : ℝ≥0} {t : ℕ → ℝ≥0} {N : ℕ} (h : IsGrid E T t N)
    {s : ℝ≥0} (hs : s ∈ E) (hsT : s ≤ T) : ∃ n ≤ N, t n = s := by
  classical
  have hex : ∃ n, s ≤ t n := ⟨N, hsT.trans_eq (h.eq_of_le N le_rfl).symm⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (hsT.trans_eq (h.eq_of_le N le_rfl).symm),
    le_antisymm ?_ (Nat.find_spec hex)⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | h1
  · rw [h0, h.zero]
    exact zero_le
  · rw [h1]
    refine (h.le_or_le s hs _).resolve_left (Nat.find_min hex ?_)
    exact (Nat.lt_succ_self _).trans_eq h1.symm

/-- Each finite set of times has a grid. -/
theorem exists_isGrid (E : Finset ℝ≥0) (T : ℝ≥0) : ∃ t N, IsGrid E T t N := by
  classical
  set J : Finset ℝ≥0 := insert 0 (insert T (E.filter (· ≤ T))) with hJ
  have hJT : ∀ s ∈ J, s ≤ T := by
    intro s hs
    simp only [hJ, Finset.mem_insert, Finset.mem_filter] at hs
    rcases hs with rfl | rfl | hs
    exacts [zero_le, le_rfl, hs.2]
  have hJ0 : 0 < J.card := Finset.card_pos.2 ⟨0, by simp [hJ]⟩
  set e := J.orderEmbOfFin rfl with he
  set t : ℕ → ℝ≥0 := fun k ↦ if hk : k < J.card then e ⟨k, hk⟩ else T with ht
  have hmem {k : ℕ} (hk : k < J.card) : t k = e ⟨k, hk⟩ := dite_eq_left hk
  have hout {k : ℕ} (hk : J.card ≤ k) : t k = T := dite_eq_right hk.not_gt
  have hle (k : ℕ) : t k ≤ T := by
    rcases lt_or_ge k J.card with hk | hk
    · exact (hmem hk).trans_le (hJT _ (J.orderEmbOfFin_mem rfl _))
    · exact (hout hk).le
  have hidx {s : ℝ≥0} (hs : s ∈ J) : ∃ i : Fin J.card, e i = s := by
    have h : s ∈ Set.range e := by
      rw [he, J.range_orderEmbOfFin rfl]
      exact hs
    exact h
  refine ⟨t, J.card, fun k l hkl ↦ ?_, ?_, hle, fun n hn ↦ hout hn, fun s hs n ↦ ?_⟩
  · rcases lt_or_ge l J.card with hl | hl
    · rw [hmem hl, hmem (hkl.trans_lt hl)]
      exact e.monotone hkl
    · rw [hout hl]
      exact hle k
  · obtain ⟨i, hi⟩ := hidx (s := 0) (by simp [hJ])
    refine le_antisymm ?_ zero_le
    rw [hmem hJ0, ← hi]
    exact e.monotone (Nat.zero_le _)
  · rcases lt_or_ge T s with hTs | hsT
    · exact .inr ((hle _).trans hTs.le)
    obtain ⟨i, hi⟩ := hidx (s := s) (by simp [hJ, hs, hsT])
    rcases lt_or_ge n i with hin | hin
    · refine .inr ?_
      have h1 : n + 1 < J.card := (Nat.succ_le_of_lt hin).trans_lt i.2
      rw [hmem h1, ← hi]
      exact e.monotone (Nat.succ_le_of_lt hin)
    · refine .inl ?_
      rcases lt_or_ge n J.card with hn | hn
      · rw [hmem hn, ← hi]
        exact e.monotone hin
      · rw [hout hn]
        exact hsT

/-- Between two times that enclose no endpoint of `V` the elementary integral grows by the value of
`V` times the increment of the integrator. -/
theorem simpleInt_sub_of_forall_endpoints (V : SimpleProcess ℝ 𝓕) (X : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) (h : ∀ u ∈ endpoints V, u ≤ s ∨ t ≤ u) (ω : Ω) :
    simpleInt V X t ω - simpleInt V X s ω = V t ω * (X t ω - X s ω) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have ht0 : t ∉ ({⊥} : Set ℝ≥0) := ((zero_le (a := s)).trans_lt hlt).ne'
  simp only [simpleInt, simpleIntegral_apply]
  rw [SimpleProcess.apply_eq, indicator_of_notMem ht0, zero_add, Finsupp.sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := h p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have h2 := h p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  have h12 := V.le_of_mem_support_value p hp
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [indicator_of_notMem (fun hp : t ∈ Ioc p.1 p.2 ↦ (hp.2.trans h2).not_gt hlt),
        min_eq_left (h1.trans hst), min_eq_left (h2.trans hst), min_eq_left h1, min_eq_left h2]
      ring
    · rw [indicator_of_mem (show t ∈ Ioc p.1 p.2 from ⟨h1.trans_lt hlt, h2⟩), min_eq_right h2,
        min_eq_left (h1.trans hst), min_eq_right (hst.trans h2), min_eq_left h1]
      ring
  · have h2' : t ≤ p.2 := h1.trans h12
    rw [indicator_of_notMem (fun hp : t ∈ Ioc p.1 p.2 ↦ h1.not_gt hp.1), min_eq_right h2',
      min_eq_right h1, min_eq_right (hst.trans h2'), min_eq_right (hst.trans h1)]
    ring

/-- A simple process does not change between two times that enclose no endpoint. -/
theorem simple_eq_of_forall_endpoints (V : SimpleProcess ℝ 𝓕) {s t : ℝ≥0} (hs : 0 < s)
    (hst : s ≤ t) (h : ∀ u ∈ endpoints V, u < s ∨ t ≤ u) (ω : Ω) : V s ω = V t ω := by
  have hs0 : s ∉ ({⊥} : Set ℝ≥0) := hs.ne'
  have ht0 : t ∉ ({⊥} : Set ℝ≥0) := (hs.trans_le hst).ne'
  rw [SimpleProcess.apply_eq, SimpleProcess.apply_eq, indicator_of_notMem hs0,
    indicator_of_notMem ht0, Finsupp.sum, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := h p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have h2 := h p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  have e : s ∈ Ioc p.1 p.2 ↔ t ∈ Ioc p.1 p.2 := by
    simp only [mem_Ioc]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨h3.trans_le hst, h2.resolve_left h4.not_gt⟩
    · rintro ⟨h3, h4⟩
      exact ⟨h1.resolve_right h3.not_ge, hst.trans h4⟩
  by_cases h3 : s ∈ Ioc p.1 p.2
  · rw [indicator_of_mem h3, indicator_of_mem (e.1 h3)]
  · rw [indicator_of_notMem h3, indicator_of_notMem (mt e.2 h3)]

/-- The value of a simple process at `t` is known at `s` if no endpoint lies between. -/
theorem stronglyMeasurable_simple_of_forall_endpoints (V : SimpleProcess ℝ 𝓕) {s t : ℝ≥0}
    (h : ∀ u ∈ endpoints V, u ≤ s ∨ t ≤ u) : StronglyMeasurable[𝓕 s] (V t) := by
  refine Measurable.stronglyMeasurable ?_
  have e : V t = fun ω ↦ ({⊥} : Set ℝ≥0).indicator (fun _ ↦ V.valueBot ω) t
      + ∑ p ∈ V.value.support, (Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) t := by
    funext ω
    rw [SimpleProcess.apply_eq, Finsupp.sum]
  rw [e]
  refine Measurable.add ?_ (Finset.measurable_fun_sum _ fun p hp ↦ ?_)
  · by_cases ht : t ∈ ({⊥} : Set ℝ≥0)
    · simp only [indicator_of_mem ht]
      exact V.measurable_valueBot.mono (𝓕.mono bot_le) le_rfl
    · simp only [indicator_of_notMem ht]
      exact measurable_const
  · by_cases ht : t ∈ Ioc p.1 p.2
    · simp only [indicator_of_mem ht]
      refine (V.measurable_value p).mono (𝓕.mono ?_) le_rfl
      exact (h p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))).resolve_right
        ht.1.not_ge
    · simp only [indicator_of_notMem ht]
      exact measurable_const

section Grid

variable {E : Finset ℝ≥0} {T : ℝ≥0} {t : ℕ → ℝ≥0} {N : ℕ} (h : IsGrid E T t N)
  {V : SimpleProcess ℝ 𝓕} (hV : endpoints V ⊆ E)

include h hV

/-- On a grid that contains the endpoints of `V`, the elementary integral is a sum over the grid. -/
theorem IsGrid.simpleInt_eq (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    simpleInt V X (t n) ω
      = ∑ k ∈ Finset.range n, V (t (k + 1)) ω * (X (t (k + 1)) ω - X (t k) ω) := by
  induction n with
  | zero =>
    rw [h.zero, Finset.sum_range_zero]
    exact congrFun (SimpleProcess.integral_bot V X) ω
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← simpleInt_sub_of_forall_endpoints V X (h.mono n.le_succ)
      fun u hu ↦ h.le_or_le u (hV hu) n]
    ring

/-- On a grid that contains the endpoints of `V`, the values of `V` are predictable. -/
theorem IsGrid.stronglyMeasurable (n : ℕ) : StronglyMeasurable[𝓕 (t n)] (V (t (n + 1))) :=
  stronglyMeasurable_simple_of_forall_endpoints V
    fun u hu ↦ h.le_or_le u (hV hu) n

end Grid

/-- The elementary integral depends only on the values of the simple process at positive times. -/
theorem simpleInt_congr {V W : SimpleProcess ℝ 𝓕} (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hVW : ∀ t, 0 < t → V t ω = W t ω) (t : ℝ≥0) : simpleInt V X t ω = simpleInt W X t ω := by
  classical
  obtain ⟨s, N, h⟩ := exists_isGrid (endpoints V ∪ endpoints W) t
  have e := h.eq_of_le N le_rfl
  rw [← e, h.simpleInt_eq Finset.subset_union_left, h.simpleInt_eq Finset.subset_union_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases (zero_le (a := s (k + 1))).eq_or_lt with h0 | h0
  · have h1 : s k = 0 := le_antisymm ((h.mono k.le_succ).trans_eq h0.symm) zero_le
    rw [h1, ← h0, sub_self, mul_zero, mul_zero]
  · rw [hVW _ h0]

/-- **A bounded function of a simple process is a simple process**, if it vanishes at `0`. -/
theorem exists_simpleProcess_comp (V : SimpleProcess ℝ 𝓕) {g : ℝ → ℝ} (hg : Measurable g)
    (h0 : g 0 = 0) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    ∃ W : SimpleProcess ℝ 𝓕, ∀ t ω, W t ω = g (V t ω) := by
  classical
  obtain ⟨t, N, h⟩ := exists_isGrid (endpoints V) ((endpoints V).sup id)
  obtain ⟨U, hU, -⟩ := exists_stepProcess (𝓕 := 𝓕) t h.mono (fun i ω ↦ g (V (t (i + 1)) ω))
    (fun i ↦ hg.comp (h.stronglyMeasurable subset_rfl i).measurable)
    (fun i ↦ ⟨c, fun ω ↦ hc _⟩) N
  -- the value at time `0`
  let D : SimpleProcess ℝ 𝓕 :=
    { valueBot := fun ω ↦ g (V.valueBot ω)
      value := 0
      le_of_mem_support_value := fun p hp ↦ by simp at hp
      measurable_valueBot := hg.comp V.measurable_valueBot
      measurable_value' := fun p hp ↦ by simp at hp
      bounded_valueBot := ⟨c, fun ω ↦ hc _⟩
      bounded_value := ⟨0, fun p hp ↦ by simp at hp⟩ }
  have hD (s : ℝ≥0) (ω : Ω) : D s ω = ({⊥} : Set ℝ≥0).indicator (fun _ ↦ g (V.valueBot ω)) s := by
    rw [SimpleProcess.apply_eq]
    exact add_eq_left.2 Finsupp.sum_zero_index
  refine ⟨D + U, fun s ω ↦ ?_⟩
  rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, hD, hU]
  rcases eq_or_ne s 0 with rfl | hs0
  · have h2 : (0 : ℝ≥0) ∈ ({⊥} : Set ℝ≥0) := rfl
    rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (by simp) _, SimpleProcess.apply_eq,
      Finsupp.sum, Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (by simp) _,
      indicator_of_mem h2, indicator_of_mem h2, add_zero, add_zero]
  have hs1 : s ∉ ({⊥} : Set ℝ≥0) := hs0
  rw [indicator_of_notMem hs1, zero_add]
  rcases le_or_gt s ((endpoints V).sup id) with hs | hs
  · have h1 := Monotone.biUnion_Ico_Ioc_map_succ h.mono 0 N
    rw [h.zero, h.eq_of_le N le_rfl] at h1
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (h1.ge ⟨pos_iff_ne_zero.2 hs0, hs⟩)
    have hdj (j : ℕ) (hji : j ≠ i) : s ∉ Ioc (t j) (t (j + 1)) := fun hsj ↦
      (Monotone.pairwise_disjoint_on_Ioc_succ h.mono hji).le_bot ⟨hsj, hsi⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi.2) fun j _ hji ↦
      indicator_of_notMem (hdj j hji) _]
    rw [Order.succ_eq_add_one] at hsi
    rw [indicator_of_mem hsi, simple_eq_of_forall_endpoints V (zero_le.trans_lt hsi.1) hsi.2
      fun u hu ↦ (h.le_or_le u hu i).imp_left fun h ↦ h.trans_lt hsi.1]
  · -- behind the last endpoint `V` vanishes
    have hV : V s ω = 0 := by
      rw [SimpleProcess.apply_eq, indicator_of_notMem hs1, zero_add]
      refine Finset.sum_eq_zero fun p hp ↦ indicator_of_notMem (fun h1 ↦ ?_) _
      exact (h1.2.trans (Finset.le_sup (f := id)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))).not_gt hs
    rw [hV, h0]
    exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
      (fun h1 ↦ (h1.2.trans (h.le _)).not_gt hs) _

/-! ### Locally bounded integrands -/

/-- `H` is **locally bounded**: bounded on `(0, ρₙ]` for a localising sequence `ρₙ` of stopping
times of `𝓕`. When `𝓕` is not right-continuous this asks for more than paths which are bounded on
bounded time intervals, even for a predictable process. Take `𝓕 t` trivial for `t ≤ 1` and generated
by an unbounded random variable `ξ` for `t > 1`. The process which is `ξ` on `(1, ∞)` and `0` before
is predictable and has bounded paths. It is not locally bounded: `{ρₙ ≤ 1}` has probability `0` or
`1`, so `ρₙ > 1` almost surely for large `n`, and then `ξ` would be bounded. -/
def IsLocallyBounded (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (H : ℝ≥0 × Ω → ℝ) : Prop :=
  ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (c : ℕ → ℝ), IsLocalizingSequence 𝓕 ρ P ∧
    ∀ n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |H (t, ω)| ≤ c n

/-- A bounded integrand is locally bounded. -/
theorem isLocallyBounded_of_bounded {c : ℝ} (h : ∀ z, |H z| ≤ c) : IsLocallyBounded 𝓕 P H :=
  ⟨fun _ _ ↦ ⊤, fun _ ↦ c, isLocalizingSequence_const_top 𝓕 P, fun _ _ _ _ _ ↦ h _⟩

/-- An indicator function is locally bounded. -/
theorem isLocallyBounded_indicator_one (S : Set (ℝ≥0 × Ω)) :
    IsLocallyBounded 𝓕 P (S.indicator (1 : ℝ≥0 × Ω → ℝ)) :=
  isLocallyBounded_of_bounded (c := 1) fun z ↦ by
    simpa using norm_indicator_le_norm_self (s := S) (1 : ℝ≥0 × Ω → ℝ) z

/-- A simple process is locally bounded. -/
theorem isLocallyBounded_simpleProcess (V : SimpleProcess ℝ 𝓕) :
    IsLocallyBounded 𝓕 P (Function.uncurry ⇑V) :=
  have ⟨_, hC⟩ := V.coe_bounded
  isLocallyBounded_of_bounded fun z ↦ hC z.1 z.2

theorem IsLocallyBounded.add (hH : IsLocallyBounded 𝓕 P H) (hG : IsLocallyBounded 𝓕 P G) :
    IsLocallyBounded 𝓕 P (H + G) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hH
  obtain ⟨ρ', c', hρ', hb'⟩ := hG
  refine ⟨min ρ ρ', fun n ↦ c n + c' n, hρ.min hρ', fun n ω t ht hle ↦ ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hb n ω t ht (hle.trans (min_le_left _ _)))
    (hb' n ω t ht (hle.trans (min_le_right _ _))))

theorem IsLocallyBounded.const_mul (hH : IsLocallyBounded 𝓕 P H) (a : ℝ) :
    IsLocallyBounded 𝓕 P (a • H) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hH
  refine ⟨ρ, fun n ↦ |a| * c n, hρ, fun n ω t ht hle ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb n ω t ht hle) (abs_nonneg a)

theorem IsLocallyBounded.sub (hH : IsLocallyBounded 𝓕 P H) (hG : IsLocallyBounded 𝓕 P G) :
    IsLocallyBounded 𝓕 P (H - G) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ G]
  exact hH.add (hG.const_mul (-1))

theorem IsLocallyBounded.of_abs_le (hK : IsLocallyBounded 𝓕 P K) (h : ∀ z, |H z| ≤ |K z|) :
    IsLocallyBounded 𝓕 P H :=
  have ⟨ρ, c, hρ, hb⟩ := hK
  ⟨ρ, c, hρ, fun n ω t h0 ht ↦ (h _).trans (hb n ω t h0 ht)⟩

/-- A pointwise limit of processes below a locally bounded one is locally bounded. -/
theorem IsLocallyBounded.of_tendsto {Hn : ℕ → ℝ≥0 × Ω → ℝ} (hK : IsLocallyBounded 𝓕 P K)
    (h : ∀ n z, |Hn n z| ≤ K z) (hlim : ∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    IsLocallyBounded 𝓕 P H :=
  hK.of_abs_le fun z ↦ (le_of_tendsto' (hlim z).abs fun n ↦ h n z).trans (le_abs_self _)

theorem IsLocallyBounded.mul (hH : IsLocallyBounded 𝓕 P H) (hG : IsLocallyBounded 𝓕 P G) :
    IsLocallyBounded 𝓕 P (H * G) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hH
  obtain ⟨ρ', c', hρ', hb'⟩ := hG
  refine ⟨min ρ ρ', fun n ↦ c n * c' n, hρ.min hρ', fun n ω t ht hle ↦ ?_⟩
  rw [Pi.mul_apply, abs_mul]
  have h1 := hb n ω t ht (hle.trans (min_le_left _ _))
  exact mul_le_mul h1 (hb' n ω t ht (hle.trans (min_le_right _ _))) (abs_nonneg _)
    ((abs_nonneg _).trans h1)

/-- For a complete filtration, a process which is indistinguishable from a locally bounded one is
locally bounded. -/
theorem IsLocallyBounded.congr_ae [𝓕.IsComplete P] (hH : IsLocallyBounded 𝓕 P H)
    (h : ∀ᵐ ω ∂P, ∀ t, H (t, ω) = G (t, ω)) : IsLocallyBounded 𝓕 P G := by
  classical
  obtain ⟨ρ, c, hρ, hc⟩ := hH
  set S : Set Ω := {ω | ∀ t, H (t, ω) = G (t, ω)}ᶜ
  have hS : MeasurableSet[𝓕 0] S := Filtration.IsComplete.measurableSet_of_null (ae_iff.1 h) 0
  -- on the exceptional event stop at the time `0`
  refine ⟨fun n ↦ S.piecewise (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) (ρ n), c,
    ⟨⟨fun n ↦ (isStoppingTime_const 𝓕 0).piecewise_of_le (i := 0) (hρ.isStoppingTime n)
      (fun _ ↦ le_rfl) (fun _ ↦ zero_le) hS, ?_⟩, ?_⟩, fun n ω t h0 ht ↦ ?_⟩
  · filter_upwards [hρ.tendsto_top, h] with ω h1 h2
    simpa only [piecewise_eq_of_notMem S _ _ (not_not.2 h2)] using h1
  · filter_upwards [hρ.mono, h] with ω h1 h2
    simpa only [piecewise_eq_of_notMem S _ _ (not_not.2 h2)] using h1
  · replace ht : (t : WithTop ℝ≥0) ≤ S.piecewise (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) (ρ n) ω := ht
    by_cases hω : ω ∈ S
    · rw [piecewise_eq_of_mem S _ _ hω] at ht
      exact absurd h0 (WithTop.coe_le_coe.1 ht).not_gt
    · rw [piecewise_eq_of_notMem S _ _ hω] at ht
      rw [← not_not.1 hω t]
      exact hc n ω t h0 ht

/-- **Paths can be changed on a null set, if the filtration is complete.** Let almost all paths of
an adapted process have the property `p`, and let `c` be a path which has it. Then there is an
indistinguishable adapted process for which all paths have the property. -/
theorem exists_stronglyAdapted_forall_of_ae [𝓕.IsComplete P] {E : Type*} [TopologicalSpace E]
    {A : ℝ≥0 → Ω → E} (hA : StronglyAdapted 𝓕 A) {p : (ℝ≥0 → E) → Prop} {c : ℝ≥0 → E} (hc : p c)
    (h : ∀ᵐ ω ∂P, p (A · ω)) : ∃ A' : ℝ≥0 → Ω → E,
      StronglyAdapted 𝓕 A' ∧ (∀ ω, p (A' · ω)) ∧ ∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω := by
  classical
  set S : Set Ω := {ω | p (A · ω)}
  have hS (t : ℝ≥0) : MeasurableSet[𝓕 t] S :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 h) t).of_compl
  refine ⟨fun t ↦ S.piecewise (A t) fun _ ↦ c t, fun t ↦
    (hA t).piecewise (hS t) stronglyMeasurable_const, fun ω ↦ ?_,
    h.mono fun ω hω t ↦ (piecewise_eq_of_mem S _ _ hω).symm⟩
  by_cases hω : ω ∈ S
  · simpa only [piecewise_eq_of_mem S _ _ hω] using show p (A · ω) from hω
  · simpa only [piecewise_eq_of_notMem S _ _ hω] using hc

/-- `H` is bounded on every bounded time interval along the path `ω`. -/
def IsPathBounded (H : ℝ≥0 × Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T : ℝ≥0, ∃ c : ℝ, ∀ s ∈ Ioc 0 T, |H (s, ω)| ≤ c

theorem IsPathBounded.add {ω : Ω} (hH : IsPathBounded H ω) (hG : IsPathBounded G ω) :
    IsPathBounded (H + G) ω := fun T ↦ by
  obtain ⟨c, hc⟩ := hH T
  obtain ⟨c', hc'⟩ := hG T
  exact ⟨c + c', fun s hs ↦ (abs_add_le _ _).trans (add_le_add (hc s hs) (hc' s hs))⟩

/-- A bound for `H` along a path is one for each process that is smaller in absolute value. -/
theorem IsPathBounded.of_abs_le {ω : Ω} (hH : IsPathBounded H ω)
    (h : ∀ s, |G (s, ω)| ≤ |H (s, ω)|) : IsPathBounded G ω := fun T ↦
  (hH T).imp fun _ hc s hs ↦ (h s).trans (hc s hs)

/-- A multiple of a process bounded along a path is bounded along it. -/
theorem IsPathBounded.const_smul {ω : Ω} (hH : IsPathBounded H ω) (a : ℝ) :
    IsPathBounded (a • H) ω := fun T ↦ (hH T).imp' (fun c ↦ |a| * c) fun c hc s hs ↦ by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hc s hs) (abs_nonneg a)

/-- A locally bounded integrand is bounded on bounded time intervals along almost every path. -/
theorem IsLocallyBounded.ae_isPathBounded (hH : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, IsPathBounded H ω := by
  obtain ⟨ρ, c, hρ, hb⟩ := hH
  filter_upwards [hρ.tendsto_top] with ω hω T
  obtain ⟨n, hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
  exact ⟨c n, fun s hs ↦ hb n ω s hs.1 ((WithTop.coe_le_coe.2 hs.2).trans hn.le)⟩

/-! ### The running supremum -/

/-- `sup_{t ≤ T} |Y t ω|`. -/
noncomputable def supUpTo (T : ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : Iic T, ‖Y t ω‖ₑ

theorem enorm_le_supUpTo (Y : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ‖Y t ω‖ₑ ≤ supUpTo T Y ω :=
  le_iSup (fun t : Iic T ↦ ‖Y t ω‖ₑ) ⟨t, ht⟩

theorem supUpTo_le_iff {a : ℝ≥0∞} : supUpTo T Y ω ≤ a ↔ ∀ t ≤ T, ‖Y t ω‖ₑ ≤ a := by
  simp [supUpTo, iSup_le_iff]

theorem supUpTo_mono (h : S ≤ T) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : supUpTo S Y ω ≤ supUpTo T Y ω :=
  supUpTo_le_iff.2 fun _ ht ↦ enorm_le_supUpTo Y (ht.trans h) ω

theorem supUpTo_add_le (T : ℝ≥0) (Y Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    supUpTo T (Y + Z) ω ≤ supUpTo T Y ω + supUpTo T Z ω :=
  supUpTo_le_iff.2 fun _ ht ↦ (eNorm_add_le _ _).trans
    (add_le_add (enorm_le_supUpTo Y ht ω) (enorm_le_supUpTo Z ht ω))

theorem supUpTo_sub_comm (T : ℝ≥0) (Y Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    supUpTo T (Y - Z) ω = supUpTo T (Z - Y) ω := by
  simp only [supUpTo, Pi.sub_apply, eNorm_sub_rev]

theorem supUpTo_smul (a : ℝ) (T : ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    supUpTo T (a • Y) ω = ‖a‖ₑ * supUpTo T Y ω := by
  simp only [supUpTo, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]

theorem supUpTo_stoppedProcess_le (T : ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    supUpTo T (stoppedProcess Y τ) ω ≤ supUpTo T Y ω :=
  supUpTo_le_iff.2 fun t ht ↦ enorm_le_supUpTo Y (WithTop.coe_le_coe.1
    ((coe_untopA_min t (τ ω)).trans_le ((min_le_left _ _).trans (WithTop.coe_le_coe.2 ht)))) ω

/-- The running supremum of an adapted right-continuous process is adapted. -/
theorem measurable_supUpTo (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsRightContinuous (Y · ω))
    (T : ℝ≥0) : Measurable[𝓕 T] (supUpTo T Y) := by
  have e : supUpTo T Y = ⨆ t : ℝ≥0, fun ω ↦ ‖Y (min t T) ω‖ₑ := by
    funext ω
    rw [iSup_apply]
    refine le_antisymm (supUpTo_le_iff.2 fun t ht ↦ ?_)
      (iSup_le fun t ↦ enorm_le_supUpTo Y (min_le_right t T) ω)
    exact le_iSup_of_le t (by rw [min_eq_left ht])
  rw [e]
  let : MeasurableSpace Ω := 𝓕 T
  refine measurable_iSup_of_rightContinuous (f := fun (t : ℝ≥0) ω ↦ ‖Y (min t T) ω‖ₑ)
    (fun ω ↦ ?_) fun t ↦ ?_
  · exact ((hc ω).comp_of_monotone_of_continuous (fun a b h ↦ min_le_min h le_rfl)
      (continuous_id.min continuous_const)).continuous_comp continuous_eNorm
  · exact ((ha (min t T)).mono (𝓕.mono (min_le_right t T))).measurable.eNorm

/-- A càdlàg path is bounded on bounded time intervals. -/
theorem supUpTo_lt_top (hc : IsCadlag (Y · ω)) (T : ℝ≥0) : supUpTo T Y ω < ∞ := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  refine (supUpTo_le_iff.2 fun t ht ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _ ⟨t, ⟨zero_le, ht⟩, rfl⟩)

/-- For a right-continuous path the supremum up to `T` is seen on `T` and any dense sequence. -/
theorem lt_supUpTo_iff {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hY : IsRightContinuous (Y · ω)) {T : ℝ≥0}
    {r : ℝ≥0∞} {d : ℕ → ℝ≥0} (hd : DenseRange d) :
    r < supUpTo T Y ω ↔ r < ‖Y T ω‖ₑ ∨ ∃ n, d n ≤ T ∧ r < ‖Y (d n) ω‖ₑ := by
  rw [supUpTo, lt_iSup_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, hr⟩
    rcases (mem_Iic.1 ht).eq_or_lt with rfl | htT
    · exact .inl hr
    have h1 : ∀ᶠ s in 𝓝[>] t, r < ‖Y s ω‖ₑ :=
      (hY t).eNorm.eventually (lt_mem_nhds hr)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset htT).1 h1
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd.exists_between hu.1
    exact .inr ⟨n, (hn.2.trans_le hu.2).le, hsub hn⟩
  · rintro (h | ⟨n, hn, h⟩)
    · exact ⟨⟨T, mem_Iic.2 le_rfl⟩, h⟩
    · exact ⟨⟨d n, hn⟩, h⟩

/-- For a right-continuous process, a bound for the probability that `|Y|` exceeds `r` on a finite
set of times in `[0, T]`, uniform in the set, bounds the probability that the supremum up to `T`
exceeds `r`. -/
theorem measure_lt_supUpTo_le {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ ω, IsRightContinuous (Y · ω)) {T : ℝ≥0}
    {r C : ℝ≥0∞} (h : ∀ D : Finset ℝ≥0, P {ω | ∃ s ∈ D, s ≤ T ∧ r < ‖Y s ω‖ₑ} ≤ C) :
    P {ω | r < supUpTo T Y ω} ≤ C := by
  classical
  set D : ℕ → Finset ℝ≥0 := fun n ↦
    insert T ((Finset.range n).image (TopologicalSpace.denseSeq ℝ≥0)) with hD
  set A : ℕ → Set Ω := fun n ↦ {ω | ∃ s ∈ D n, s ≤ T ∧ r < ‖Y s ω‖ₑ} with hA
  have hAm : Monotone A := by
    rintro m n hmn ω ⟨s, hs, h⟩
    refine ⟨s, ?_, h⟩
    simp only [hD, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hs ⊢
    exact hs.imp_right fun ⟨k, hk, e⟩ ↦ ⟨k, hk.trans_le hmn, e⟩
  have hU : {ω | r < supUpTo T Y ω} ⊆ ⋃ n, A n := by
    intro ω hω
    rcases (lt_supUpTo_iff (hY ω)
      (TopologicalSpace.denseRange_denseSeq ℝ≥0)).1 hω with h | ⟨n, hn, h⟩
    · exact mem_iUnion.2 ⟨0, T, by simp [hD], le_rfl, h⟩
    · refine mem_iUnion.2 ⟨n + 1, _, ?_, hn, h⟩
      simp only [hD, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      exact .inr ⟨n, n.lt_succ_self, rfl⟩
  calc P {ω | r < supUpTo T Y ω} ≤ P (⋃ n, A n) := measure_mono hU
    _ = ⨆ n, P (A n) := hAm.measure_iUnion
    _ ≤ C := iSup_le fun n ↦ h (D n)

/-! ### Uniform convergence on bounded intervals in probability -/

/-- Uniform convergence on bounded time intervals in probability. -/
def TendstoUcp {ι : Type*} (P : Measure Ω) (Yn : ι → ℝ≥0 → Ω → ℝ) (l : Filter ι)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε →
    Tendsto (fun i ↦ P {ω | ε ≤ supUpTo T (Yn i - Y) ω}) l (𝓝 0)

variable {ι : Type*} {l : Filter ι} {Yn Zn : ι → ℝ≥0 → Ω → ℝ}

theorem measure_le_add_supUpTo_le (T : ℝ≥0) (Y Z : ℝ≥0 → Ω → ℝ) (ε : ℝ≥0∞) :
    P {ω | ε ≤ supUpTo T (Y + Z) ω}
      ≤ P {ω | ε / 2 ≤ supUpTo T Y ω} + P {ω | ε / 2 ≤ supUpTo T Z ω} := by
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra h
  rw [mem_union, not_or] at h
  have h1 := ENNReal.add_lt_add (not_le.1 h.1) (not_le.1 h.2)
  rw [ENNReal.add_halves] at h1
  exact absurd ((show ε ≤ _ from hω).trans (supUpTo_add_le T Y Z ω)) (not_le.2 h1)

theorem tendstoUcp_of_eventually_le
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in l, P {ω | ε ≤ supUpTo T (Yn i - Y) ω} ≤ ε) :
    TendstoUcp P Yn l Y := by
  intro T ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  filter_upwards [h T (min ε δ) (lt_min hε hδ)] with i hi
  exact (measure_mono fun ω hω ↦ (min_le_left ε δ).trans hω).trans (hi.trans (min_le_right _ _))

theorem TendstoUcp.eventually_le (h : TendstoUcp P Yn l Y) (T : ℝ≥0) {ε δ : ℝ≥0∞} (hε : 0 < ε)
    (hδ : 0 < δ) : ∀ᶠ i in l, P {ω | ε ≤ supUpTo T (Yn i - Y) ω} ≤ δ :=
  ENNReal.tendsto_nhds_zero.1 (h T ε hε) δ hδ

/-- A sum of limits is a limit of sums. -/
theorem TendstoUcp.add (h : TendstoUcp P Yn l Y) (h' : TendstoUcp P Zn l Z) :
    TendstoUcp P (fun i ↦ Yn i + Zn i) l (Y + Z) := by
  intro T ε hε
  have h1 := (h T (ε / 2) (ENNReal.half_pos hε.ne')).add (h' T (ε / 2) (ENNReal.half_pos hε.ne'))
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun i ↦ ?_
  have e : Yn i + Zn i - (Y + Z) = (Yn i - Y) + (Zn i - Z) := by abel
  simp only [e]
  exact measure_le_add_supUpTo_le T _ _ ε

theorem TendstoUcp.of_le (h : TendstoUcp P Yn l Y)
    (hle : ∀ T i, ∀ᵐ ω ∂P, supUpTo T (Zn i - Z) ω ≤ supUpTo T (Yn i - Y) ω) :
    TendstoUcp P Zn l Z := fun T ε hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T ε hε) (fun _ ↦ zero_le)
    fun i ↦ measure_mono_ae ((hle T i).mono fun _ h1 h2 ↦ le_trans (show ε ≤ _ from h2) h1)

theorem TendstoUcp.congr (h : TendstoUcp P Yn l Y) (hn : ∀ i, ∀ᵐ ω ∂P, ∀ t, Yn i t ω = Zn i t ω)
    (h0 : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) : TendstoUcp P Zn l Z :=
  h.of_le fun T i ↦ by
    filter_upwards [hn i, h0] with ω h1 h2
    exact (supUpTo_le_iff.2 fun t ht ↦ by
      have := enorm_le_supUpTo (Yn i - Y) ht ω
      simpa only [Pi.sub_apply, h1 t, h2 t] using this)

/-- Processes which agree with `Yn i` on each `[0, T]` from some index on have the same limit. -/
theorem TendstoUcp.congr_of_eventually (h : TendstoUcp P Yn l Y)
    (he : ∀ T, ∀ᶠ i in l, ∀ t ≤ T, ∀ ω, Yn i t ω = Zn i t ω) : TendstoUcp P Zn l Y := by
  refine fun T ε hε ↦ (h T ε hε).congr' ?_
  filter_upwards [he T] with i hi
  have e (ω : Ω) : supUpTo T (Yn i - Y) ω = supUpTo T (Zn i - Y) ω :=
    iSup_congr fun t ↦ by rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hi t t.2]
  simp only [e]

theorem TendstoUcp.comp (h : TendstoUcp P Yn l Y) {κ : Type*} {l' : Filter κ} {φ : κ → ι}
    (hφ : Tendsto φ l' l) : TendstoUcp P (fun k ↦ Yn (φ k)) l' Y :=
  fun T ε hε ↦ (h T ε hε).comp hφ

theorem TendstoUcp.const_smul (h : TendstoUcp P Yn l Y) (a : ℝ) :
    TendstoUcp P (fun i ↦ a • Yn i) l (a • Y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · intro T ε hε
    have e (i : ι) : {ω | ε ≤ supUpTo T ((0 : ℝ) • Yn i - (0 : ℝ) • Y) ω} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ hε.not_ge (le_trans hω ?_)
      rw [zero_smul, zero_smul, sub_zero]
      exact supUpTo_le_iff.2 fun t _ ↦ by simp
    simp only [e, measure_empty]
    exact tendsto_const_nhds
  · intro T ε hε
    have ha' : ‖a‖ₑ ≠ 0 := eNorm_ne_zero.2 ha
    refine (h T (ε / ‖a‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top)).congr fun i ↦ ?_
    congr 1
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, ← smul_sub, supUpTo_smul,
      ENNReal.div_le_iff' ha' eNorm_ne_top]

theorem tendstoUcp_const {ι : Type*} {l : Filter ι} (Y : ℝ≥0 → Ω → ℝ) :
    TendstoUcp P (fun _ ↦ Y) l Y := fun T ε hε ↦ by
  have e : {ω | ε ≤ supUpTo T (Y - Y) ω} = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω ↦ hε.not_ge (le_trans hω ?_)
    rw [sub_self]
    exact supUpTo_le_iff.2 fun t _ ↦ by simp
  simp only [e, measure_empty]
  exact tendsto_const_nhds

/-- Stopping keeps uniform convergence on bounded intervals in probability. -/
theorem TendstoUcp.stoppedProcess {ι : Type*} {l : Filter ι} {Yn : ι → ℝ≥0 → Ω → ℝ}
    (h : TendstoUcp P Yn l Y) (τ : Ω → WithTop ℝ≥0) :
    TendstoUcp P (fun i ↦ MeasureTheory.stoppedProcess (Yn i) τ) l
      (MeasureTheory.stoppedProcess Y τ) :=
  h.of_le fun T i ↦ .of_forall fun ω ↦ supUpTo_stoppedProcess_le T (Yn i - Y) τ ω

/-- **A limit uniform on bounded intervals in probability is unique.** -/
theorem TendstoUcp.ae_eq [l.NeBot] (h : TendstoUcp P Yn l Y) (h' : TendstoUcp P Yn l Z) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  have key (n : ℕ) : ∀ᵐ ω ∂P, supUpTo n (Y - Z) ω < (n + 1 : ℝ≥0∞)⁻¹ := by
    have h0 : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
    have h1 := (h n _ (ENNReal.half_pos h0.ne')).add (h' n _ (ENNReal.half_pos h0.ne'))
    rw [add_zero] at h1
    have h2 : P {ω | (n + 1 : ℝ≥0∞)⁻¹ ≤ supUpTo n (Y - Z) ω} = 0 := by
      refine le_antisymm (ge_of_tendsto' h1 fun i ↦ ?_) zero_le
      have e : Y - Z = (Y - Yn i) + (Yn i - Z) := by abel
      rw [e]
      refine (measure_le_add_supUpTo_le _ _ _ _).trans_eq ?_
      simp only [supUpTo_sub_comm _ Y (Yn i)]
    refine (measure_eq_zero_iff_ae_notMem.1 h2).mono fun ω hω ↦ not_le.1 hω
  filter_upwards [ae_all_iff.2 key] with ω hω t
  refine sub_eq_zero.1 (eNorm_eq_zero.1 (le_antisymm (le_of_forall_gt fun ε hε ↦ ?_) zero_le))
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  obtain ⟨m, hm⟩ := exists_nat_ge t
  have h1 := enorm_le_supUpTo (Y - Z) (hm.trans (Nat.cast_le.2 (le_max_right n m))) ω
  refine (h1.trans_lt (hω (max n m))).trans_le (le_trans (ENNReal.inv_le_inv.2 ?_) hn.le)
  exact_mod_cast (le_max_left n m).trans (Nat.le_succ _)

/-- Along a subsequence, convergence in probability uniform on bounded intervals is almost sure
convergence uniform on bounded intervals. -/
theorem TendstoUcp.exists_subseq {Yn : ℕ → ℝ≥0 → Ω → ℝ} (h : TendstoUcp P Yn atTop Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, Tendsto (fun k ↦ supUpTo T (Yn (φ k) - Y) ω) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h1⟩ := exists_subseq_ae_tendsto_zero (P := P)
    (f := fun (N : ℕ) n ↦ supUpTo (N : ℝ≥0) (Yn n - Y)) fun N ↦ h N
  refine ⟨φ, hφ, h1.mono fun ω hω T ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge T
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω N) (fun _ ↦ zero_le)
    fun k ↦ supUpTo_mono hN _ ω

theorem tendsto_of_supUpTo {κ : Type*} {l : Filter κ} {Yn : κ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (ht : t ≤ T) (h : Tendsto (fun k ↦ supUpTo T (Yn k - Y) ω) l (𝓝 0)) :
    Tendsto (fun k ↦ Yn k t ω) l (𝓝 (Y t ω)) := by
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun _ ↦ zero_le) fun k ↦ ?_)
  change edist (Yn k t ω) (Y t ω) ≤ _
  rw [eDist_eq_eNorm_sub]
  exact enorm_le_supUpTo (Yn k - Y) ht ω

/-- A sequence which converges uniformly on bounded intervals in probability has a subsequence which
converges almost surely, for all times at once. -/
theorem TendstoUcp.exists_subseq_ae_tendsto {Yn : ℕ → ℝ≥0 → Ω → ℝ} (h : TendstoUcp P Yn atTop Y) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k ↦ Yn (φ k) t ω) atTop (𝓝 (Y t ω)) :=
  have ⟨φ, hφ, h1⟩ := h.exists_subseq
  ⟨φ, hφ.tendsto_atTop, h1.mono fun _ h2 t ↦ tendsto_of_supUpTo le_rfl (h2 t)⟩

/-- Countably many sequences which converge uniformly on bounded intervals in probability converge
almost surely, for all times at once, along one common subsequence. -/
theorem exists_subseq_ae_tendsto_of_tendstoUcp {κ : Type*} [Countable κ]
    {Yn : κ → ℕ → ℝ≥0 → Ω → ℝ} {Y : κ → ℝ≥0 → Ω → ℝ}
    (h : ∀ k, TendstoUcp P (Yn k) atTop (Y k)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ k t, Tendsto (fun m ↦ Yn k (φ m) t ω) atTop (𝓝 (Y k t ω)) := by
  obtain ⟨φ, hφ, h1⟩ := exists_subseq_ae_tendsto_zero (P := P)
    (f := fun (p : κ × ℕ) n ↦ supUpTo (p.2 : ℝ≥0) (Yn p.1 n - Y p.1)) fun p ↦ h p.1 p.2
  refine ⟨φ, hφ, h1.mono fun ω hω k t ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  exact tendsto_of_supUpTo hN (hω (k, N))

/-- A limit uniform on bounded intervals in probability agrees with an almost sure pointwise
limit. -/
theorem TendstoUcp.ae_eq_of_tendsto {Yn : ℕ → ℝ≥0 → Ω → ℝ} (h : TendstoUcp P Yn atTop Y)
    (h' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 (Z t ω))) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  obtain ⟨φ, hφ, h1⟩ := h.exists_subseq
  filter_upwards [h1, h'] with ω h1 h2 t
  exact tendsto_nhds_unique (tendsto_of_supUpTo le_rfl (h1 t)) ((h2 t).comp hφ.tendsto_atTop)

/-- A limit of càdlàg paths, uniform on bounded intervals, is càdlàg. -/
theorem isCadlag_of_tendstoUniformlyOn {κ : Type*} {l : Filter κ} [l.NeBot] {f : ℝ≥0 → ℝ}
    {F : κ → ℝ≥0 → ℝ} (hF : ∀ n, IsCadlag (F n)) (h : ∀ T, TendstoUniformlyOn F f l (Iic T)) :
    IsCadlag f where
  isRightContinuous x := by
    rw [continuousWithinAt_Ioi_iff_Ici]
    refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Ici
      fun u hu ↦ ?_
    obtain ⟨n, hn⟩ := (h (x + 1) u hu).exists
    exact ⟨Iic (x + 1), mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one x)), F n,
      continuousWithinAt_Ioi_iff_Ici.1 ((hF n).isRightContinuous x), hn⟩
  tendsto_nhdsLT x := by
    rcases eq_or_neBot (𝓝[<] x) with hx | hx
    · exact ⟨0, by rw [hx]; exact tendsto_bot⟩
    refine cauchy_map_iff_exists_tendsto.1 (cauchy_iff'.2 ⟨inferInstance, fun s hs ↦ ?_⟩)
    obtain ⟨u, hu, hsymm, hus⟩ := comp_comp_symm_mem_uniformity_sets hs
    obtain ⟨n, hn⟩ := (h x u hu).exists
    obtain ⟨-, hc⟩ := cauchy_iff'.1 (cauchy_map_iff_exists_tendsto.2 ((hF n).tendsto_nhdsLT x))
    obtain ⟨t, ht, htu⟩ := hc u hu
    refine ⟨f '' (F n ⁻¹' t ∩ Iio x), image_mem_map (inter_mem ht self_mem_nhdsWithin), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hus (SetRel.prodMk_mem_comp (SetRel.prodMk_mem_comp (hn a ha.2.le)
      (htu _ ha.1 _ hb.1)) (SetRel.symm _ (hn b hb.2.le)))

theorem tendstoUniformlyOn_of_supUpTo {κ : Type*} {l : Filter κ} {Yn : κ → ℝ≥0 → Ω → ℝ}
    (h : Tendsto (fun k ↦ supUpTo T (Yn k - Y) ω) l (𝓝 0)) :
    TendstoUniformlyOn (fun k t ↦ Yn k t ω) (Y · ω) l (Iic T) := by
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [h.eventually (eventually_lt_nhds hε)] with k hk t ht
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact (enorm_le_supUpTo (Yn k - Y) ht ω).trans_lt hk

/-- **Completeness.** Adapted càdlàg processes which form a Cauchy sequence uniformly on bounded
intervals in probability converge to an adapted càdlàg process, if the filtration is complete. -/
theorem exists_tendstoUcp_of_cauchy [𝓕.IsComplete P] {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (ha : ∀ n, StronglyAdapted 𝓕 (Yn n)) (hc : ∀ n ω, IsCadlag (Yn n · ω))
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      P {ω | ε ≤ supUpTo T (Yn m - Yn n) ω} ≤ ε) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      TendstoUcp P Yn atTop Y := by
  have h2 (k : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by simp) k
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_eventually' fun k : ℕ ↦ (h k _ (h2 k)).imp
    fun N hN (K : ℕ) (hK : K ≥ N) m (hm : m ≥ K) n (hn : n ≥ K) ↦
      hN m (hK.trans hm) n (hK.trans hn)
  set f : ℕ → Ω → ℝ≥0∞ := fun k ↦ supUpTo k (Yn (φ (k + 1)) - Yn (φ k)) with hf
  have hE (k : ℕ) : P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ f k ω} ≤ 2⁻¹ ^ k :=
    hP k _ (hφ.monotone k.le_succ) _ le_rfl
  set G : Set Ω := {ω | ∀ᶠ k in atTop, f k ω < 2⁻¹ ^ k} with hG
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_eventually_lt_two_inv_pow hE
  have hG0 (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h : MeasurableSet[𝓕 t] Gᶜ :=
      Filtration.IsComplete.measurableSet_of_null (ae_iff.1 hGae) t
    simpa using h.compl
  -- the increments along the subsequence are geometrically small
  have hstep {ω : Ω} {k : ℕ} (hk : ∀ j, f (k + j) ω < 2⁻¹ ^ (k + j)) {t : ℝ≥0} (ht : t ≤ k)
      (j : ℕ) : edist (Yn (φ (k + j)) t ω) (Yn (φ (k + (j + 1))) t ω) ≤ 2⁻¹ ^ k / 2 ^ j := by
    rw [edist_comm, eDist_eq_eNorm_sub, div_eq_mul_inv, ENNReal.inv_pow, ← pow_add]
    refine le_trans ?_ (hk j).le
    exact enorm_le_supUpTo (Yn (φ (k + j + 1)) - Yn (φ (k + j)))
      (ht.trans (Nat.cast_le.2 (Nat.le_add_right k j))) ω
  have hconv {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) : ∃ x, Tendsto (fun k ↦ Yn (φ k) t ω) atTop (𝓝 x) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hω
    obtain ⟨m, hm⟩ := exists_nat_ge t
    have h1 := cauchySeq_of_edist_le_geometric_two (2⁻¹ ^ max K m)
      (ENNReal.pow_ne_top (by simp)) (hstep (ω := ω) (k := max K m)
        (fun j ↦ hK _ ((le_max_left _ _).trans (Nat.le_add_right _ _)))
        (hm.trans (Nat.cast_le.2 (le_max_right _ _))))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h1
    refine ⟨x, (tendsto_add_atTop_iff_nat (max K m)).1 (hx.congr fun j ↦ ?_)⟩
    rw [add_comm]
  classical
  choose! y hy using fun ω (hω : ω ∈ G) ↦ hconv hω
  set Y : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ y ω t with hY
  have hYlim {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
      Tendsto (fun k ↦ Yn (φ k) t ω) atTop (𝓝 (Y t ω)) := by
    simp only [hY, indicator_of_mem hω]
    exact hy ω hω t
  have hbd {ω : Ω} (hω : ω ∈ G) {k : ℕ} (hk : ∀ j, f (k + j) ω < 2⁻¹ ^ (k + j)) {T : ℝ≥0}
      (hT : T ≤ k) : supUpTo T (Yn (φ k) - Y) ω ≤ 2 * 2⁻¹ ^ k := by
    refine supUpTo_le_iff.2 fun t ht ↦ ?_
    have h1 := edist_le_of_edist_le_geometric_two_of_tendsto₀ (2⁻¹ ^ k)
      (hstep hk (ht.trans hT)) (a := Y t ω) ?_
    · rwa [eDist_eq_eNorm_sub] at h1
    · refine (((tendsto_add_atTop_iff_nat k).2 (hYlim hω t))).congr fun j ↦ ?_
      rw [add_comm]
  refine ⟨Y, fun t ↦ ?_, fun ω ↦ ?_, tendstoUcp_of_eventually_le fun T ε hε ↦ ?_⟩
  · refine @stronglyMeasurable_of_tendsto _ _ _ (𝓕 t) _ _ atTop _ _
      (fun k ↦ G.indicator (Yn (φ k) t)) _ (fun k ↦ (ha _ t).indicator (hG0 t)) ?_
    refine tendsto_pi_nhds.2 fun ω ↦ ?_
    by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using hYlim hω t
    · simp only [hY, indicator_of_notMem hω]
      exact tendsto_const_nhds
  · by_cases hω : ω ∈ G
    · refine isCadlag_of_tendstoUniformlyOn (l := atTop) (fun k ↦ hc (φ k) ω)
        fun T ↦ tendstoUniformlyOn_of_supUpTo ?_
      obtain ⟨K, hK⟩ := eventually_atTop.1 hω
      obtain ⟨m, hm⟩ := exists_nat_ge T
      have h0 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) (.inr (by simp))
      rw [mul_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_ge_atTop K, eventually_ge_atTop m] with k hk hmk
      exact hbd hω (fun j ↦ hK _ (hk.trans (Nat.le_add_right _ _)))
        (hm.trans (Nat.cast_le.2 hmk))
    · simp only [hY, indicator_of_notMem hω]
      exact .const
  · have hε2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := h T (ε / 2) hε2
    obtain ⟨m, hm⟩ := exists_nat_ge T
    have h0 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) (.inr (by simp))
    rw [mul_zero] at h0
    obtain ⟨k, hk, hkN, hkm⟩ := ((h0.eventually (eventually_lt_nhds hε2)).and
      ((eventually_ge_atTop N).and (eventually_ge_atTop m))).exists
    have htail : P {ω | ε / 2 ≤ supUpTo T (Yn (φ k) - Y) ω} ≤ ε / 2 := by
      have hsub : {ω | ε / 2 ≤ supUpTo T (Yn (φ k) - Y) ω}
          ⊆ Gᶜ ∪ ⋃ j, {ω | (2⁻¹ : ℝ≥0∞) ^ (k + j) ≤ f (k + j) ω} := by
        intro ω hω
        by_contra hcon
        simp only [mem_union, mem_compl_iff, mem_iUnion, not_or, not_not, not_exists,
          mem_ofPred_eq, not_le] at hcon
        exact absurd ((show ε / 2 ≤ _ from hω).trans
          (hbd hcon.1 hcon.2 (hm.trans (Nat.cast_le.2 hkm)))) (not_le.2 hk)
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [show P Gᶜ = 0 from ae_iff.1 hGae, zero_add]
      refine (measure_iUnion_le _).trans ((tsum_le_tsum fun j ↦ hE (k + j)).trans ?_)
      simp only [pow_add]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
      exact hk.le
    filter_upwards [eventually_ge_atTop N] with n hn
    have e : Yn n - Y = (Yn n - Yn (φ k)) + (Yn (φ k) - Y) := by abel
    rw [e]
    refine (measure_le_add_supUpTo_le T _ _ ε).trans ((add_le_add
      (hN n hn (φ k) (hkN.trans (hφ.id_le k))) htail).trans_eq (ENNReal.add_halves ε))

/-- Uniform convergence on bounded time intervals in probability, in terms of the absolute value:
the probability that `|Yₙ - Y|` reaches `ε` at some time in `[0, T]` tends to `0`. -/
theorem tendstoUcp_iff_forall_exists_le {ι : Type*} {l : Filter ι} {Yn : ι → ℝ≥0 → Ω → ℝ} :
    TendstoUcp P Yn l Y ↔ ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P {ω | ∃ t ≤ T, ε ≤ |Yn i t ω - Y t ω|}) l (𝓝 0) := by
  refine ⟨fun h T ε hε ↦ ?_, fun h T ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h T (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)) (fun _ ↦ zero_le)
      fun i ↦ measure_mono ?_
    rintro ω ⟨t, ht, hω⟩
    refine le_trans ?_ (enorm_le_supUpTo (Yn i - Y) ht ω)
    rw [Pi.sub_apply, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hω
  · obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hδ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T δ hδ0)
      (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
    obtain ⟨⟨t, ht⟩, hlt⟩ := lt_iSup_iff.1 (hδε.trans_le (show ε ≤ supUpTo T (Yn i - Y) ω from hω))
    refine ⟨t, ht, ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le

end MathFinLib
