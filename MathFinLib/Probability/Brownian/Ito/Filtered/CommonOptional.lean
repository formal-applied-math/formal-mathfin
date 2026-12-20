/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoTime
import MathFinLib.Probability.Analysis.DominatedConvergence
import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictableProcess
import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableModification

/-!
# Optional times and stopped Itô integrals on the common filtration

A process with almost surely continuous paths can be localized using infima of
rational dates. For these times the strict tests `{σ < r} ∈ ℱ r` follow from
adaptedness without completing the filtration. We identify the integrand
of the continuous Itô integral stopped at a bounded optional time. Dyadic stopping
times approximate it from above. Dominated convergence gives the limit in `L²`
on the predictable space, while continuous paths identify the stopped value.
Its integrability and zero mean follow from the representation. Rational-grid
exit times give examples on filtrations without a completeness assumption.

## Main definitions

* `dyadicUpper`
* `ratTimes`
* `exitTime`

## Main results

* `exists_integrand_optional` identifies the stopped kernel on the original filtration.
* `itoContinuousMod_optional` gives integrability and zero mean.
* `exists_bounded_integral` obtains bounded terminal integrals with norms above any
  nonnegative threshold below the full norm.
* `le_of_le_exitTime`
* `exitTime_eq_of_lt`
* `eventually_exitTime_eq`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonOptional

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonProcessGeneral
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonStopping
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- Optional times: `{σ < r} ∈ ℱ r` for every `r`. -/
def IsOptional (ℱ : Filtration ℝ≥0 mΩ) (σ : Ω → ℝ≥0) : Prop :=
  ∀ r : ℝ≥0, MeasurableSet[ℱ r] {ω | σ ω < r}

/-! ### Dyadic approximation from above -/

/-- Dyadic approximation from above of a random time, capped at `T`. -/
def dyadicUpper (T : ℝ≥0) (k : ℕ) (σ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min T (((⌊(2 : ℝ≥0) ^ k * σ ω⌋₊ : ℝ≥0) + 1) / 2 ^ k)

omit mΩ in
lemma dyadicUpper_le (T : ℝ≥0) (k : ℕ) (σ : Ω → ℝ≥0) (ω : Ω) : dyadicUpper T k σ ω ≤ T :=
  min_le_left _ _

lemma lt_dyadic (k : ℕ) (x : ℝ≥0) : x < ((⌊(2 : ℝ≥0) ^ k * x⌋₊ : ℝ≥0) + 1) / 2 ^ k := by
  have h2 : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
  rw [lt_div_iff₀ h2, mul_comm]
  exact Nat.lt_floor_add_one _

lemma dyadic_le (k : ℕ) (x : ℝ≥0) :
    ((⌊(2 : ℝ≥0) ^ k * x⌋₊ : ℝ≥0) + 1) / 2 ^ k ≤ x + 1 / 2 ^ k := by
  have h2 : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
  rw [div_le_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne', mul_comm x]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

lemma isStop_dyadicUpper {σ : Ω → ℝ≥0} (hσ : IsOptional ℱ σ) (T : ℝ≥0) (k : ℕ) :
    IsStop ℱ (dyadicUpper T k σ) := by
  intro r
  by_cases hTr : T ≤ r
  · have : {ω | dyadicUpper T k σ ω ≤ r} = Set.univ :=
      Set.eq_univ_of_forall fun ω => (dyadicUpper_le T k σ ω).trans hTr
    rw [this]; exact MeasurableSet.univ
  · replace hTr : r < T := not_le.mp hTr
    have h2 : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
    set rk : ℝ≥0 := (⌊r * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k with hrk
    have hrkr : rk ≤ r := by
      rw [hrk, div_le_iff₀ h2]; exact Nat.floor_le (by positivity)
    have hset : {ω | dyadicUpper T k σ ω ≤ r} = {ω | σ ω < rk} := by
      ext ω
      simp only [Set.mem_ofPred_eq, dyadicUpper, min_le_iff, not_le.mpr hTr, false_or]
      rw [div_le_iff₀ h2, hrk, lt_div_iff₀ h2]
      constructor
      · intro h
        have h' : ⌊(2 : ℝ≥0) ^ k * σ ω⌋₊ + 1 ≤ ⌊r * 2 ^ k⌋₊ := by
          rw [Nat.le_floor_iff (by positivity)]; exact_mod_cast h
        have h'' : ⌊(2 : ℝ≥0) ^ k * σ ω⌋₊ < ⌊r * 2 ^ k⌋₊ := Nat.lt_of_lt_of_le (Nat.lt_succ_self
              _) h'
        rw [Nat.floor_lt (by positivity)] at h''
        rw [mul_comm (σ ω)]; exact h''
      · intro h
        have h' : ⌊(2 : ℝ≥0) ^ k * σ ω⌋₊ < ⌊r * 2 ^ k⌋₊ := by
          rw [Nat.floor_lt (by positivity), mul_comm ((2 : ℝ≥0) ^ k)]; exact h
        have h'' : ((⌊(2 : ℝ≥0) ^ k * σ ω⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (⌊r * 2 ^ k⌋₊ : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt h'
        calc ((⌊(2 : ℝ≥0) ^ k * σ ω⌋₊ : ℝ≥0) + 1) = ((⌊(2 : ℝ≥0) ^ k * σ ω⌋₊ + 1 : ℕ) : ℝ≥0) := by
              push_cast; rfl
          _ ≤ (⌊r * 2 ^ k⌋₊ : ℝ≥0) := h''
          _ ≤ r * 2 ^ k := Nat.floor_le (by positivity)
    rw [hset]
    exact ℱ.mono hrkr _ (hσ rk)

omit mΩ in
lemma tendsto_dyadicUpper {T : ℝ≥0} {σ : Ω → ℝ≥0} (hσT : ∀ ω, σ ω ≤ T) (ω : Ω) :
    Tendsto (fun k ↦ dyadicUpper T k σ ω) atTop (𝓝 (σ ω)) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ≥0) / 2 ^ k) atTop (𝓝 0) :=
    (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)).congr
      fun k => one_div_pow (2 : ℝ≥0) k
  have hup : Tendsto (fun k : ℕ ↦ σ ω + 1 / 2 ^ k) atTop (𝓝 (σ ω)) := by
    simpa using (tendsto_const_nhds (x := σ ω)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_)
    (fun k => ?_)
  · exact le_min (hσT ω) (lt_dyadic k (σ ω)).le
  · exact (min_le_right _ _).trans (dyadic_le k (σ ω))

/-! ### The Itô integral at an optional time -/

/-- **The integrand of an optionally stopped Itô integral.** On the original
filtration, the integral up to `σ` is the integral of the kernel restricted to
the stochastic interval ending at `σ`. The time only has to satisfy the strict
inequality test for optional times. -/
theorem exists_integrand_optional (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω) {T : ℝ≥0}
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) {σ : Ω → ℝ≥0}
    (hσ : IsOptional ℱ σ) (hσT : ∀ ω, σ ω ≤ T) :
    ∃ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      ⇑ψ =ᵐ[trimMeasureT (μ := μ) T ℱ] (fun p ↦ stopFactor σ p * φ p) ∧
      ⇑(itoIntegralCLMT hB T ψ) =ᵐ[μ]
        fun ω ↦ itoContinuousMod T hB.measurable_eval φ (σ ω) ω := by
  let ν := trimMeasureT (μ := μ) T ℱ
  let τ (k : ℕ) := dyadicUpper T k σ
  have hτ (k : ℕ) : IsStop ℱ (τ k) := isStop_dyadicUpper hσ T k
  let F (k : ℕ) := stopKernel T (hτ k) φ
  let g := fun p ↦ stopFactor σ p * φ p
  have hm (k : ℕ) := Lp.aestronglyMeasurable (F k)
  have hl : ∀ᵐ p ∂ν, Tendsto (fun k ↦ F k p) atTop (𝓝 (g p)) := by
    filter_upwards [ae_all_iff.2 (fun k ↦ coeFn_stopKernel T (hτ k) φ)] with p hp
    apply tendsto_const_nhds.congr'
    by_cases h : p.1 ≤ σ p.2
    · refine Eventually.of_forall fun k ↦ ?_
      have he : p.1 ≤ τ k p.2 := h.trans (le_min (hσT _) (lt_dyadic _ _).le)
      simp only [F, hp k, g, stopFactor_apply, ite_eq_left h, ite_eq_left he]
    · filter_upwards [(tendsto_dyadicUpper hσT p.2).eventually (gt_mem_nhds (not_le.mp h))]
        with k hk
      change τ k p.2 < p.1 at hk
      simp only [F, hp k, g, stopFactor_apply, ite_eq_right h, ite_eq_right (not_le.mpr hk)]
  have hg : MemLp g 2 ν := by
    refine (Lp.memLp φ).norm.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_
    exact Eventually.of_forall fun p ↦ by
      simp only [g, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_stopFactor_le _ p)
  have hL : Tendsto F atTop (𝓝 (hg.toLp g)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm F g hg).mpr
    refine tendsto_eLpNorm_sub_of_dominated_convergence ENNReal.ofNat_ne_top _ hm
      (Lp.memLp φ).norm (fun k ↦ ?_) hl
    filter_upwards [coeFn_stopKernel T (hτ k) φ] with p hp
    simp only [F, hp, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_stopFactor_le _ p)
  refine ⟨hg.toLp g, hg.coeFn_toLp, ?_⟩
  have hI := tendstoInMeasure_of_tendsto_Lp
    (((itoIntegralCLMT hB T).continuous.tendsto _).comp hL)
  have hmod (k : ℕ) := itoIntegralCLMT_stopKernel hB T hB.measurable_eval hBc (hτ k) φ
  have ha : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ itoIntegralCLMT hB T (F k) ω) atTop
      (𝓝 (itoContinuousMod T hB.measurable_eval φ (σ ω) ω)) := by
    filter_upwards [ae_all_iff.2 hmod,
      itoContinuousMod_continuousOn hB T hB.measurable_eval hBc φ] with ω hw hc
    have ht : Tendsto (fun k ↦ τ k ω) atTop (𝓝[Set.Icc 0 T] (σ ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_dyadicUpper hσT ω, Eventually.of_forall fun k ↦
        ⟨zero_le, dyadicUpper_le T k σ ω⟩⟩
    refine ((hc _ ⟨zero_le, hσT ω⟩).tendsto.comp ht).congr fun k ↦ ?_
    simpa only [Function.comp_apply, min_eq_right (show τ k ω ≤ T from dyadicUpper_le T k σ ω)]
      using (hw k).symm
  have hmeas (k : ℕ) := Lp.aestronglyMeasurable (itoIntegralCLMT hB T (F k))
  exact tendstoInMeasure_ae_unique hI (tendstoInMeasure_of_tendsto_ae hmeas ha)

/-- **Optional stopping for continuous Itô integrals.** At a bounded optional time the
continuous Itô integral is integrable with mean zero. -/
theorem itoContinuousMod_optional (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω) {T : ℝ≥0}
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) {σ : Ω → ℝ≥0}
    (hσ : IsOptional ℱ σ) (hσT : ∀ ω, σ ω ≤ T) :
    Integrable (fun ω ↦ itoContinuousMod T hB.measurable_eval φ (σ ω) ω) μ ∧
      ∫ ω, itoContinuousMod T hB.measurable_eval φ (σ ω) ω ∂μ = 0 := by
  obtain ⟨ψ, _, he⟩ := exists_integrand_optional hB hBc φ hσ hσT
  exact ⟨((Lp.memLp _).integrable one_le_two).congr he,
    (integral_congr_ae he).symm.trans (integral_itoIntegralCLMT hB T hB.measurable_eval ψ)⟩

/-! ### Rational-grid exit times -/

/-- The nonnegative rational times. -/
def ratTimes : Set ℝ≥0 := Set.range fun q : ℚ ↦ Real.toNNReal q

lemma countable_ratTimes : ratTimes.Countable := Set.countable_range _

lemma exists_ratTimes_between {a b : ℝ≥0} (hab : a < b) : ∃ q ∈ ratTimes, a < q ∧ q < b := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  have hq0 : (0 : ℝ) ≤ q := a.2.trans hq1.le
  refine ⟨Real.toNNReal q, ⟨q, rfl⟩, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq1
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq2

/-- Infimum of rational dates in `[0, T]` at which `g ≥ n`, with value `T` if none qualify. -/
def exitTime (T : ℝ≥0) (g : ℝ≥0 → Ω → ℝ) (n : ℝ) (ω : Ω) : ℝ≥0 :=
  sInf (insert T {q | q ∈ ratTimes ∧ q ≤ T ∧ n ≤ g q ω})

omit mΩ in
lemma exitTime_le (T : ℝ≥0) (g : ℝ≥0 → Ω → ℝ) (n : ℝ) (ω : Ω) : exitTime T g n ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _)

omit mΩ in
lemma exitTime_le_of_mem {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} {n : ℝ} {ω : Ω} {q : ℝ≥0}
    (hq : q ∈ ratTimes) (hqT : q ≤ T) (hn : n ≤ g q ω) : exitTime T g n ω ≤ q :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ ⟨hq, hqT, hn⟩)

omit mΩ in
lemma exitTime_lt_iff {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} {n : ℝ} {ω : Ω} {r : ℝ≥0} :
    exitTime T g n ω < r ↔ T < r ∨ ∃ q ∈ ratTimes, q ≤ T ∧ n ≤ g q ω ∧ q < r := by
  unfold exitTime
  rw [csInf_lt_iff (OrderBot.bddBelow _) (Set.insert_nonempty _ _)]
  constructor
  · rintro ⟨b, hb, hbr⟩
    rcases hb with rfl | ⟨hq, hqT, hn⟩
    · exact Or.inl hbr
    · exact Or.inr ⟨b, hq, hqT, hn, hbr⟩
  · rintro (h | ⟨q, hq, hqT, hn, hqr⟩)
    · exact ⟨T, Set.mem_insert _ _, h⟩
    · exact ⟨q, Set.mem_insert_of_mem _ ⟨hq, hqT, hn⟩, hqr⟩

/-- Rational exit times of adapted processes are optional times. -/
lemma isOptional_exitTime {g : ℝ≥0 → Ω → ℝ} (hg : ∀ t, Measurable[ℱ t] (g t)) (T : ℝ≥0)
    (n : ℝ) : IsOptional ℱ (exitTime T g n) := by
  intro r
  have hset : {ω | exitTime T g n ω < r} = {ω | T < r} ∪
      ⋃ q ∈ {q : ℝ≥0 | q ∈ ratTimes ∧ q ≤ T ∧ q < r}, {ω | n ≤ g q ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exitTime_lt_iff, exists_prop]
    constructor
    · rintro (h | ⟨q, hq, hqT, hn, hqr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, ⟨hq, hqT, hqr⟩, hn⟩
    · rintro (h | ⟨q, ⟨hq, hqT, hqr⟩, hn⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, hqT, hn, hqr⟩
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · by_cases h : T < r
    · simp only [h, Set.ofPred_true]; exact @MeasurableSet.univ Ω (ℱ r)
    · simp only [h, Set.ofPred_false]; exact @MeasurableSet.empty Ω (ℱ r)
  · refine MeasurableSet.biUnion (countable_ratTimes.mono fun q hq => hq.1) fun q hq => ?_
    exact ℱ.mono hq.2.2.le _ (hg q measurableSet_Ici)

omit mΩ in
/-- Before a rational exit time, a path that is continuous on `[0, T]` and starts below the
level stays below the level. -/
lemma le_of_le_exitTime {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} {n : ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t ↦ g t ω) (Set.Icc 0 T)) (h0 : g 0 ω < n)
    {s : ℝ≥0} (hs : s ≤ exitTime T g n ω) : g s ω ≤ n := by
  by_contra hgt'
  have hgt : n < g s ω := not_le.mp hgt'
  have hsT : s ≤ T := hs.trans (exitTime_le T g n ω)
  have hspos : 0 < s := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h | h
    · rw [← h] at hgt; linarith
    · exact h
  have hev : ∀ᶠ t in 𝓝[Set.Icc 0 T] s, n < g t ω :=
    (hc s ⟨zero_le, hsT⟩).eventually (lt_mem_nhds hgt)
  have hsub : Set.Ico 0 s ⊆ Set.Icc 0 T := fun t ht => ⟨ht.1, ht.2.le.trans hsT⟩
  have hev' : ∀ᶠ t in 𝓝[<] s, n < g t ω := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hspos]
    exact hev.filter_mono (nhdsWithin_mono _ hsub)
  obtain ⟨l, hl, hIoo⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hspos).1 hev'
  obtain ⟨q, hq, hlq, hqs⟩ := exists_ratTimes_between (show l < s from hl)
  have hgq : n < g q ω := hIoo ⟨hlq, hqs⟩
  have := exitTime_le_of_mem (g := g) (ω := ω) hq (hqs.le.trans hsT) hgq.le
  exact absurd (this.trans_lt hqs) (not_lt.2 hs)

omit mΩ in
lemma exitTime_eq_of_lt {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} {n : ℝ} {ω : Ω}
    (h : ∀ t ≤ T, g t ω < n) : exitTime T g n ω = T := by
  apply le_antisymm (exitTime_le T g n ω)
  apply le_csInf (Set.insert_nonempty _ _)
  rintro b (rfl | ⟨_, hqT, hn⟩)
  · exact le_rfl
  · exact absurd hn (not_le.2 (h b hqT))

omit mΩ in
/-- For a path continuous on `[0, T]`, the rational exit times at levels `n → ∞` are
eventually equal to `T`. -/
lemma eventually_exitTime_eq {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t ↦ g t ω) (Set.Icc 0 T)) :
    ∀ᶠ n : ℕ in atTop, exitTime T g n ω = T := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop N] with n hn
  apply exitTime_eq_of_lt
  intro t ht
  have hle : g t ω ≤ M := hM ⟨t, ⟨zero_le, ht⟩, rfl⟩
  calc g t ω ≤ M := hle
    _ < N := hN
    _ ≤ n := by exact_mod_cast hn

/-- **Stopping preserves arbitrarily much of the norm.** Given any nonnegative
threshold below the norm of a predictable kernel, there is a restriction with
bounded terminal integral whose norm still exceeds the threshold. We construct
the restriction by stopping at an exit level and apply Fatou's lemma. -/
theorem exists_bounded_integral (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω) {T : ℝ≥0}
    {φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)} {r : ℝ} (hr : 0 ≤ r) (hφ : r < ‖φ‖) :
    ∃ (ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (c : ℝ),
      (∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ, ψ p = 0 ∨ ψ p = φ p) ∧
      (∀ᵐ ω ∂μ, ‖itoIntegralCLMT hB T ψ ω‖ ≤ c) ∧ r < ‖itoIntegralCLMT hB T ψ‖ := by
  let X := itoContinuousMod T hB.measurable_eval φ
  let Y := fun t ω ↦ ‖X t ω‖
  have hy (t) : Measurable[ℱ t] (Y t) := by
    have h := itoContinuousMod_isStronglyPredictable hB T hB.measurable_eval hBc φ
    have ha := h.stronglyAdapted t
    let : MeasurableSpace Ω := ℱ t
    exact ha.measurable.norm
  have hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) :=
    (itoContinuousMod_continuousOn hB T hB.measurable_eval hBc φ).mono fun _ h ↦ h.norm
  have h0 : X 0 =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
    have h := itoContinuousMod_modification hB T hB.measurable_eval hBc φ (show 0 ≤ T from zero_le)
    rw [itoProcessCLM_zero_time] at h
    exact h.trans (Lp.coeFn_zero ℝ 2 μ)
  let τ := fun n : ℕ ↦ exitTime T Y (n : ℝ)
  choose ψ he hu using fun n : ℕ ↦ exists_integrand_optional hB hBc φ
    (isOptional_exitTime hy T n) (exitTime_le T Y n)
  let Z := fun n : ℕ ↦ itoIntegralCLMT hB T (ψ n)
  have hex : ∃ n : ℕ, 0 < (n : ℝ) ∧ r < ‖Z n‖ := by
    by_contra! h
    have ht := itoContinuousMod_modification hB T hB.measurable_eval hBc φ (le_refl T)
    rw [itoProcessCLM_terminal_eq] at ht
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (itoIntegralCLMT hB T φ ω)) := by
      filter_upwards [hc, ht, ae_all_iff.mpr hu] with ω hw heq hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_exitTime_eq (g := Y) hw] with n hn
      exact heq.symm.trans ((congrArg (fun t ↦ X t ω) hn.symm).trans (hω n).symm)
    have hb : ∀ᶠ n in atTop, eLpNorm (⇑(Z n)) 2 μ ≤ ENNReal.ofReal r := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h n (by exact_mod_cast hn))
    have hle := Lp.eLpNorm_le_of_ae_tendsto hb
      (fun n ↦ Lp.aestronglyMeasurable (Z n)) (Lp.aestronglyMeasurable _) hlim
    rw [← Lp.eNorm_def, ← ofReal_norm, itoIntegralCLMT_norm] at hle
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr hφ |>.not_ge hle
  obtain ⟨n, hn, hne⟩ := hex
  refine ⟨ψ n, n, ?_, ?_, hne⟩
  · filter_upwards [he n] with p hp
    rw [hp, stopFactor_apply]
    split <;> simp
  · filter_upwards [hu n, hc, h0] with ω hw hω hz
    rw [hw]
    exact le_of_le_exitTime (g := Y) hω (show Y 0 ω < n by simp [Y, hz, hn]) le_rfl

end CommonOptional
end MathFinLib.FilteredIto
