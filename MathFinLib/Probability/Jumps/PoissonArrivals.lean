/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Jumps.CompoundPoissonMoments
public import MathFinLib.Probability.Jumps.PoissonPgf
public import MathFinLib.Probability.Laws.ArrivalCone
public import MathFinLib.Probability.Laws.ConvolutionSemigroup
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Poisson processes and their arrival times

A **Poisson process** of rate `λ` on a probability space is a counting process
`N : ℝ≥0 → Ω → ℕ` that starts at `0`, has nondecreasing right-continuous integer paths, has
independent increments in Mathlib's sense (`HasIndepIncrements`), and whose increments over `[s, t]`
are `Poisson(λ (t − s))`. This file states these hypotheses once (`IsPoissonProcess`), defines the
**arrival times** `S_k = inf {t | N_t ≥ k}` and proves that the first `n` arrival times fall in a
box of separated windows `(aᵢ, bᵢ]` with the probability

`λⁿ⁻¹ ∏_{i<n-1} (bᵢ − aᵢ) · (e^{−λ a_{n-1}} − e^{−λ b_{n-1}})`.

The windows are separated (`bᵢ ≤ aⱼ` for `i < j`), so the event that the arrivals fall in them
is the event that `N` takes exactly the counts `0, 1, …` at the window endpoints and then jumps
once more in the last window; independent increments (through their independence of the natural
filtration, `MathFinLib.indep_increment_natural`) multiply the Poisson probabilities of the
successive increments.

The hypotheses do not include that jumps have size one: that follows (almost surely) from the
law of the arrival times, in `PoissonInterarrivalIID.lean`
(`IsPoissonProcess.ae_le_leftLim_add_one`).

A path of the count is right-continuous and nondecreasing with values in `ℕ`, so it moves only at
its jump times. The first section turns sums and products over the counts into sums and products
over the jump times; the stochastic exponential of a compound sum
(`Models/Jumps/JumpDiffusionPrice.lean`) needs both forms.

The last section shows that the hypotheses can be met for every rate. A process with independent
Poisson increments exists by Kolmogorov's extension theorem (`exists_hasIndepIncrements`), but its
paths need not be right-continuous. The infimum of its values at the later times in a countable
dense set is nondecreasing and right-continuous for every outcome, and almost surely equal to the
process at each time.

## Main definitions

* `MathFinLib.IsPoissonProcess`: the counting process with Poisson increments.
* `MathFinLib.countArrivalTime`: `S_k = inf {t | N_t ≥ k}`, valued in `[0, ∞]`.
* `MathFinLib.arrivalVector`: the vector of the first `n` arrival times.

## Main results

* `MathFinLib.IsPoissonProcess.of_map_path_eq`: a counting process with the path law of a Poisson
  process is a Poisson process. So a Poisson process stays one through a measure-preserving map
  (`MathFinLib.IsPoissonProcess.comp_measurePreserving`).
* `MathFinLib.countArrivalTime_le_iff`: `{S_k ≤ t} = {N_t ≥ k}`, by right-continuity.
* `MathFinLib.IsPoissonProcess.measure_arrivalVector_windowBox`: the probability that the first
  `n + 1` arrival times fall in a separated box.
* `MathFinLib.IsPoissonProcess.isCompoundPoisson`,
  `MathFinLib.IsPoissonProcess.integral_compoundSum`:
  at a fixed time `t`, i.i.d. claims independent of the count `N_t` give a compound Poisson sum of
  intensity `λ t`, so `𝔼[∑_{i < N_t} Xᵢ] = λ t 𝔼[X₀]` (Wald's identity along the process).
* `MathFinLib.exists_le_eq_of_le_nat`: a counting path with jumps of size one takes every value.
* `MathFinLib.hasSum_sum_Ico_leftLim`, `MathFinLib.hasProd_prod_Ico_leftLim`: a sum or product over
  the counts is one over the jump times.
* `MathFinLib.exists_isPoissonProcess`: there is a Poisson process of every rate.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 3.3.6

## Tags

Poisson process, counting process, arrival times, independent increments, natural filtration,
existence of a Poisson process, MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal ENNReal

/-! ### Right-continuous counting paths -/

section CountingPath

variable {n : ℝ≥0 → ℕ} {E : Type*} [TopologicalSpace E]

/-- To the left of a time a nondecreasing path with values in `ℕ` is equal to its left limit. -/
theorem _root_.Monotone.eventually_eq_leftLim_nat (hn : Monotone n) (s : ℝ≥0) :
    ∀ᶠ r in 𝓝[<] s, n r = leftLim n s := by
  have h := hn.tendsto_leftLim s
  rwa [nhds_discrete, tendsto_pure] at h

/-- To the right of a time a right-continuous path with values in `ℕ` is constant. -/
theorem eventually_eq_of_continuousWithinAt_nat {s : ℝ≥0} (hr : ContinuousWithinAt n (Ici s) s) :
    ∀ᶠ r in 𝓝[≥] s, n r = n s := by
  have h := hr.tendsto
  rwa [nhds_discrete, tendsto_pure] at h

/-- A function of a nondecreasing right-continuous path with values in `ℕ` is càdlàg. -/
theorem isCadlag_comp_nat (hn : Monotone n) (hr : ∀ t, ContinuousWithinAt n (Ici t) t)
    (g : ℕ → E) : IsCadlag fun t ↦ g (n t) where
  isRightContinuous t := (tendsto_const_nhds.congr' <|
    ((eventually_eq_of_continuousWithinAt_nat (hr t)).filter_mono
      (nhdsWithin_mono _ Ioi_subset_Ici_self)).mono fun _ h ↦ (congrArg g h).symm)
  tendsto_nhdsLT t := ⟨g (leftLim n t), tendsto_const_nhds.congr' <|
    (hn.eventually_eq_leftLim_nat t).mono fun _ h ↦ (congrArg g h).symm⟩

/-- The left limits of a function of a nondecreasing path with values in `ℕ`. -/
theorem leftLim_comp_nat [T2Space E] (hn : Monotone n) (g : ℕ → E) (s : ℝ≥0) :
    leftLim (fun t ↦ g (n t)) s = g (leftLim n s) := by
  rcases eq_or_ne (𝓝[<] s) ⊥ with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · have : (𝓝[<] s).NeBot := ⟨h⟩
    exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
      (hn.eventually_eq_leftLim_nat s).mono fun r h ↦ (congrArg g h).symm)

/-- **A counting path takes every value on its way.** Let `n` be a nondecreasing right-continuous
path with values in `ℕ` whose jumps have size at most one. Every `k` between `n 0` and `n T` is the
value at some time up to `T`. -/
theorem exists_le_eq_of_le_nat (hn : Monotone n) (hr : ∀ t, ContinuousWithinAt n (Ici t) t)
    (h1 : ∀ t, n t ≤ leftLim n t + 1) {k : ℕ} {T : ℝ≥0} (h0 : n 0 ≤ k) (hk : k ≤ n T) :
    ∃ t ≤ T, n t = k := by
  set S : Set ℝ≥0 := {t | k ≤ n t}
  have hS : S.Nonempty := ⟨T, hk⟩
  refine ⟨sInf S, csInf_le' hk, le_antisymm ?_ ?_⟩
  · rcases eq_zero_or_pos (sInf S) with h | h
    · rwa [h]
    · have : (𝓝[<] sInf S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
      obtain ⟨r, h2, h3⟩ := ((hn.eventually_eq_leftLim_nat (sInf S)).and self_mem_nhdsWithin).exists
      have h4 : ¬k ≤ n r := notMem_of_lt_csInf' h3
      have := h1 (sInf S)
      lia
  · obtain ⟨u, hu, h2⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one (sInf S))).1
      (eventually_eq_of_continuousWithinAt_nat (hr (sInf S)))
    obtain ⟨r, hr, h3⟩ := exists_lt_of_csInf_lt hS hu
    exact (show k ≤ n r from hr).trans_eq (h2 ⟨csInf_le' hr, h3⟩)

/-- **A product over the counts is a product over the jump times.** Let `n` be a nondecreasing
right-continuous path with values in `ℕ`. The product of `f i` over the counts `i` which `n` leaves
behind in `(0, t]` is the product over the times `s` in `(0, t]` of the factors `f i` with
`n (s-) ≤ i < n s`. -/
theorem hasProd_prod_Ico_leftLim {M : Type*} [CommMonoid M] [TopologicalSpace M] (hn : Monotone n)
    (hr : ∀ t, ContinuousWithinAt n (Ici t) t) (f : ℕ → M) (t : ℝ≥0) :
    HasProd (fun s : Ioc 0 t ↦ ∏ i ∈ Finset.Ico (leftLim n s) (n s), f i)
      (∏ i ∈ Finset.Ico (n 0) (n t), f i) := by
  classical
  rcases eq_zero_or_pos t with rfl | ht
  · have : IsEmpty (Ioc (0 : ℝ≥0) 0) := ⟨fun s ↦ (s.2.1.trans_le s.2.2).false⟩
    simp
  -- the time at which the count passes `i`
  set T : ℕ → ℝ≥0 := fun i ↦ sInf {s | i < n s} with hTdef
  have hle {i : ℕ} {s : ℝ≥0} (h : i < n s) : T i ≤ s := csInf_le (OrderBot.bddBelow _) h
  have hT {i : ℕ} {s : ℝ≥0} (h : i < n s) : i < n (T i) := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (eventually_eq_of_continuousWithinAt_nat (hr (T i)))
    obtain ⟨r, hr1, hr2⟩ := exists_lt_of_csInf_lt ⟨s, h⟩ hu
    exact (show i < n r from hr1).trans_eq (hsub ⟨hle hr1, hr2⟩)
  have key {i : ℕ} {s : ℝ≥0} (hs : 0 < s) (hi : i < n t) :
      T i = s ↔ i ∈ Finset.Ico (leftLim n s) (n s) := by
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    rw [Finset.mem_Ico]
    refine ⟨fun h ↦ ⟨not_lt.1 fun h1 ↦ ?_, h ▸ hT hi⟩, fun h ↦ (hle h.2).antisymm ?_⟩
    · obtain ⟨r, hr1, hr2⟩ := ((hn.eventually_eq_leftLim_nat s).and self_mem_nhdsWithin).exists
      exact ((hle (h1.trans_eq hr1.symm)).trans_lt hr2).ne h
    · by_contra! h1
      exact ((hT h.2).trans_le (hn.le_leftLim h1)).not_ge h.1
  let φ : ℕ → Ioc 0 t := fun i ↦ if h : T i ∈ Ioc 0 t then ⟨T i, h⟩ else ⟨t, ht, le_rfl⟩
  have hfib (s : Ioc 0 t) : {i ∈ Finset.Ico (n 0) (n t) | φ i = s}
      = Finset.Ico (leftLim n s) (n s) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h0, hi⟩, h⟩
      have h1 : T i ∈ Ioc 0 t := ⟨pos_iff_ne_zero.2 fun h2 ↦ (hT hi).not_ge (h2 ▸ h0), hle hi⟩
      refine (key s.2.1 hi).1 ?_
      rw [← h]
      simp only [φ, dite_eq_left h1]
    · intro h
      have hi : i < n t := (Finset.mem_Ico.1 h).2.trans_le (hn s.2.2)
      have h1 : T i = s := (key s.2.1 hi).2 h
      refine ⟨⟨(hn.le_leftLim s.2.1).trans (Finset.mem_Ico.1 h).1, hi⟩, Subtype.ext ?_⟩
      simp only [φ, dite_eq_left (show T i ∈ Ioc 0 t from h1 ▸ s.2), h1]
  rw [← Finset.prod_fiberwise_of_maps_to (g := φ)
    (fun i hi ↦ Finset.mem_image_of_mem φ hi) f]
  simp only [hfib]
  refine hasProd_prod_of_ne_finset_one fun s hs ↦ ?_
  rw [← hfib, Finset.filter_eq_empty_iff.2 fun i hi (h : φ i = s) ↦
    hs (h ▸ Finset.mem_image_of_mem φ hi), Finset.prod_empty]

/-- **A sum over the counts is a sum over the jump times.** Let `n` be a nondecreasing
right-continuous path with values in `ℕ`. The sum of `f i` over the counts `i` which `n` leaves
behind in `(0, t]` is the sum over the times `s` in `(0, t]` of the terms `f i` with
`n (s-) ≤ i < n s`. -/
theorem hasSum_sum_Ico_leftLim {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (hn : Monotone n)
    (hr : ∀ t, ContinuousWithinAt n (Ici t) t) (f : ℕ → M) (t : ℝ≥0) :
    HasSum (fun s : Ioc 0 t ↦ ∑ i ∈ Finset.Ico (leftLim n s) (n s), f i)
      (∑ i ∈ Finset.Ico (n 0) (n t), f i) :=
  hasProd_prod_Ico_leftLim (M := Multiplicative M) hn hr f t

end CountingPath

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **A Poisson process of rate `rate` with counting paths.** `N t ω` is the number of arrivals
of the outcome `ω` up to time `t`: it starts at `0`, its paths are nondecreasing and
right-continuous (into the discrete `ℕ`), its increments are independent in Mathlib's sense, and
the increment over `[s, t]` has the `Poisson(rate · (t − s))` law. -/
structure IsPoissonProcess (N : ℝ≥0 → Ω → ℕ) (rate : ℝ≥0) (μ : Measure Ω) : Prop where
  /-- Each `N t` is a random variable. -/
  measurable : ∀ t, Measurable (N t)
  /-- The count starts at `0`. -/
  zero : ∀ ω, N 0 ω = 0
  /-- The paths are nondecreasing. -/
  mono : ∀ ω, Monotone fun t ↦ N t ω
  /-- The paths are right-continuous. -/
  rightCont : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t
  /-- The increments over disjoint intervals are independent. -/
  indepIncrements : HasIndepIncrements N μ
  /-- The increment over `[s, t]` is `Poisson(rate · (t − s))`. -/
  map_increment : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    μ.map (fun ω ↦ N t ω - N s ω) = poissonMeasure (rate * (t - s))

/-! ### The law of the path decides -/

section PathLaw

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {μ' : Measure Ω'}
  {N : ℝ≥0 → Ω → ℕ} {N' : ℝ≥0 → Ω' → ℕ} {r : ℝ≥0}

/-- A Poisson process lives on a probability space, because its increments have a Poisson law. -/
theorem IsPoissonProcess.isProbabilityMeasure (hN : IsPoissonProcess N r μ) :
    IsProbabilityMeasure μ := by
  have : IsProbabilityMeasure (μ.map fun ω ↦ N 0 ω - N 0 ω) :=
    hN.map_increment (le_refl 0) ▸ inferInstance
  exact Measure.isProbabilityMeasure_of_map ((hN.measurable 0).sub (hN.measurable 0)).aemeasurable

/-- The process without events is a Poisson process of rate `0`. -/
theorem isPoissonProcess_zero [IsProbabilityMeasure μ] :
    IsPoissonProcess (fun (_ : ℝ≥0) (_ : Ω) ↦ 0) 0 μ where
  measurable _ := measurable_const
  zero _ := rfl
  mono _ := monotone_const
  rightCont _ _ := continuousWithinAt_const
  indepIncrements := hasIndepIncrements_of_indep_past ⊥ (fun _ ↦ measurable_const) fun s _ _ ↦
    indep_of_indep_of_le_left (indep_bot_left _) (MeasurableSpace.comap_const _).le
  map_increment s t _ := by
    rw [zero_mul, poissonMeasure_zero, Measure.map_const, measure_univ, one_smul]

/-- **A counting process with the path law of a Poisson process is a Poisson process.** -/
theorem IsPoissonProcess.of_map_path_eq (hN : IsPoissonProcess N r μ)
    (hm : ∀ t, Measurable (N' t)) (h0 : ∀ ω, N' 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ N' t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N' s ω) (Ici t) t)
    (h : μ'.map (fun ω t ↦ N' t ω) = μ.map fun ω t ↦ N t ω) : IsPoissonProcess N' r μ' := by
  have := hN.isProbabilityMeasure
  have hp : Measurable fun ω t ↦ N t ω := measurable_pi_iff.2 hN.measurable
  have hp' : Measurable fun ω t ↦ N' t ω := measurable_pi_iff.2 hm
  have hlaw {E : Type} [MeasurableSpace E] {g : (ℝ≥0 → ℕ) → E} (hg : Measurable g) :
      μ'.map (fun ω ↦ g fun t ↦ N' t ω) = μ.map fun ω ↦ g fun t ↦ N t ω := by
    have h1 := congrArg (Measure.map g) h
    rwa [Measure.map_map hg hp', Measure.map_map hg hp] at h1
  have : IsProbabilityMeasure μ' := by
    have : IsProbabilityMeasure (μ'.map fun ω t ↦ N' t ω) := h ▸ inferInstance
    exact Measure.isProbabilityMeasure_of_map hp'.aemeasurable
  have hinc (s t : ℝ≥0) : Measurable fun x : ℝ≥0 → ℕ ↦ x t - x s :=
    (measurable_pi_apply t).sub (measurable_pi_apply s)
  refine ⟨hm, h0, hmono, hrc, fun n t ht ↦ ?_, fun s t hst ↦ ?_⟩
  · have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hinc (t i.castSucc) (t i.succ)).comp hp).aemeasurable).1 (hN.indepIncrements n t ht)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hinc (t i.castSucc) (t i.succ)).comp hp').aemeasurable).2 ?_
    refine (hlaw (measurable_pi_iff.2 fun i : Fin n ↦ hinc (t i.castSucc) (t i.succ))).trans
      (h2.trans (congrArg Measure.pi (funext fun i ↦ ?_)))
    exact (hlaw (hinc (t i.castSucc) (t i.succ))).symm
  · exact (hlaw (hinc s t)).trans (hN.map_increment hst)

/-- A Poisson process read through a measure-preserving map is a Poisson process, because the law of
its path is the same. -/
theorem IsPoissonProcess.comp_measurePreserving (hN : IsPoissonProcess N r μ) {f : Ω' → Ω}
    (hf : MeasurePreserving f μ' μ) : IsPoissonProcess (fun t ω ↦ N t (f ω)) r μ' := by
  refine hN.of_map_path_eq (fun t ↦ (hN.measurable t).comp hf.measurable) (fun ω ↦ hN.zero (f ω))
    (fun ω ↦ hN.mono (f ω)) (fun ω ↦ hN.rightCont (f ω)) ?_
  rw [← hf.map_eq, Measure.map_map (measurable_pi_iff.2 hN.measurable) hf.measurable]
  rfl

end PathLaw

/-! ### Arrival times -/

/-- **The `k`-th arrival time** `S_k = inf {t | N_t ≥ k}` of a counting process, `∞` if the path
never reaches `k`. -/
noncomputable def countArrivalTime (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : k ≤ N t ω), (t : ℝ≥0∞)

/-- The vector `(S₁, …, S_n)` of the first `n` arrival times, real-valued (`0` where an arrival
time is infinite, which has probability zero for a Poisson process). -/
noncomputable def arrivalVector (N : ℝ≥0 → Ω → ℕ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ (countArrivalTime N ((i : ℕ) + 1) ω).toReal

lemma countArrivalTime_zero (N : ℝ≥0 → Ω → ℕ) (ω : Ω) : countArrivalTime N 0 ω = 0 :=
  le_antisymm ((iInf₂_le (0 : ℝ≥0) (Nat.zero_le _)).trans (by simp)) zero_le

/-- **`{S_k ≤ t} = {N_t ≥ k}`** for a path that is nondecreasing and right-continuous. -/
lemma countArrivalTime_le_iff {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hmono : Monotone fun t ↦ N t ω)
    (hrc : ∀ t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) {k : ℕ} {t : ℝ≥0} :
    countArrivalTime N k ω ≤ t ↔ k ≤ N t ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le t h⟩
  by_contra hk
  have hev : ∀ᶠ s in 𝓝[≥] t, N s ω = N t ω :=
    (hrc t).tendsto.eventually_mem (IsOpen.mem_nhds (isOpen_discrete {N t ω}) rfl)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hu' : (u : ℝ≥0∞) ≤ countArrivalTime N k ω := by
    refine le_iInf₂ fun s hs ↦ ENNReal.coe_le_coe.2 ?_
    by_contra hus
    push Not at hus
    have hts : t ≤ s := by
      by_contra hst
      push Not at hst
      exact hk (hs.trans (hmono hst.le))
    exact hk (by rw [← hsub ⟨hts, hus⟩]; exact hs)
  exact lt_irrefl _ ((ENNReal.coe_lt_coe.2 hu).trans_le (hu'.trans h))

section

variable {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} {μ : Measure Ω}

/-- Arrival times are measurable for any information containing the count path.
Only monotonicity and right continuity enter the comparison with the counts. -/
lemma IsPoissonProcess.measurable_arrivalTime_of_measurable
    (hP : IsPoissonProcess N rate μ) {m : MeasurableSpace Ω}
    (hm : ∀ t, Measurable[m] (N t)) (k : ℕ) :
    Measurable[m] (countArrivalTime N k) := by
  refine measurable_of_Iic fun x ↦ ?_
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    have : countArrivalTime N k ⁻¹' Iic (t : ℝ≥0∞) = N t ⁻¹' Ici k := by
      ext ω
      exact countArrivalTime_le_iff (hP.mono ω) (hP.rightCont ω)
    rw [this]
    exact (hm t) MeasurableSet.of_discrete

lemma measurable_arrivalTime (hP : IsPoissonProcess N rate μ) (k : ℕ) :
    Measurable (countArrivalTime N k) :=
  hP.measurable_arrivalTime_of_measurable hP.measurable k

lemma measurable_arrivalVector (hP : IsPoissonProcess N rate μ) (n : ℕ) :
    Measurable (arrivalVector N n) :=
  measurable_pi_iff.2 fun _ ↦ ENNReal.measurable_toReal.comp (measurable_arrivalTime hP _)

/-! ### The natural filtration and the one-step formula -/

lemma IsPoissonProcess.measurable_cast (hP : IsPoissonProcess N rate μ) (t : ℝ≥0) :
    Measurable fun ω ↦ (N t ω : ℝ) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hP.measurable t)

/-- The increments of the real-valued counting process are independent. -/
lemma IsPoissonProcess.hasIndepIncrements_cast (hP : IsPoissonProcess N rate μ) :
    HasIndepIncrements (fun t ω ↦ (N t ω : ℝ)) μ := by
  intro n t ht
  have h := (hP.indepIncrements n t ht).comp (fun _ : Fin n ↦ (Nat.cast : ℕ → ℝ))
    fun _ ↦ measurable_of_countable _
  have hfun : (fun (i : Fin n) ω ↦ (N (t i.succ) ω : ℝ) - N (t i.castSucc) ω)
      = fun i ↦ (Nat.cast : ℕ → ℝ) ∘ (fun ω ↦ N (t i.succ) ω - N (t i.castSucc) ω) := by
    funext i ω
    have hle : N (t i.castSucc) ω ≤ N (t i.succ) ω := hP.mono ω (ht (Fin.castSucc_le_succ i))
    simp [Nat.cast_sub hle]
  change iIndepFun (fun (i : Fin n) ω ↦ (N (t i.succ) ω : ℝ) - N (t i.castSucc) ω) μ
  rw [hfun]
  exact h

/-- **The natural filtration of the counting process** (of its real-valued version, the form the
library's independence-from-the-past results take). -/
noncomputable def IsPoissonProcess.filtration (hP : IsPoissonProcess N rate μ) :
    Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω ↦ (N t ω : ℝ)) fun t ↦ (hP.measurable_cast t).stronglyMeasurable

/-- The count at a time `r ≤ s` is known at `s`. -/
lemma IsPoissonProcess.measurable_filtration (hP : IsPoissonProcess N rate μ) {r s : ℝ≥0}
    (hrs : r ≤ s) : Measurable[hP.filtration s] (N r) := by
  have h : N r = Nat.floor ∘ fun ω ↦ (N r ω : ℝ) := by
    ext ω
    rw [comp_apply, Nat.floor_natCast]
  rw [h]
  exact Nat.measurable_floor.comp ((Filtration.stronglyAdapted_natural _ r).measurable.mono
    (hP.filtration.mono hrs) le_rfl)

lemma IsPoissonProcess.measurableSet_count_eq (hP : IsPoissonProcess N rate μ) {r s : ℝ≥0}
    (hrs : r ≤ s) (v : ℕ) : MeasurableSet[hP.filtration s] {ω | N r ω = v} :=
  hP.measurable_filtration hrs (measurableSet_singleton v)

/-- The increment of a Poisson process over `[s, t]` is independent of the past up to `s`. -/
lemma IsPoissonProcess.indep_increment (hP : IsPoissonProcess N rate μ) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) (hP.filtration s) μ := by
  have := hP.isProbabilityMeasure
  refine indep_of_indep_of_le_left (indep_increment_natural (X := fun t ω ↦ (N t ω : ℝ))
    hP.measurable_cast (by funext ω; simp [hP.zero ω]) hP.hasIndepIncrements_cast hst) ?_
  have h : (fun ω ↦ N t ω - N s ω) = Nat.floor ∘ fun ω ↦ (N t ω : ℝ) - N s ω := by
    ext ω
    rw [comp_apply, ← Nat.cast_sub (hP.mono ω hst), Nat.floor_natCast]
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono Nat.measurable_floor.comap_le

/-- **The one-step formula.** An event `A` of the past up to `s` on which `N s = v` is independent
of the increment `N t − N s`: `P(A ∩ {N t = v + j}) = P(A) · Poisson(rate (t − s)){j}`. -/
lemma IsPoissonProcess.measure_inter_count_eq (hP : IsPoissonProcess N rate μ) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hP.filtration s] A) {v : ℕ} (hAv : ∀ ω ∈ A, N s ω = v) (j : ℕ) :
    μ (A ∩ {ω | N t ω = v + j}) = μ A * poissonMeasure (rate * (t - s)) {j} := by
  have hset : A ∩ {ω | N t ω = v + j} = (fun ω ↦ N t ω - N s ω) ⁻¹' {j} ∩ A := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    have hm : N s ω ≤ N t ω := hP.mono ω hst
    constructor
    · rintro ⟨h1, h2⟩
      have := hAv ω h1
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      have := hAv ω h2
      exact ⟨h2, by omega⟩
  have hmeasΔ : Measurable fun ω ↦ N t ω - N s ω :=
    (measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 - p.2)).comp
      ((hP.measurable t).prodMk (hP.measurable s))
  rw [hset, (Indep_iff _ _ μ).1 (hP.indep_increment hst) _ _
    ⟨{j}, measurableSet_singleton _, rfl⟩ hA,
    ← hP.map_increment hst, Measure.map_apply hmeasΔ (measurableSet_singleton j)]
  exact mul_comm _ _

/-- **No arrival in `(s, t]`**: `P(A ∩ {N t = v}) = P(A) e^{−rate (t − s)}`. -/
lemma IsPoissonProcess.measure_inter_count_stay (hP : IsPoissonProcess N rate μ) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hP.filtration s] A) {v : ℕ} (hAv : ∀ ω ∈ A, N s ω = v) :
    μ (A ∩ {ω | N t ω = v}) = μ A * ENNReal.ofReal (Real.exp (-((rate : ℝ) * ((t : ℝ) - s)))) := by
  have h := hP.measure_inter_count_eq hst hA hAv 0
  simpa [poissonMeasure_singleton, NNReal.coe_sub hst] using h

/-- **Exactly one arrival in `(s, t]`**: `P(A ∩ {N t = v + 1}) = P(A) · e^{−x} x` with
`x = rate (t − s)`. -/
lemma IsPoissonProcess.measure_inter_count_jump (hP : IsPoissonProcess N rate μ) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hP.filtration s] A) {v : ℕ} (hAv : ∀ ω ∈ A, N s ω = v) :
    μ (A ∩ {ω | N t ω = v + 1}) = μ A * ENNReal.ofReal
      (Real.exp (-((rate : ℝ) * ((t : ℝ) - s))) * ((rate : ℝ) * ((t : ℝ) - s))) := by
  have h := hP.measure_inter_count_eq hst hA hAv 1
  simpa [poissonMeasure_singleton, NNReal.coe_sub hst] using h

lemma IsPoissonProcess.measure_count_eq_zero (hP : IsPoissonProcess N rate μ) (t : ℝ≥0) :
    μ {ω | N t ω = 0} = ENNReal.ofReal (Real.exp (-((rate : ℝ) * t))) := by
  have := hP.isProbabilityMeasure
  have h := hP.measure_inter_count_stay (zero_le : (0 : ℝ≥0) ≤ t) (A := Set.univ)
    MeasurableSet.univ
    (v := 0) (fun ω _ ↦ hP.zero ω)
  simpa using h

/-! ### Prescribed counts at the window endpoints -/

/-- **The event of the prescribed counts at the endpoints of `m` windows**: `N (aᵢ) = i` and
`N (bᵢ) = i + 1`, one arrival in each window and none in between. -/
def countWindows (N : ℝ≥0 → Ω → ℕ) {m : ℕ} (a b : Fin m → ℝ≥0) : Set Ω :=
  {ω | ∀ i : Fin m, N (a i) ω = i ∧ N (b i) ω = i + 1}

lemma IsPoissonProcess.measurableSet_countWindows (hP : IsPoissonProcess N rate μ) {m : ℕ}
    {a b : Fin m → ℝ≥0} {s : ℝ≥0} (hab : ∀ i, a i ≤ b i) (hs : ∀ i, b i ≤ s) :
    MeasurableSet[hP.filtration s] (countWindows N a b) := by
  have : countWindows N a b = ⋂ i : Fin m, ({ω | N (a i) ω = i} ∩ {ω | N (b i) ω = i + 1}) := by
    ext ω
    simp [countWindows]
  rw [this]
  exact MeasurableSet.iInter fun i ↦
    (hP.measurableSet_count_eq ((hab i).trans (hs i)) _).inter
      (hP.measurableSet_count_eq (hs i) _)

/-- **The probability of the prescribed counts with no further arrival up to `T`**: the product of
the probabilities of the successive increments, `∏ λ (bᵢ − aᵢ) · e^{−λ T}`. -/
theorem IsPoissonProcess.measure_countWindows (hP : IsPoissonProcess N rate μ) :
    ∀ (m : ℕ) (a b : Fin m → ℝ≥0), (∀ i, a i ≤ b i) → (∀ i j, i < j → b i ≤ a j) →
      ∀ T : ℝ≥0, (∀ i, b i ≤ T) →
        μ (countWindows N a b ∩ {ω | N T ω = m}) =
          ENNReal.ofReal ((rate : ℝ) ^ m * (∏ i, ((b i : ℝ) - a i)) *
            Real.exp (-((rate : ℝ) * T))) := by
  intro m
  induction m with
  | zero =>
    intro a b _ _ T _
    have hset : countWindows N a b = Set.univ := by
      ext ω
      simp [countWindows]
    rw [hset, Set.univ_inter]
    simpa using hP.measure_count_eq_zero T
  | succ m ih =>
    intro a b hab hsep T hT
    have hsub : ∀ i : Fin m, b i.castSucc ≤ a (Fin.last m) :=
      fun i ↦ hsep _ _ (Fin.castSucc_lt_last i)
    have hIH := ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) (fun i ↦ hab _)
      (fun i j hij ↦ hsep _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)) (a (Fin.last m)) hsub
    have hsu : a (Fin.last m) ≤ b (Fin.last m) := hab _
    have hA₁ : MeasurableSet[hP.filtration (a (Fin.last m))]
        (countWindows N (fun i : Fin m ↦ a i.castSucc) (fun i ↦ b i.castSucc)
          ∩ {ω | N (a (Fin.last m)) ω = m}) :=
      (hP.measurableSet_countWindows (fun i ↦ hab _) hsub).inter
        (hP.measurableSet_count_eq le_rfl m)
    have hA₂ : MeasurableSet[hP.filtration (b (Fin.last m))]
        ((countWindows N (fun i : Fin m ↦ a i.castSucc) (fun i ↦ b i.castSucc)
          ∩ {ω | N (a (Fin.last m)) ω = m}) ∩ {ω | N (b (Fin.last m)) ω = m + 1}) :=
      ((hP.filtration.mono hsu) _ hA₁).inter (hP.measurableSet_count_eq le_rfl (m + 1))
    have hset : countWindows N a b ∩ {ω | N T ω = m + 1} =
        ((countWindows N (fun i : Fin m ↦ a i.castSucc) (fun i ↦ b i.castSucc)
          ∩ {ω | N (a (Fin.last m)) ω = m}) ∩ {ω | N (b (Fin.last m)) ω = m + 1})
          ∩ {ω | N T ω = m + 1} := by
      ext ω
      simp only [countWindows, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ',
        Fin.val_castSucc, Fin.val_last]
      tauto
    have hP0 : 0 ≤ ∏ i : Fin m, ((b i.castSucc : ℝ) - a i.castSucc) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (NNReal.coe_le_coe.2 (hab _))
    have hX : 0 ≤ (rate : ℝ) ^ m * (∏ i : Fin m, ((b i.castSucc : ℝ) - a i.castSucc)) *
        Real.exp (-((rate : ℝ) * a (Fin.last m))) := by positivity
    have hY : 0 ≤ Real.exp (-((rate : ℝ) * ((b (Fin.last m) : ℝ) - a (Fin.last m)))) *
        ((rate : ℝ) * ((b (Fin.last m) : ℝ) - a (Fin.last m))) :=
      mul_nonneg (Real.exp_pos _).le
        (mul_nonneg rate.coe_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsu)))
    have e : Real.exp (-((rate : ℝ) * a (Fin.last m))) *
        Real.exp (-((rate : ℝ) * ((b (Fin.last m) : ℝ) - a (Fin.last m)))) *
        Real.exp (-((rate : ℝ) * ((T : ℝ) - b (Fin.last m)))) = Real.exp (-((rate : ℝ) * T)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hset, hP.measure_inter_count_stay (hT _) hA₂ (fun ω h ↦ h.2),
      hP.measure_inter_count_jump hsu hA₁ (fun ω h ↦ h.2), hIH,
      ← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul (mul_nonneg hX hY), Fin.prod_univ_castSucc]
    congr 1
    linear_combination ((rate : ℝ) ^ m * (∏ i : Fin m, ((b i.castSucc : ℝ) - a i.castSucc)) *
      ((rate : ℝ) * ((b (Fin.last m) : ℝ) - a (Fin.last m)))) * e


/-! ### The arrival vector in a box of separated windows -/

/-- Pointwise, the `i`-th arrival time lies in the window `(a, b]` (`0 ≤ a`) exactly when the
count at `a` is below `i + 1` and the count at `b` has reached `i + 1`. -/
lemma toReal_arrivalTime_mem_Ioc_iff {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hmono : Monotone fun t ↦ N t ω)
    (hrc : ∀ t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (countArrivalTime N k ω).toReal ∈ Ioc a b ↔ N a.toNNReal ω < k ∧ k ≤ N b.toNNReal ω := by
  have hle := fun t : ℝ≥0 ↦ countArrivalTime_le_iff (k := k) hmono hrc (t := t)
  constructor
  · rintro ⟨h1, h2⟩
    have hS : countArrivalTime N k ω ≠ ∞ := fun h ↦ by simp [h] at h1; linarith
    refine ⟨?_, ?_⟩
    · by_contra hc
      have : countArrivalTime N k ω ≤ ((a.toNNReal : ℝ≥0) : ℝ≥0∞) := (hle _).2 (not_lt.1 hc)
      have h3 := ENNReal.toReal_mono (by simp) this
      rw [ENNReal.coe_toReal, Real.coe_toNNReal _ ha] at h3
      linarith
    · rw [← hle, ← ENNReal.ofReal_toReal hS]
      exact ENNReal.ofReal_le_ofReal h2
  · rintro ⟨h1, h2⟩
    have h3 : countArrivalTime N k ω ≤ ((b.toNNReal : ℝ≥0) : ℝ≥0∞) := (hle _).2 h2
    have hS : countArrivalTime N k ω ≠ ∞ := ne_top_of_le_ne_top (by simp) h3
    refine ⟨?_, ?_⟩
    · have h4 : ¬ countArrivalTime N k ω ≤ ((a.toNNReal : ℝ≥0) : ℝ≥0∞) := fun h ↦
        absurd ((hle _).1 h) (not_le.2 h1)
      have h5 := (ENNReal.toReal_lt_toReal (by simp) hS).2 (not_le.1 h4)
      rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ ha] at h5
    · have h5 := ENNReal.toReal_mono (by simp) h3
      rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ hb] at h5

/-- **Counts at the endpoints of separated windows.** If the counts `x i` at the left ends and
`y i` at the right ends satisfy `y i ≤ x j` for `i < j`, then "one arrival in each of `m + 1`
windows" says: exactly `i` at the left end and `i + 1` at the right end of the first `m` windows,
`m` at the left end of the last and at least `m + 1` at its right end. -/
lemma counts_iff {m : ℕ} (x y : Fin (m + 1) → ℕ) (hxy : ∀ i j, i < j → y i ≤ x j) :
    (∀ i : Fin (m + 1), x i < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ y i) ↔
      ((∀ i : Fin m, x i.castSucc = i ∧ y i.castSucc = i + 1) ∧ x (Fin.last m) = m) ∧
        m + 1 ≤ y (Fin.last m) := by
  constructor
  · intro h
    have hlow : ∀ i : Fin (m + 1), (i : ℕ) ≤ x i := by
      intro i
      refine Fin.cases (by simp) (fun j ↦ ?_) i
      have h1 := (h j.castSucc).2
      have h2 := hxy j.castSucc j.succ (Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc] at h1
      simpa using h1.trans h2
    have hx : ∀ i : Fin (m + 1), x i = i := fun i ↦
      le_antisymm (Nat.lt_succ_iff.1 (h i).1) (hlow i)
    refine ⟨⟨fun i ↦ ⟨hx _, ?_⟩, hx _⟩, (h (Fin.last m)).2⟩
    have h1 := (h i.castSucc).2
    have h2 := hxy i.castSucc i.succ (Fin.castSucc_lt_succ)
    have h3 := hx i.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h3
    omega
  · rintro ⟨⟨h, hl⟩, hr⟩
    refine Fin.forall_fin_succ'.2 ⟨fun i ↦ ?_, by simp [hl], by simpa using hr⟩
    simp [(h i).1, (h i).2]

/-- **The first `m + 1` arrival times fall in a box of separated windows** `(aᵢ, bᵢ]` with
probability `rateᵐ ∏_{i<m}(bᵢ − aᵢ) · (e^{−rate aₘ} − e^{−rate bₘ})`. -/
theorem IsPoissonProcess.measure_arrivalVector_windowBox (hP : IsPoissonProcess N rate μ)
    (m : ℕ) {a b : Fin (m + 1) → ℝ} (hab : IsSeparated a b) :
    μ (arrivalVector N (m + 1) ⁻¹' windowBox a b) =
      ENNReal.ofReal ((rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
        (Real.exp (-((rate : ℝ) * a (Fin.last m))) -
          Real.exp (-((rate : ℝ) * b (Fin.last m))))) := by
  obtain ⟨ha0, hlt, hsep⟩ := hab
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ (ha0 i).trans (hlt i).le
  have ha' : ∀ i, (((a i).toNNReal : ℝ≥0) : ℝ) = a i := fun i ↦ Real.coe_toNNReal _ (ha0 i)
  have hb' : ∀ i, (((b i).toNNReal : ℝ≥0) : ℝ) = b i := fun i ↦ Real.coe_toNNReal _ (hb0 i)
  have hab' : ∀ i, (a i).toNNReal ≤ (b i).toNNReal := fun i ↦ by
    rw [← NNReal.coe_le_coe, ha', hb']; exact (hlt i).le
  have hsep' : ∀ i j, i < j → (b i).toNNReal ≤ (a j).toNNReal := fun i j hij ↦ by
    rw [← NNReal.coe_le_coe, ha', hb']; exact hsep i j hij
  set A₁ : Set Ω := countWindows N (fun i : Fin m ↦ (a i.castSucc).toNNReal)
      (fun i : Fin m ↦ (b i.castSucc).toNNReal)
    ∩ {ω | N (a (Fin.last m)).toNNReal ω = m} with hA₁def
  have hsub : ∀ i : Fin m, (b i.castSucc).toNNReal ≤ (a (Fin.last m)).toNNReal :=
    fun i ↦ hsep' _ _ (Fin.castSucc_lt_last i)
  have hA₁ : MeasurableSet[hP.filtration (a (Fin.last m)).toNNReal] A₁ :=
    (hP.measurableSet_countWindows (fun i ↦ hab' _) hsub).inter
      (hP.measurableSet_count_eq le_rfl m)
  have hxy : ∀ ω, ∀ i j : Fin (m + 1), i < j →
      N (b i).toNNReal ω ≤ N (a j).toNNReal ω := fun ω i j hij ↦ hP.mono ω (hsep' i j hij)
  have hmem : ∀ ω, arrivalVector N (m + 1) ω ∈ windowBox a b ↔
      ∀ i : Fin (m + 1), N (a i).toNNReal ω < (i : ℕ) + 1 ∧
        (i : ℕ) + 1 ≤ N (b i).toNNReal ω := fun ω ↦ by
    rw [show (arrivalVector N (m + 1) ω ∈ windowBox a b) ↔
      ∀ i, arrivalVector N (m + 1) ω i ∈ Ioc (a i) (b i) from Iff.rfl]
    exact forall_congr' fun i ↦
      toReal_arrivalTime_mem_Ioc_iff (hP.mono ω) (hP.rightCont ω) _ (ha0 i) (hb0 i)
  have hpre : arrivalVector N (m + 1) ⁻¹' windowBox a b =
      A₁ ∩ {ω | m + 1 ≤ N (b (Fin.last m)).toNNReal ω} := by
    ext ω
    rw [Set.mem_preimage, hmem, counts_iff _ _ (hxy ω)]
    exact Iff.rfl
  have hA₁m : MeasurableSet A₁ := hP.filtration.le _ _ hA₁
  have hBm : MeasurableSet {ω | N (b (Fin.last m)).toNNReal ω = m} :=
    hP.measurable _ (measurableSet_singleton m)
  have hdiff : A₁ \ {ω | N (b (Fin.last m)).toNNReal ω = m} =
      A₁ ∩ {ω | m + 1 ≤ N (b (Fin.last m)).toNNReal ω} := by
    ext ω
    have hmo : N (a (Fin.last m)).toNNReal ω ≤ N (b (Fin.last m)).toNNReal ω :=
      hP.mono ω (hab' (Fin.last m))
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : N (a (Fin.last m)).toNNReal ω = m := h1.2
      have h4 : ¬ N (b (Fin.last m)).toNNReal ω = m := h2
      exact ⟨h1, show m + 1 ≤ N (b (Fin.last m)).toNNReal ω by omega⟩
    · rintro ⟨h1, h2⟩
      have h3 : N (a (Fin.last m)).toNNReal ω = m := h1.2
      have h4 : m + 1 ≤ N (b (Fin.last m)).toNNReal ω := h2
      exact ⟨h1, fun h ↦ by
        have h5 : N (b (Fin.last m)).toNNReal ω = m := h
        omega⟩
  have hstay := hP.measure_inter_count_stay (hab' (Fin.last m)) hA₁ (fun ω h ↦ h.2)
  have hμ := hP.measure_countWindows m (fun i : Fin m ↦ (a i.castSucc).toNNReal)
    (fun i : Fin m ↦ (b i.castSucc).toNNReal) (fun i ↦ hab' _)
    (fun i j hij ↦ hsep' _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)) _ hsub
  simp only [ha', hb'] at hstay hμ
  have hsplit := measure_inter_add_sdiff (μ := μ) A₁ hBm
  rw [hdiff, hstay, hA₁def, hμ] at hsplit
  rw [hpre]
  have hP0 : 0 ≤ ∏ i : Fin m, (b i.castSucc - a i.castSucc) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hlt _).le
  have hr0 : 0 ≤ (rate : ℝ) ^ m := pow_nonneg rate.coe_nonneg m
  have hX : 0 ≤ (rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
      Real.exp (-((rate : ℝ) * a (Fin.last m))) := by positivity
  have hE : 0 ≤ Real.exp (-((rate : ℝ) * (b (Fin.last m) - a (Fin.last m)))) :=
    (Real.exp_pos _).le
  have hZ : 0 ≤ (rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
      (Real.exp (-((rate : ℝ) * a (Fin.last m))) -
        Real.exp (-((rate : ℝ) * b (Fin.last m)))) := by
    refine mul_nonneg (mul_nonneg hr0 hP0) (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg ?_)))
    exact mul_le_mul_of_nonneg_left (hlt _).le rate.coe_nonneg
  have e : Real.exp (-((rate : ℝ) * a (Fin.last m))) *
      Real.exp (-((rate : ℝ) * (b (Fin.last m) - a (Fin.last m)))) =
      Real.exp (-((rate : ℝ) * b (Fin.last m))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heq : (rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
        Real.exp (-((rate : ℝ) * a (Fin.last m))) =
      (rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
        Real.exp (-((rate : ℝ) * a (Fin.last m))) *
        Real.exp (-((rate : ℝ) * (b (Fin.last m) - a (Fin.last m)))) +
      (rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
        (Real.exp (-((rate : ℝ) * a (Fin.last m))) -
          Real.exp (-((rate : ℝ) * b (Fin.last m)))) := by
    linear_combination (-((rate : ℝ) ^ m * ∏ i : Fin m, (b i.castSucc - a i.castSucc))) * e
  have key : ENNReal.ofReal ((rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
        Real.exp (-((rate : ℝ) * a (Fin.last m))) *
        Real.exp (-((rate : ℝ) * (b (Fin.last m) - a (Fin.last m))))) +
      μ (A₁ ∩ {ω | m + 1 ≤ N (b (Fin.last m)).toNNReal ω}) =
      ENNReal.ofReal ((rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
        Real.exp (-((rate : ℝ) * a (Fin.last m))) *
        Real.exp (-((rate : ℝ) * (b (Fin.last m) - a (Fin.last m))))) +
      ENNReal.ofReal ((rate : ℝ) ^ m * (∏ i : Fin m, (b i.castSucc - a i.castSucc)) *
        (Real.exp (-((rate : ℝ) * a (Fin.last m))) -
          Real.exp (-((rate : ℝ) * b (Fin.last m))))) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hX hE) hZ, ← heq, ENNReal.ofReal_mul hX]
    exact hsplit
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key

end

section CompoundSum

variable {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **A Poisson process drives a compound Poisson sum at each time**: for a Poisson process `N` of
rate `λ` and i.i.d. claims `X` independent of the count `N t`, the sum `∑_{i < N t} Xᵢ` is the
compound Poisson model of intensity `λ t`. The count's law is the increment law from time `0`. -/
theorem IsPoissonProcess.isCompoundPoisson (hN : IsPoissonProcess N rate μ) (t : ℝ≥0)
    (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hNX : IndepFun (N t) (fun ω i ↦ X i ω) μ) :
    IsCompoundPoisson μ (rate * t) (N t) X where
  hasLaw_N := ⟨(hN.measurable t).aemeasurable, by
    simpa [hN.zero] using hN.map_increment (show (0 : ℝ≥0) ≤ t from zero_le)⟩
  iIndepFun_X := hX
  identDistrib_X := hid
  indepFun_N_X := hNX

/-- **Wald's identity along a Poisson process**: for i.i.d. integrable claims independent of the
count `N t`, `𝔼[∑_{i < N t} Xᵢ] = λ t 𝔼[X₀]`. -/
theorem IsPoissonProcess.integral_compoundSum (hN : IsPoissonProcess N rate μ) (t : ℝ≥0)
    (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hNX : IndepFun (N t) (fun ω i ↦ X i ω) μ) (hint : Integrable (X 0) μ) :
    ∫ ω, compoundSum (N t) X ω ∂μ = rate * t * ∫ ω, X 0 ω ∂μ := by
  simpa only [NNReal.coe_mul] using (hN.isCompoundPoisson t hX hid hNX).integral_compoundSum hint

end CompoundSum

/-! ### Existence -/

/-- The Poisson laws of the parameters `Λ t` form a convolution semigroup. -/
theorem isConvolutionSemigroup_poissonMeasure (Λ : ℝ≥0) :
    IsConvolutionSemigroup fun t ↦ (poissonMeasure (Λ * t)).map (Nat.cast : ℕ → ℝ) where
  isProbabilityMeasure t := inferInstance
  zero := by
    rw [mul_zero, poissonMeasure_zero, Measure.map_dirac' measurable_from_top, Nat.cast_zero]
  conv s t := by rw [map_cast_poissonMeasure_conv, mul_add]

/-- **A path of counts from its values on a dense set of times**: let `n t` be the infimum of the
values `m u` at the later times `u` of a dense set `D`. Then `n` is nondecreasing, and `n t` is the
value of `m` at some later time in `D`. -/
theorem monotone_iInf_later_nat {D : Set ℝ≥0} (hD : Dense D) (m : ℝ≥0 → ℕ) {n : ℝ≥0 → ℕ}
    (hn : n = fun t ↦ ⨅ u : {u // u ∈ D ∧ t < u}, m u) :
    Monotone n ∧ (∀ t, ∀ r ∈ D, t < r → n t ≤ m r) ∧ ∀ t, ∃ u ∈ D, t < u ∧ m u = n t := by
  have hne (t : ℝ≥0) : Nonempty {u // u ∈ D ∧ t < u} := by
    obtain ⟨u, hu, htu⟩ := hD.exists_gt t
    exact ⟨u, hu, htu⟩
  refine ⟨fun s t hst ↦ ?_, fun t r hr htr ↦ ?_, fun t ↦ ?_⟩
  · rw [hn]
    exact le_ciInf fun u ↦ ciInf_le (OrderBot.bddBelow _)
      (⟨u, u.2.1, hst.trans_lt u.2.2⟩ : {u // u ∈ D ∧ s < u})
  · rw [hn]
    exact ciInf_le (OrderBot.bddBelow _) (⟨r, hr, htr⟩ : {u // u ∈ D ∧ t < u})
  · obtain ⟨u, hu⟩ := Nat.sInf_mem (range_nonempty fun u : {u // u ∈ D ∧ t < u} ↦ m u)
    exact ⟨u, u.2.1, u.2.2, hu.trans (congrFun hn t).symm⟩

/-- **There is a Poisson process of every rate `Λ`**, with nondecreasing right-continuous paths from
`0` for every outcome. -/
theorem exists_isPoissonProcess (Λ : ℝ≥0) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (N : ℝ≥0 → (ℝ≥0 → ℝ) → ℕ),
      IsProbabilityMeasure P ∧ IsPoissonProcess N Λ P := by
  obtain ⟨P, hP, hind, hlaw⟩ := exists_hasIndepIncrements (isConvolutionSemigroup_poissonMeasure Λ)
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hXm (s t : ℝ≥0) : Measurable fun ω : ℝ≥0 → ℝ ↦ ω t - ω s := by fun_prop
  -- the increments are natural numbers
  have hnat {s t : ℝ≥0} (hst : s ≤ t) : ∀ᵐ ω ∂P, ∃ k : ℕ, ω t - ω s = (k : ℝ) := by
    refine ae_of_ae_map (hXm s t).aemeasurable (p := fun x ↦ ∃ k : ℕ, x = (k : ℝ)) ?_
    rw [(hlaw s t hst).map_eq]
    refine (ae_map_iff measurable_from_top.aemeasurable ?_).2 (.of_forall fun k ↦ ⟨k, rfl⟩)
    have : {x : ℝ | ∃ k : ℕ, x = (k : ℝ)} = range (Nat.cast : ℕ → ℝ) := by
      ext x
      simp [eq_comm]
    rw [this]
    exact (countable_range _).measurableSet
  -- the infimum over the later times in a countable dense set
  set m : ℝ≥0 → (ℝ≥0 → ℝ) → ℕ := fun u ω ↦ ⌊ω u - ω 0⌋₊ with hm
  set K : ℝ≥0 → (ℝ≥0 → ℝ) → ℕ := fun t ω ↦ ⨅ u : {u // u ∈ D ∧ t < u}, m u ω with hK
  have hKp (ω : ℝ≥0 → ℝ) := monotone_iInf_later_nat hD (m · ω) (n := (K · ω)) rfl
  have hKm (t : ℝ≥0) : Measurable (K t) := by
    have : Countable {u // u ∈ D ∧ t < u} := (hDc.mono (inter_subset_left (t := Ioi t))).to_subtype
    exact Measurable.iInf fun u ↦ Nat.measurable_floor.comp (hXm 0 u)
  have hKX (t : ℝ≥0) : ∀ᵐ ω ∂P, (K t ω : ℝ) = ω t - ω 0 := by
    obtain ⟨u, -, hu, hut⟩ := hD.exists_seq_strictAnti_tendsto t
    refine tendstoInMeasure_ae_unique (u := atTop) (f := fun i ω ↦ ω (u i) - ω 0)
      (tendstoInMeasure_of_tendsto_ae (fun i ↦ (hXm 0 (u i)).aestronglyMeasurable) ?_) ?_
    · -- the values at the times `u i` are in the end equal to the infimum
      have h1 : ∀ᵐ ω ∂P, ∀ r ∈ D, ∀ s ∈ D, r ≤ s → ∃ k : ℕ, ω s - ω r = (k : ℝ) :=
        (ae_ball_iff hDc).2 fun r _ ↦ (ae_ball_iff hDc).2 fun s _ ↦ by
          by_cases h : r ≤ s
          · filter_upwards [hnat h] with ω h1 _ using h1
          · exact .of_forall fun ω h1 ↦ absurd h1 h
      have h2 : ∀ᵐ ω ∂P, ∀ r ∈ D, ∃ k : ℕ, ω r - ω 0 = (k : ℝ) :=
        (ae_ball_iff hDc).2 fun r _ ↦ hnat zero_le
      filter_upwards [h1, h2] with ω h1 h2
      obtain ⟨v, hv, htv, h4⟩ := (hKp ω).2.2 t
      refine tendsto_const_nhds.congr' ((hut.eventually_lt_const htv).mono fun i hi ↦ ?_)
      obtain ⟨a, ha⟩ := h2 (u i) (hu i).2
      obtain ⟨c, hc⟩ := h1 (u i) (hu i).2 v hv hi.le
      have h5 : m (u i) ω = a := by simp [hm, ha]
      have h6 : m v ω = a + c := by
        rw [hm]
        simp only
        rw [show ω v - ω 0 = ((a + c : ℕ) : ℝ) by push_cast; linarith, Nat.floor_natCast]
      have h7 := (hKp ω).2.1 t (u i) (hu i).2 (hu i).1
      simp only [ha]
      exact congrArg _ (by lia)
    · -- the process is continuous in probability
      have h1 (i : ℕ) : P {ω | ω (u i) - ω t ≠ 0}
          = 1 - ENNReal.ofReal (Real.exp (-((Λ * (u i - t) : ℝ≥0) : ℝ))) := by
        have h2 : P ((fun ω ↦ ω (u i) - ω t) ⁻¹' {0})
            = ENNReal.ofReal (Real.exp (-((Λ * (u i - t) : ℝ≥0) : ℝ))) := by
          rw [← Measure.map_apply (hXm t (u i)) (measurableSet_singleton _),
            (hlaw t (u i) (hu i).1.le).map_eq,
            Measure.map_apply measurable_from_top (measurableSet_singleton _),
            show (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} by ext k; simp, poissonMeasure_singleton]
          simp
        rw [← h2, ← prob_compl_eq_one_sub (hXm t (u i) (measurableSet_singleton _))]
        rfl
      have h2 : Tendsto (fun i ↦ P {ω | ω (u i) - ω t ≠ 0}) atTop (𝓝 0) := by
        simp only [h1]
        have h3 : Continuous fun v : ℝ≥0 ↦
            1 - ENNReal.ofReal (Real.exp (-((Λ * (v - t) : ℝ≥0) : ℝ))) :=
          (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
            (ENNReal.continuous_ofReal.comp (by fun_prop))
        have h4 := (h3.tendsto t).comp hut
        rwa [tsub_self, mul_zero, NNReal.coe_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
          tsub_self] at h4
      refine fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω h3 ↦ ?_
      have h4 : ω (u i) - ω 0 = ω t - ω 0 := by linarith
      simp only [mem_ofPred_eq, h4, edist_self] at hω
      exact hε.not_ge hω
  -- the process and its increments
  have hinc {s t : ℝ≥0} (hst : s ≤ t) :
      (fun ω ↦ ⌊(ω t - ω 0) - (ω s - ω 0)⌋₊) =ᵐ[P] fun ω ↦ (K t ω - K 0 ω) - (K s ω - K 0 ω) := by
    filter_upwards [hKX 0, hKX s, hKX t] with ω h0 h1 h2
    have h3 : K 0 ω = 0 := by simpa using h0
    rw [← h1, ← h2, h3, ← Nat.cast_sub ((hKp ω).1 hst), Nat.floor_natCast, tsub_zero, tsub_zero]
  refine ⟨P, fun t ω ↦ K t ω - K 0 ω, hP, fun t ↦ (hKm t).sub (hKm 0), fun ω ↦ tsub_self _,
    fun ω s t hst ↦ tsub_le_tsub_right ((hKp ω).1 hst) _, fun ω t ↦ ?_, fun n t ht ↦ ?_,
    fun s t hst ↦ ?_⟩
  · obtain ⟨u, hu, htu, h1⟩ := (hKp ω).2.2 t
    refine tendsto_const_nhds.congr' (mem_of_superset (Ico_mem_nhdsGE htu) fun r hr ↦ ?_)
    have h2 : K r ω = K t ω :=
      (((hKp ω).2.1 r u hu hr.2).trans_eq h1).antisymm ((hKp ω).1 hr.1)
    simp only [mem_ofPred_eq, h2]
  · exact ((hind n t ht).comp (fun _ ↦ Nat.floor) fun _ ↦ Nat.measurable_floor).congr
      fun i ↦ hinc (ht (Fin.castSucc_le_succ i))
  · rw [← Measure.map_congr (hinc hst)]
    simp only [sub_sub_sub_cancel_right]
    change P.map (Nat.floor ∘ fun ω ↦ ω t - ω s) = _
    rw [← Measure.map_map Nat.measurable_floor (hXm s t), (hlaw s t hst).map_eq,
      Measure.map_map Nat.measurable_floor measurable_from_top]
    convert Measure.map_id using 2
    ext k
    simp

end MathFinLib
