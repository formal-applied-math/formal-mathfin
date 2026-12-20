/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Jumps.CompoundPoissonMoments
public import MathFinLib.Probability.Laws.ArrivalCone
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
law of the arrival times, in `PoissonInterarrivalIID.lean`.

## Main definitions

* `MathFinLib.IsPoissonProcess`: the counting process with Poisson increments.
* `MathFinLib.countArrivalTime`: `S_k = inf {t | N_t ≥ k}`, valued in `[0, ∞]`.
* `MathFinLib.arrivalVector`: the vector of the first `n` arrival times.

## Main results

* `MathFinLib.countArrivalTime_le_iff`: `{S_k ≤ t} = {N_t ≥ k}`, by right-continuity.
* `MathFinLib.IsPoissonProcess.measure_arrivalVector_windowBox`: the probability that the first
  `n + 1` arrival times fall in a separated box.
* `MathFinLib.IsPoissonProcess.isCompoundPoisson`,
  `MathFinLib.IsPoissonProcess.integral_compoundSum`:
  at a fixed time `t`, i.i.d. claims independent of the count `N_t` give a compound Poisson sum of
  intensity `λ t`, so `𝔼[∑_{i < N_t} Xᵢ] = λ t 𝔼[X₀]` (Wald's identity along the process).

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 3.3.6

## Tags

Poisson process, counting process, arrival times, independent increments, natural filtration,
MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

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
  show iIndepFun (fun (i : Fin n) ω ↦ (N (t i.succ) ω : ℝ) - N (t i.castSucc) ω) μ
  rw [hfun]
  exact h

/-- **The natural filtration of the counting process** (of its real-valued version, the form the
library's independence-from-the-past results take). -/
noncomputable def IsPoissonProcess.filtration (hP : IsPoissonProcess N rate μ) :
    Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω ↦ (N t ω : ℝ)) fun t ↦ (hP.measurable_cast t).stronglyMeasurable

lemma IsPoissonProcess.measurableSet_count_eq (hP : IsPoissonProcess N rate μ) {r s : ℝ≥0}
    (hrs : r ≤ s) (v : ℕ) : MeasurableSet[hP.filtration s] {ω | N r ω = v} := by
  have h1 : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (N r ω : ℝ)) inferInstance]
      {ω | N r ω = v} :=
    ⟨{(v : ℝ)}, measurableSet_singleton _, by ext ω; simp⟩
  exact (le_iSup₂ (f := fun j (_ : j ≤ s) ↦
    MeasurableSpace.comap (fun ω ↦ (N j ω : ℝ)) inferInstance) r hrs) _ h1

/-- **The one-step formula.** An event `A` of the past up to `s` on which `N s = v` is independent
of the increment `N t − N s`: `P(A ∩ {N t = v + j}) = P(A) · Poisson(rate (t − s)){j}`. -/
lemma IsPoissonProcess.measure_inter_count_eq [IsProbabilityMeasure μ]
    (hP : IsPoissonProcess N rate μ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hP.filtration s] A) {v : ℕ} (hAv : ∀ ω ∈ A, N s ω = v) (j : ℕ) :
    μ (A ∩ {ω | N t ω = v + j}) = μ A * poissonMeasure (rate * (t - s)) {j} := by
  have hind := indep_increment_natural (X := fun t ω ↦ (N t ω : ℝ)) (P := μ) hP.measurable_cast
    (by funext ω; simp [hP.zero ω]) hP.hasIndepIncrements_cast hst
  have hΔ : (fun ω ↦ N t ω - N s ω) ⁻¹' {j} = (fun ω ↦ (N t ω : ℝ) - N s ω) ⁻¹' {(j : ℝ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← Nat.cast_sub (hP.mono ω hst), Nat.cast_inj]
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
  rw [hset, (Indep_iff _ _ μ).1 hind _ _ ⟨{(j : ℝ)}, measurableSet_singleton _, hΔ.symm⟩ hA,
    ← hP.map_increment hst, Measure.map_apply hmeasΔ (measurableSet_singleton j)]
  exact mul_comm _ _

/-- **No arrival in `(s, t]`**: `P(A ∩ {N t = v}) = P(A) e^{−rate (t − s)}`. -/
lemma IsPoissonProcess.measure_inter_count_stay [IsProbabilityMeasure μ]
    (hP : IsPoissonProcess N rate μ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hP.filtration s] A) {v : ℕ} (hAv : ∀ ω ∈ A, N s ω = v) :
    μ (A ∩ {ω | N t ω = v}) = μ A * ENNReal.ofReal (Real.exp (-((rate : ℝ) * ((t : ℝ) - s)))) := by
  have h := hP.measure_inter_count_eq hst hA hAv 0
  simpa [poissonMeasure_singleton, NNReal.coe_sub hst] using h

/-- **Exactly one arrival in `(s, t]`**: `P(A ∩ {N t = v + 1}) = P(A) · e^{−x} x` with
`x = rate (t − s)`. -/
lemma IsPoissonProcess.measure_inter_count_jump [IsProbabilityMeasure μ]
    (hP : IsPoissonProcess N rate μ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hP.filtration s] A) {v : ℕ} (hAv : ∀ ω ∈ A, N s ω = v) :
    μ (A ∩ {ω | N t ω = v + 1}) = μ A * ENNReal.ofReal
      (Real.exp (-((rate : ℝ) * ((t : ℝ) - s))) * ((rate : ℝ) * ((t : ℝ) - s))) := by
  have h := hP.measure_inter_count_eq hst hA hAv 1
  simpa [poissonMeasure_singleton, NNReal.coe_sub hst] using h

lemma IsPoissonProcess.measure_count_eq_zero [IsProbabilityMeasure μ]
    (hP : IsPoissonProcess N rate μ) (t : ℝ≥0) :
    μ {ω | N t ω = 0} = ENNReal.ofReal (Real.exp (-((rate : ℝ) * t))) := by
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
theorem IsPoissonProcess.measure_countWindows [IsProbabilityMeasure μ]
    (hP : IsPoissonProcess N rate μ) :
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

variable [IsProbabilityMeasure μ]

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

end MathFinLib
