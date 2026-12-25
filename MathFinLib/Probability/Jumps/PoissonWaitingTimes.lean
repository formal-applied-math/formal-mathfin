/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
public import MathFinLib.Probability.Laws.ExponentialClock
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent exponential waiting times give a Poisson process

Let `ξ₀, ξ₁, …` be independent waiting times with the exponential law of rate `r > 0`, and let `N_t`
be the number of arrivals by time `t` (`IsArrivalCount`). Then `N` is a Poisson process of rate `r`.
The converse, that the interarrival times of a Poisson process are independent and exponential, is
`IsPoissonProcess.interarrival_iid`; together they are an equivalence.

The proof compares laws. There is a Poisson process `N⁰` of rate `r` on some probability space
(`exists_isPoissonProcess`). It counts the arrivals of its own interarrival times, which have the
law of `ξ`. So `N` and `N⁰` are, for all times at once and up to a null set, the same measurable
function of sequences with the same law, and the paths of `N` and `N⁰` have the same law. The
independence of the increments and their laws depend on the law of the path only
(`IsPoissonProcess.of_map_path_eq`). No integral over a simplex is computed.

`IsPoissonProcess` asks that every path starts at `0`, is nondecreasing and is right-continuous,
while `IsArrivalCount` holds outside a null set. So the statement is about a version: a Poisson
process `N'` for the given σ-algebra, equal to `N` for all times at once almost surely
(`IsArrivalCount.exists_isPoissonProcess`). If the paths of `N` have the three properties and each
`N_t` is measurable, then `N` itself is a Poisson process (`IsArrivalCount.isPoissonProcess`).

## Main results

* `IsArrivalCount.map_path_eq`: the law of the path of a count depends only on the laws of the
  independent waiting times.
* `exists_countingPath_ae_eq`: a process whose paths are counting paths almost surely has a version
  whose paths are counting paths for every outcome.
* `IsArrivalCount.exists_isPoissonProcess`, `IsArrivalCount.isPoissonProcess`: the arrivals of
  independent exponential waiting times are a Poisson process.
* `isArrivalCount_arrivalCount`: independent exponential waiting times have such a count, namely
  `arrivalCount ξ`.
* `exists_isArrivalCount_iff`: a process counts the arrivals of some independent exponential waiting
  times if and only if it is almost surely equal to a Poisson process, for all times at once.
* `isPoissonProcess_iff_interarrival`: a counting process with the right paths is a Poisson process
  if and only if its interarrival times are independent and exponential.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Theorem 7.2
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 3.3.5 and Proposition 3.3.6

## Tags

Poisson process, waiting times, interarrival times, exponential distribution, arrival times,
counting process, renewal process, MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  {μ' : Measure Ω'} {ξ : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {N' : ℝ≥0 → Ω' → ℕ} {r : ℝ≥0}

/-! ### The path of a count -/

/-- **The law of the path of a count** depends on the law of the waiting times only: for independent
waiting times with laws `ν i`, it is the image of the product of the `ν i` under `arrivalCount`. -/
theorem IsArrivalCount.map_path_eq {ν : ℕ → Measure ℝ} (hN : IsArrivalCount ξ N μ)
    (hind : iIndepFun ξ μ) (hlaw : ∀ i, HasLaw (ξ i) (ν i) μ) :
    μ.map (fun ω t ↦ N t ω) =
      (Measure.infinitePi ν).map fun x t ↦ arrivalCount (fun i (y : ℕ → ℝ) ↦ y i) t x := by
  have h1 : HasLaw (fun ω i ↦ ξ i ω) (Measure.infinitePi ν) μ :=
    iIndepFun.hasLaw_infinitePi hlaw hind
      (aemeasurable_pi_iff.2 fun i ↦ (hlaw i).aemeasurable)
  have h2 : Measurable fun (x : ℕ → ℝ) t ↦ arrivalCount (fun i (y : ℕ → ℝ) ↦ y i) t x :=
    measurable_pi_iff.2 fun t ↦ measurable_arrivalCount (fun i ↦ measurable_pi_apply i) t
  rw [← h1.map_eq, AEMeasurable.map_map_of_aemeasurable h2.aemeasurable h1.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hN.ae_eq_arrivalCount] with ω h
  exact funext h

/-- **The path of a count at one outcome**: if `k ≤ n t` holds exactly when the `k`-th arrival time
is at most `t`, and the first arrival is after time `0`, then the count `n` starts at `0`, is
nondecreasing and is right-continuous. -/
private lemma countingPath_of_le_iff {n : ℝ≥0 → ℕ} {ω : Ω}
    (h : ∀ (t : ℝ≥0) k, k ≤ n t ↔ arrivalTime ξ k ω ≤ t) (h1 : 0 < arrivalTime ξ 1 ω) :
    n 0 = 0 ∧ Monotone n ∧ ∀ t, ContinuousWithinAt n (Ici t) t := by
  have hmono : Monotone n := fun s t hst ↦ (h t _).2 (((h s _).1 le_rfl).trans (mod_cast hst))
  refine ⟨?_, hmono, fun t ↦ ?_⟩
  · by_contra h2
    exact h1.not_ge (by simpa using (h 0 1).1 (Nat.one_le_iff_ne_zero.2 h2))
  · have h2 : (t : ℝ) < arrivalTime ξ (n t + 1) ω := not_le.1 fun h3 ↦
      (Nat.lt_succ_self _).not_ge ((h t _).2 h3)
    have h3 : ∀ᶠ s : ℝ≥0 in 𝓝[≥] t, n s = n t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (NNReal.continuous_coe.continuousAt.eventually_lt_const h2)] with s hs hs'
      refine (hmono hs).antisymm' (Nat.lt_succ_iff.1 (not_le.1 fun h4 ↦ ?_))
      exact hs'.not_ge ((h s _).1 h4)
    exact (tendsto_const_nhds (x := n t)).congr' (h3.mono fun _ h ↦ h.symm)

/-- **Counting paths for every outcome.** If the paths of `M` start at `0`, are nondecreasing and
right-continuous almost surely, there is a process with such paths for every outcome that is almost
surely equal to `M` for all times at once. -/
theorem exists_countingPath_ae_eq {M : ℝ≥0 → Ω → ℕ} (hm : ∀ t, Measurable (M t))
    (h : ∀ᵐ ω ∂μ, M 0 ω = 0 ∧ (Monotone fun t ↦ M t ω) ∧
      ∀ t, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t) :
    ∃ K : ℝ≥0 → Ω → ℕ, (∀ t, Measurable (K t)) ∧ (∀ ω, K 0 ω = 0) ∧
      (∀ ω, Monotone fun t ↦ K t ω) ∧ (∀ ω t, ContinuousWithinAt (fun s ↦ K s ω) (Ici t) t) ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω = K t ω := by
  obtain ⟨R, hR, hRm, hRp⟩ := h.exists_measurable_mem
  refine ⟨fun t ↦ R.indicator (M t), fun t ↦ (hm t).indicator hRm, fun ω ↦ ?_, fun ω ↦ ?_,
    fun ω t ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ R
    · simpa [hω] using (hRp ω hω).1
    · simp [hω]
  · by_cases hω : ω ∈ R
    · simpa [hω] using (hRp ω hω).2.1
    · simpa [hω] using monotone_const
  · by_cases hω : ω ∈ R
    · simpa [hω] using (hRp ω hω).2.2 t
    · simpa [hω] using continuousWithinAt_const
  · filter_upwards [hR] with ω hω t
    rw [indicator_of_mem hω]

/-! ### Exponential waiting times -/

/-- **Independent exponential waiting times give a Poisson process.** Let `ξ` be independent with
the exponential law of rate `r > 0` and let `N` count their arrivals (`IsArrivalCount`). Then there
is a Poisson process of rate `r`, measurable for the given σ-algebra, which is almost surely equal
to `N` for all times at once. -/
theorem IsArrivalCount.exists_isPoissonProcess (hN : IsArrivalCount ξ N μ) (hr : 0 < r)
    (hind : iIndepFun ξ μ) (hlaw : ∀ i, HasLaw (ξ i) (expMeasure r) μ) :
    ∃ K : ℝ≥0 → Ω → ℕ, IsPoissonProcess K r μ ∧ ∀ᵐ ω ∂μ, ∀ t, N t ω = K t ω := by
  -- a measurable version of the waiting times
  let ζ (i : ℕ) : Ω → ℝ := (hlaw i).aemeasurable.mk (ξ i)
  have hζ (i : ℕ) : Measurable (ζ i) := (hlaw i).aemeasurable.measurable_mk
  have hNζ : ∀ᵐ ω ∂μ, ∀ t, N t ω = arrivalCount ζ t ω := by
    filter_upwards [hN.ae_eq_arrivalCount, ae_all_iff.2 fun i ↦ (hlaw i).aemeasurable.ae_eq_mk]
      with ω h1 h2 t
    simp only [h1, arrivalCount, arrivalTime, h2, ζ]
  have hpos : ∀ᵐ ω ∂μ, 0 < ξ 0 ω :=
    ae_of_ae_map (hlaw 0).aemeasurable ((hlaw 0).map_eq ▸ ae_expMeasure_pos (NNReal.coe_pos.2 hr))
  obtain ⟨K, hKm, hK0, hKmono, hKrc, hK⟩ := exists_countingPath_ae_eq (μ := μ)
    (measurable_arrivalCount hζ) <| by
      filter_upwards [hN, hNζ, hpos] with ω h1 h2 h3
      simp only [← h2]
      exact countingPath_of_le_iff h1 (by simpa [arrivalTime] using h3)
  have hNK : ∀ᵐ ω ∂μ, ∀ t, N t ω = K t ω := by
    filter_upwards [hNζ, hK] with ω h1 h2 t
    rw [h1, h2]
  obtain ⟨P, N₀, hP, hN₀⟩ := MathFinLib.exists_isPoissonProcess r
  refine ⟨K, hN₀.of_map_path_eq hKm hK0 hKmono hKrc ?_, hNK⟩
  have hKc : IsArrivalCount ξ K μ := by
    filter_upwards [hN, hNK] with ω h1 h2 t n
    rw [← h2, h1]
  obtain ⟨h1, h2⟩ := hN₀.interarrival_iid hr
  rw [hKc.map_path_eq hind hlaw, (hN₀.isArrivalCount hr).map_path_eq h1 fun k ↦
    ⟨(measurable_interarrival hN₀ k).aemeasurable, h2 k⟩]

/-- **Exponential arrivals do not accumulate**: independent waiting times `ξ` with the exponential
law of rate `r > 0` are counted by `arrivalCount ξ`. This is the case of the mean `1 / r` of
`isArrivalCount_arrivalCount_of_iid`. -/
theorem isArrivalCount_arrivalCount (hr : 0 < r) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, HasLaw (ξ i) (expMeasure r) μ) : IsArrivalCount ξ (arrivalCount ξ) μ := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hmean : 0 < ∫ ω, ξ 0 ω ∂μ := by
    have h : ∫ x, x ∂expMeasure r = 1 / r := integral_id_expMeasure hr'
    rw [(hlaw 0).integral_eq, h]
    positivity
  refine isArrivalCount_arrivalCount_of_iid (.of_integral_ne_zero hmean.ne') hmean
    (fun i j hij ↦ hind.indepFun hij) (fun i ↦ (hlaw i).identDistrib (hlaw 0)) ?_
  exact ae_of_ae_map (hlaw 0).aemeasurable
    ((hlaw 0).map_eq ▸ (ae_expMeasure_pos hr').mono fun _ h ↦ h.le)

/-- **Independent exponential waiting times give a Poisson process**, for a count with the right
paths: if each `N t` is measurable and every path starts at `0`, is nondecreasing and is
right-continuous, then the count `N` of the arrivals of independent waiting times with the
exponential law of rate `r > 0` is a Poisson process of rate `r`. -/
theorem IsArrivalCount.isPoissonProcess (hN : IsArrivalCount ξ N μ) (hr : 0 < r)
    (hind : iIndepFun ξ μ) (hlaw : ∀ i, HasLaw (ξ i) (expMeasure r) μ)
    (hm : ∀ t, Measurable (N t)) (h0 : ∀ ω, N 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ N t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) : IsPoissonProcess N r μ := by
  obtain ⟨K, hK, hNK⟩ := hN.exists_isPoissonProcess hr hind hlaw
  refine hK.of_map_path_eq hm h0 hmono hrc (Measure.map_congr ?_)
  filter_upwards [hNK] with ω h
  exact funext h

/-- **Poisson processes are the counts of independent exponential waiting times**: for a rate
`r > 0`, a process counts the arrivals of some independent waiting times with the exponential law of
rate `r` if and only if it is almost surely equal to a Poisson process of rate `r`, for all times at
once. -/
theorem exists_isArrivalCount_iff (hr : 0 < r) :
    (∃ ξ : ℕ → Ω → ℝ, iIndepFun ξ μ ∧ (∀ i, HasLaw (ξ i) (expMeasure r) μ) ∧
      IsArrivalCount ξ N μ) ↔
      ∃ K : ℝ≥0 → Ω → ℕ, IsPoissonProcess K r μ ∧ ∀ᵐ ω ∂μ, ∀ t, N t ω = K t ω := by
  refine ⟨fun ⟨ξ, hind, hlaw, hN⟩ ↦ hN.exists_isPoissonProcess hr hind hlaw, ?_⟩
  rintro ⟨K, hK, hNK⟩
  obtain ⟨h1, h2⟩ := hK.interarrival_iid hr
  refine ⟨interarrival K, h1, fun k ↦ ⟨(measurable_interarrival hK k).aemeasurable, h2 k⟩, ?_⟩
  filter_upwards [hK.isArrivalCount hr, hNK] with ω h3 h4 t n
  rw [h4, h3]

/-- **Poisson processes and their interarrival times.** Let each `N t` be measurable and let every
path start at `0`, be nondecreasing and right-continuous. For a rate `r > 0`, `N` is a Poisson
process of rate `r` if and only if its interarrival times are independent with the exponential law
of rate `r`. -/
theorem isPoissonProcess_iff_interarrival (hr : 0 < r)
    (hm : ∀ t, Measurable (N t)) (h0 : ∀ ω, N 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ N t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) :
    IsPoissonProcess N r μ ↔
      iIndepFun (interarrival N) μ ∧ ∀ k, HasLaw (interarrival N k) (expMeasure r) μ := by
  refine ⟨fun hN ↦ ?_, fun ⟨hind, hlaw⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hN.interarrival_iid hr
    exact ⟨h1, fun k ↦ ⟨(measurable_interarrival hN k).aemeasurable, h2 k⟩⟩
  · refine (isArrivalCount_interarrival hmono hrc (ae_all_iff.2 fun k ↦ ?_)).isPoissonProcess hr
      hind hlaw hm h0 hmono hrc
    exact ae_of_ae_map (hlaw k).aemeasurable
      ((hlaw k).map_eq ▸ ae_expMeasure_pos (NNReal.coe_pos.2 hr))

end MathFinLib
