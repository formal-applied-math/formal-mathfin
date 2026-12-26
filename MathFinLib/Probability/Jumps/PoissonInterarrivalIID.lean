/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Jumps.PoissonArrivals
public import MathFinLib.Probability.Jumps.PoissonCounting
public import MathFinLib.Probability.Laws.ExpPartialSums

/-!
# The interarrival times of a Poisson process are i.i.d. exponential

For a Poisson process `N` of rate `λ > 0` (`IsPoissonProcess`), the arrival times
`S_k = inf {t | N_t ≥ k}` have the law of the partial sums of i.i.d. `Exp(λ)` variables: both the
law of `(S₁, …, S_n)` and the law of the partial sums `(T₁, T₁ + T₂, …)` of i.i.d. `Exp(λ)`
variables give the same mass to every box of separated windows (`measure_arrivalVector_windowBox`
and `pi_expMeasure_cumsum_windowBox`), and such boxes determine a law carried by the arrival
cone (`ext_of_windowBox`). Undoing the partial sums by the inverse linear map `diffs` gives that
the interarrival times `T_k = S_{k+1} − S_k` are i.i.d. `Exp(λ)`.

No strong Markov property and no joint density is used. The unit-jump property of the paths
and the finiteness of the arrival times are not hypotheses: they follow, because the law of the
interarrival vector charges only positive finite values. For the jumps this is
`IsPoissonProcess.ae_le_leftLim_add_one`: a jump of size two or more would be an interarrival time
equal to `0`.

## Main definitions

* `MathFinLib.interarrival`: `T_k = S_{k+1} − S_k`, the `k`-th interarrival time (`k ≥ 0`, with
  `S₀ = 0`).

## Main results

* `MathFinLib.IsPoissonProcess.map_arrivalVector`: the law of the first `m + 1` arrival times is the
  law of the partial sums of `m + 1` i.i.d. `Exp(λ)` variables.
* `MathFinLib.IsPoissonProcess.iIndepFun_interarrival`: the interarrival times are independent.
* `MathFinLib.IsPoissonProcess.map_interarrival`: each interarrival time is `Exp(λ)`.
* `MathFinLib.isArrivalCount_interarrival`: a counting process with positive interarrival times
  counts their arrivals.
* `MathFinLib.IsPoissonProcess.isArrivalCount`: a Poisson process counts the arrivals of its own
  interarrival times.
* `MathFinLib.IsPoissonProcess.map_arrivalTime_interarrival`: the `n`-th arrival time has the Erlang
  law.
* `MathFinLib.IsPoissonProcess.ae_le_leftLim_add_one`: almost surely all jumps have size one.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 3.3.6

## Tags

Poisson process, interarrival times, exponential distribution, independence, arrival times,
MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} {μ : Measure Ω}

/-- **The `k`-th interarrival time** `T_k = S_{k+1} − S_k` of a counting process (real-valued,
with `S₀ = 0`). -/
noncomputable def interarrival (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  (countArrivalTime N (k + 1) ω).toReal - (countArrivalTime N k ω).toReal

lemma measurable_interarrival (hP : IsPoissonProcess N rate μ) (k : ℕ) :
    Measurable (interarrival N k) :=
  (ENNReal.measurable_toReal.comp (measurable_arrivalTime hP _)).sub
    (ENNReal.measurable_toReal.comp (measurable_arrivalTime hP _))

/-- A random element independent of the count path is independent of the whole
sequence of interarrival times. -/
theorem IsPoissonProcess.indepFun_interarrival (hN : IsPoissonProcess N rate μ)
    {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hind : IndepFun (fun ω t ↦ N t ω) X μ) :
    IndepFun (fun ω k ↦ interarrival N k ω) X μ := by
  refine indep_of_indep_of_le_left hind ?_
  let F := MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance
  have hm : Measurable[F] (fun ω t ↦ N t ω) := measurable_iff_comap_le.mpr le_rfl
  have ht : ∀ t, Measurable[F] (N t) := fun t ↦ (measurable_pi_apply t).comp hm
  have ha := hN.measurable_arrivalTime_of_measurable ht
  exact measurable_iff_comap_le.mp (Measurable.of_eval fun k ↦
    (ENNReal.measurable_toReal.comp (ha (k + 1))).sub (ENNReal.measurable_toReal.comp (ha k)))

/-- The partial sums of the interarrival times are the arrival times. -/
lemma cumsum_interarrival (m : ℕ) (ω : Ω) :
    cumsum (fun j : Fin (m + 1) ↦ interarrival N j ω) = arrivalVector N (m + 1) ω := by
  funext i
  have := cumsum_telescope (fun k ↦ (countArrivalTime N k ω).toReal) m i
  simpa [interarrival, arrivalVector, countArrivalTime_zero] using this

/-- **A counting process counts the arrivals of its own interarrival times** if these are almost
surely positive and the paths are nondecreasing and right-continuous. -/
theorem isArrivalCount_interarrival (hmono : ∀ ω, Monotone fun t ↦ N t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t)
    (hpos : ∀ᵐ ω ∂μ, ∀ k, 0 < interarrival N k ω) : IsArrivalCount (interarrival N) N μ := by
  filter_upwards [hpos] with ω hω t n
  -- a missing arrival would give a nonpositive interarrival time after taking `toReal`
  have hf : countArrivalTime N n ω ≠ ⊤ := by
    cases n with
    | zero => simp [countArrivalTime_zero]
    | succ n =>
      intro h
      have he := hω n
      rw [interarrival, h, ENNReal.toReal_top, zero_sub] at he
      exact (neg_nonpos.mpr ENNReal.toReal_nonneg).not_gt he
  have hs : arrivalTime (interarrival N) n ω = (countArrivalTime N n ω).toReal := by
    unfold arrivalTime interarrival
    rw [Finset.sum_range_sub (fun j ↦ (countArrivalTime N j ω).toReal), countArrivalTime_zero,
      ENNReal.toReal_zero, sub_zero]
  rw [hs, ← countArrivalTime_le_iff (hmono ω) (hrc ω)]
  exact (ENNReal.toReal_le_toReal hf (ENNReal.coe_ne_top : (t : ℝ≥0∞) ≠ ⊤)).symm

/-- **The first `m + 1` arrival times of a Poisson process of rate `λ` have the law of the
partial sums of `m + 1` i.i.d. `Exp(λ)` variables.** -/
theorem IsPoissonProcess.map_arrivalVector (hP : IsPoissonProcess N rate μ) (hr : 0 < rate)
    (m : ℕ) :
    μ.map (arrivalVector N (m + 1)) =
      (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure (rate : ℝ)).map cumsum := by
  have := hP.isProbabilityMeasure
  have hr' : (0 : ℝ) < rate := hr
  have := isProbabilityMeasure_expMeasure hr'
  refine ext_of_windowBox ?_ fun a b hab ↦ ?_
  · rw [Measure.map_apply measurable_cumsum measurableSet_arrivalCone]
    exact pi_expMeasure_cumsum_mem_arrivalCone hr' _
  · rw [Measure.map_apply (measurable_arrivalVector hP _) (measurableSet_windowBox a b),
      hP.measure_arrivalVector_windowBox m hab,
      Measure.map_apply measurable_cumsum (measurableSet_windowBox a b),
      pi_expMeasure_cumsum_windowBox hr' m hab]

/-- **The first `m + 1` interarrival times are i.i.d. `Exp(λ)`**, as a law on `ℝ^{m+1}`. -/
theorem IsPoissonProcess.map_interarrivalVector (hP : IsPoissonProcess N rate μ) (hr : 0 < rate)
    (m : ℕ) :
    μ.map (fun ω (j : Fin (m + 1)) ↦ interarrival N j ω) =
      Measure.pi fun _ : Fin (m + 1) ↦ expMeasure (rate : ℝ) := by
  have hmeas : Measurable fun ω (j : Fin (m + 1)) ↦ interarrival N j ω :=
    measurable_pi_iff.2 fun j ↦ measurable_interarrival hP _
  have h := hP.map_arrivalVector hr m
  have hcomp : arrivalVector N (m + 1) =
      cumsum ∘ fun ω (j : Fin (m + 1)) ↦ interarrival N j ω :=
    funext fun ω ↦ (cumsum_interarrival m ω).symm
  rw [hcomp, ← Measure.map_map measurable_cumsum hmeas] at h
  simpa [map_diffs_map_cumsum] using congrArg (Measure.map diffs) h

/-- **Each interarrival time of a Poisson process of rate `λ` is `Exp(λ)`.** -/
theorem IsPoissonProcess.map_interarrival (hP : IsPoissonProcess N rate μ) (hr : 0 < rate)
    (k : ℕ) : μ.map (interarrival N k) = expMeasure (rate : ℝ) := by
  have hr' : (0 : ℝ) < rate := hr
  have := isProbabilityMeasure_expMeasure hr'
  have h := (measurePreserving_eval (fun _ : Fin (k + 1) ↦ expMeasure (rate : ℝ))
    (Fin.last k)).map_eq
  rw [← hP.map_interarrivalVector hr k, Measure.map_map (measurable_pi_apply _)
    (measurable_pi_iff.2 fun j ↦ measurable_interarrival hP _)] at h
  refine Eq.trans (congrArg (fun f ↦ μ.map f) ?_) h
  funext ω
  simp

/-- **The interarrival times of a Poisson process are independent.** -/
theorem IsPoissonProcess.iIndepFun_interarrival (hP : IsPoissonProcess N rate μ) (hr : 0 < rate) :
    iIndepFun (fun k ω ↦ interarrival N k ω) μ := by
  have := hP.isProbabilityMeasure
  have hr' : (0 : ℝ) < rate := hr
  have := isProbabilityMeasure_expMeasure hr'
  have hfin (n : ℕ) : iIndepFun (fun (j : Fin (n + 1)) ω ↦ interarrival N j ω) μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (measurable_interarrival hP _).aemeasurable,
      hP.map_interarrivalVector hr n]
    congr 1
    funext j
    exact (hP.map_interarrival hr j).symm
  refine iIndepFun_iff_finset.2 fun s ↦ ?_
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact iIndepFun.of_subsingleton
  · let g (x : s) : Fin (s.max' hs + 1) := ⟨x.1, Nat.lt_add_one_of_le (s.le_max' x.1 x.2)⟩
    exact iIndepFun.precomp (g := g) (by simp [g, Function.Injective]) (hfin (s.max' hs))

/-- **The interarrival times of a Poisson process of rate `λ > 0` are i.i.d. `Exp(λ)`**
(Saporito, Proposition 3.3.6). -/
theorem IsPoissonProcess.interarrival_iid (hP : IsPoissonProcess N rate μ) (hr : 0 < rate) :
    iIndepFun (fun k ω ↦ interarrival N k ω) μ ∧
      ∀ k, μ.map (interarrival N k) = expMeasure (rate : ℝ) :=
  ⟨hP.iIndepFun_interarrival hr, hP.map_interarrival hr⟩

/-- Almost surely every interarrival time of a Poisson process is positive. -/
theorem IsPoissonProcess.ae_interarrival_pos (hP : IsPoissonProcess N rate μ) (hr : 0 < rate) :
    ∀ᵐ ω ∂μ, ∀ k, 0 < interarrival N k ω := by
  refine ae_all_iff.2 fun k ↦ ?_
  rw [ae_iff]
  have he := expMeasure_Iic rate hr (le_refl 0)
  rw [← hP.map_interarrival hr k, Measure.map_apply (measurable_interarrival hP k)
    measurableSet_Iic] at he
  simpa [Set.preimage, not_lt] using he

/-- **A Poisson process counts the arrivals of its own interarrival times**: almost surely, at every
time `t`, `n ≤ N t` exactly when the first `n` interarrival times sum to at most `t`. With
`interarrival_iid` and `exists_isPoissonProcess` this shows that at every rate there are i.i.d.
exponential waiting times and a count of their arrivals. -/
theorem IsPoissonProcess.isArrivalCount (hP : IsPoissonProcess N rate μ) (hr : 0 < rate) :
    IsArrivalCount (interarrival N) N μ :=
  isArrivalCount_interarrival hP.mono hP.rightCont (hP.ae_interarrival_pos hr)

/-- **The `n`-th arrival time of a Poisson process is Erlang**: for a rate `r > 0` and `n ≥ 1` the
sum of the first `n` interarrival times has the law `gammaMeasure n r`, and `P(n ≤ N t)` is the
probability that this law gives to `(-∞, t]`. -/
theorem IsPoissonProcess.map_arrivalTime_interarrival (hP : IsPoissonProcess N rate μ)
    (hr : 0 < rate) {n : ℕ} (hn : n ≠ 0) :
    μ.map (arrivalTime (interarrival N) n) = gammaMeasure n rate ∧
      ∀ t : ℝ≥0, μ {ω | n ≤ N t ω} = gammaMeasure n rate (Set.Iic (t : ℝ)) := by
  have : IsProbabilityMeasure μ := hP.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := hP.interarrival_iid hr
  have h := map_arrivalTime_eq_gammaMeasure (NNReal.coe_pos.2 hr)
    (fun k ↦ measurable_interarrival hP k) h2 h1 hn
  refine ⟨h, fun t ↦ ?_⟩
  rw [(hP.isArrivalCount hr).measure_le_count t n, ← h, Measure.map_apply
    (MathFinLib.measurable_arrivalTime_of_measurable (fun k ↦ measurable_interarrival hP k) n)
    measurableSet_Iic]
  rfl

/-- **A Poisson process has jumps of size one**: almost surely `N_t ≤ N_{t-} + 1` for all `t`. -/
theorem IsPoissonProcess.ae_le_leftLim_add_one (hP : IsPoissonProcess N rate μ) :
    ∀ᵐ ω ∂μ, ∀ t, N t ω ≤ leftLim (N · ω) t + 1 := by
  rcases eq_zero_or_pos rate with rfl | hr
  · have h (k : ℕ) : ∀ᵐ ω ∂μ, N k ω = 0 := by
      have h1 := hP.map_increment (zero_le (a := (k : ℝ≥0)))
      rw [zero_mul, poissonMeasure_zero] at h1
      have h2 : ∀ᵐ n ∂μ.map (fun ω ↦ N k ω - N 0 ω), n = 0 := by
        rw [h1]
        exact (ae_dirac_iff (measurableSet_eq)).2 rfl
      filter_upwards [ae_of_ae_map ((hP.measurable k).sub (hP.measurable 0)).aemeasurable h2]
        with ω h3
      simpa only [Pi.sub_apply, hP.zero, tsub_zero] using h3
    filter_upwards [ae_all_iff.2 h] with ω h t
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact ((hP.mono ω hk).trans_eq (h k)).trans (Nat.zero_le _)
  -- the interarrival times are not `0`
  have h (k : ℕ) : ∀ᵐ ω ∂μ, interarrival N k ω ≠ 0 := by
    have h1 : ∀ᵐ x ∂μ.map (interarrival N k), x ≠ 0 := by
      rw [hP.map_interarrival hr k]
      exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume 0)
    exact ae_of_ae_map (measurable_interarrival hP k).aemeasurable h1
  filter_upwards [ae_all_iff.2 h] with ω h t
  by_contra! h1
  have hiff {k : ℕ} {t : ℝ≥0} :=
    countArrivalTime_le_iff (hP.mono ω) (hP.rightCont ω) (k := k) (t := t)
  have h2 {k : ℕ} (hk : leftLim (N · ω) t + 1 ≤ k) (hk' : k ≤ N t ω) :
      countArrivalTime N k ω = t := by
    refine (hiff.2 hk').antisymm (not_lt.1 fun h3 ↦ ?_)
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists.1 (h3.trans ENNReal.coe_lt_top).ne
    change (u : ℝ≥0∞) = _ at hu
    rw [← hu, ENNReal.coe_lt_coe] at h3
    have := (hP.mono ω).le_leftLim h3
    have := hiff.1 hu.ge
    lia
  exact h _ (by rw [interarrival, h2 (Nat.le_succ _) h1, h2 le_rfl h1.le, sub_self])

end MathFinLib
