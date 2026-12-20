/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.PoissonArrivals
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
interarrival vector charges only positive finite values.

## Main definitions

* `MathFinLib.interarrival`: `T_k = S_{k+1} − S_k`, the `k`-th interarrival time (`k ≥ 0`, with
  `S₀ = 0`).

## Main results

* `MathFinLib.IsPoissonProcess.map_arrivalVector`: the law of the first `m + 1` arrival times is the
  law of the partial sums of `m + 1` i.i.d. `Exp(λ)` variables.
* `MathFinLib.IsPoissonProcess.iIndepFun_interarrival`: the interarrival times are independent.
* `MathFinLib.IsPoissonProcess.map_interarrival`: each interarrival time is `Exp(λ)`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 3.3.6

## Tags

Poisson process, interarrival times, exponential distribution, independence, arrival times,
MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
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

variable [IsProbabilityMeasure μ]

/-- **The first `m + 1` arrival times of a Poisson process of rate `λ` have the law of the
partial sums of `m + 1` i.i.d. `Exp(λ)` variables.** -/
theorem IsPoissonProcess.map_arrivalVector (hP : IsPoissonProcess N rate μ) (hr : 0 < rate)
    (m : ℕ) :
    μ.map (arrivalVector N (m + 1)) =
      (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure (rate : ℝ)).map cumsum := by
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

end MathFinLib
