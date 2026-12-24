/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.CramerLundbergProcess
public import MathFinLib.Probability.Dependence.IndependentPairs
public import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
public import MathFinLib.Probability.Laws.ExpMin

/-!
# Ruin under Poisson arrivals and independent claim sizes

For a Poisson counting process of positive rate, the waiting times are independent
exponentials, and the process counts their arrivals at every date at once, outside one null set
(`IsPoissonProcess.isArrivalCount`). This permits the pathwise comparison even for the event of
ruin at an arbitrary real time.

Independence of the claim sequence from the entire count path gives independence
from the waiting times. Pairing the two sequences then supplies the independent
identically distributed increments required by Lundberg's inequality.

## Main results

* `IsPoissonProcess.ruin_eq_embedded` identifies the two ruin events almost surely.
* `IsPoissonProcess.nullMeasurableSet_ruin` gives measurability in the completion.
* `IsPoissonProcess.gap_iid` gives the i.i.d. surplus increments at claim times.
* `IsPoissonProcess.embedded_ruin_le` bounds the surplus shortfall event at claim times.
* `IsPoissonProcess.cramerLundberg_ruin_le` bounds ruin under Poisson arrivals.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], IV.5, Theorem 5.2
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 3.3.6

## Tags

insurance, ruin probability, Poisson process, adjustment coefficient, MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.IsPoissonProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} (hN : IsPoissonProcess N rate P) (hr : 0 < rate)

include hN hr

/-- Ruin in continuous time and ruin at an arrival coincide almost surely. -/
theorem ruin_eq_embedded {X : ℕ → Ω → ℝ} (hX : ∀ k, 0 ≤ᵐ[P] X k) (u : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} =ᵐ[P]
      {ω | ∃ n, surplus u (fun k ω ↦ c * interarrival N k ω - X k ω) n ω < 0} :=
  ruin_ae_eq_embedded u hc (hN.isArrivalCount hr)
    (fun k ↦ (hN.ae_interarrival_pos hr).mono fun _ h ↦ (h k).le) hX

/-- The event of ruin at some real time agrees almost surely with a countable
union of measurable events. No completeness assumption on the space is needed. -/
theorem nullMeasurableSet_ruin {X : ℕ → Ω → ℝ} (hX : ∀ k, 0 ≤ᵐ[P] X k)
    (hm : ∀ k, Measurable (X k)) (u : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    NullMeasurableSet {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} P := by
  refine NullMeasurableSet.congr ?_ (hN.ruin_eq_embedded hr hX u hc).symm
  apply MeasurableSet.nullMeasurableSet
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n ↦ measurableSet_lt ?_ measurable_const
  unfold surplus
  exact measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦
    ((measurable_interarrival hN k).const_mul c).sub (hm k))

/-- Under Poisson arrivals and i.i.d. claims independent of the count path, the increments
`c Tₖ − Xₖ` of the surplus at claim times are i.i.d., and the first waiting time is independent
of the first claim. -/
theorem gap_iid {X : ℕ → Ω → ℝ} (c : ℝ) (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P) :
    iIndepFun (fun k ω ↦ c * interarrival N k ω - X k ω) P ∧
      (∀ k, IdentDistrib (fun ω ↦ c * interarrival N k ω - X k ω)
        (fun ω ↦ c * interarrival N 0 ω - X 0 ω) P P) ∧
      IndepFun (interarrival N 0) (X 0) P := by
  obtain ⟨hwait, hlaw⟩ := hN.interarrival_iid hr
  have ht := measurable_interarrival hN
  have htx := hN.indepFun_interarrival hind
  have hpair (k : ℕ) : IndepFun (interarrival N k) (X k) P :=
    htx.comp (measurable_pi_apply k) (measurable_pi_apply k)
  have hp := iIndepFun_pairs ht hm hwait hi htx
  have hdist (k : ℕ) : IdentDistrib (fun ω ↦ (interarrival N k ω, X k ω))
      (fun ω ↦ (interarrival N 0 ω, X 0 ω)) P P := by
    refine ⟨((ht k).prodMk (hm k)).aemeasurable, ((ht 0).prodMk (hm 0)).aemeasurable, ?_⟩
    rw [(hpair k).map_prod_eq_prod_map_map (ht k).aemeasurable (hm k).aemeasurable,
      (hpair 0).map_prod_eq_prod_map_map (ht 0).aemeasurable (hm 0).aemeasurable,
      hlaw, hlaw, (hd k).map_eq]
  have hg : Measurable (fun p : ℝ × ℝ ↦ c * p.1 - p.2) := by fun_prop
  exact ⟨hp.comp (fun _ p ↦ c * p.1 - p.2) fun _ ↦ hg, fun k ↦ (hdist k).comp hg, hpair 0⟩

/-- Lundberg's bound at claim times. The Poisson law of the increments supplies the
waiting-time law and the independence of the surplus increments follows by pairing. -/
theorem embedded_ruin_le {X : ℕ → Ω → ℝ} {c R : ℝ} (u : ℝ)
    (hc : 0 < c) (hR : 0 < R) (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)
    (hadj : IsLundbergAdjustmentCoefficient rate c R fun r ↦ mgf (X 0) P r) :
    P {ω | ∃ n, surplus u (fun k ω ↦ c * interarrival N k ω - X k ω) n ω < 0}
      ≤ ENNReal.ofReal (Real.exp (-R * u)) := by
  obtain ⟨hgi, hgd, hpair⟩ := hN.gap_iid hr c hm hi hd hind
  exact cramerLundberg_embedded_ruin_le u hr hc hR (measurable_interarrival hN) hm hgi hgd
    hpair ⟨(measurable_interarrival hN 0).aemeasurable, (hN.interarrival_iid hr).2 0⟩ hadj

/-- Lundberg's bound for a Poisson count and i.i.d. nonnegative claims independent of
the count path. Ruin is observed over all times, including the initial date. -/
theorem cramerLundberg_ruin_le {X : ℕ → Ω → ℝ} {c R : ℝ} (u : ℝ)
    (hc : 0 < c) (hR : 0 < R) (hX : ∀ k, 0 ≤ᵐ[P] X k) (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)
    (hadj : IsLundbergAdjustmentCoefficient rate c R fun r ↦ mgf (X 0) P r) :
    P {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      ≤ ENNReal.ofReal (Real.exp (-R * u)) := by
  rw [measure_congr (hN.ruin_eq_embedded hr hX u hc.le)]
  exact hN.embedded_ruin_le hr u hc hR hm hi hd hind hadj

end MathFinLib.IsPoissonProcess
