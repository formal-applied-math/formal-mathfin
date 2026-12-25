/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Insurance.CompensatedClaims
public import MathFinLib.Insurance.CramerLundbergProcess
public import MathFinLib.Models.Jumps.JumpDiffusionPrice
public import MathFinLib.Probability.Dependence.IndependentPairs
public import MathFinLib.Probability.Jumps.PoissonInterarrivalIID

/-!
# Ruin under Poisson arrivals and independent claim sizes

Let the claims be independent and identically distributed, and independent of a Poisson count of
positive rate. Then the aggregate claims are a compound Poisson process
(`IsPoissonProcess.jumpDiffusionProcess_compoundSum`), and Lundberg's inequality is the one for a
claims process in continuous time (`claimsProcess_ruin_le`). The claims may have any sign.

A Poisson process counts the arrivals of its waiting times at every date at once, outside one null
set (`IsPoissonProcess.isArrivalCount`), and the waiting times are positive. So the surplus at the
`n`-th arrival is the surplus after `n` claims. For claims which are not negative and a premium rate
`c ≥ 0`, ruin at some real time is almost surely the same event as ruin after some claim.

## Main results

* `IsPoissonProcess.ruin_eq_embedded` identifies the two ruin events almost surely.
* `IsPoissonProcess.nullMeasurableSet_ruin` gives measurability in the completion.
* `IsPoissonProcess.gap_iid` gives the i.i.d. surplus increments at claim times.
* `IsPoissonProcess.cramerLundberg_ruin_le` bounds the probability of ruin at some time.
* `IsPoissonProcess.embedded_ruin_le` bounds the probability of ruin at a claim time.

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

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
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
  have := hN.isProbabilityMeasure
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

/-- **Lundberg's inequality for a Poisson count** and i.i.d. claims independent of the count path.
The claims may have any sign. Ruin is observed over all times, including the initial date. The
aggregate claims are a compound Poisson process (`jumpDiffusionProcess_compoundSum`), so this is the
bound in continuous time, `claimsProcess_ruin_le`. -/
theorem cramerLundberg_ruin_le {X : ℕ → Ω → ℝ} {c R : ℝ} (u : ℝ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)
    (hadj : IsLundbergAdjustmentCoefficient rate c R fun r ↦ mgf (X 0) P r) :
    P {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      ≤ ENNReal.ofReal (Real.exp (-R * u)) := by
  have := hN.isProbabilityMeasure
  have hmgf (r : ℝ) : ∫ x, Real.exp (r * x) ∂P.map (X 0) = mgf (X 0) P r :=
    integral_map (hm 0).aemeasurable (by fun_prop)
  have hF : Integrable (fun x ↦ Real.exp (R * x)) (P.map (X 0)) := by
    refine .of_integral_ne_zero fun h ↦ ?_
    have h1 : (rate : ℝ) * (mgf (X 0) P R - 1) - c * R = 0 := hadj
    rw [← hmgf, h] at h1
    have : 0 < (rate : ℝ) := hr
    nlinarith [mul_nonneg hc hR]
  refine claimsProcess_ruin_le (hN.jumpDiffusionProcess_compoundSum hm hi
    (fun k ↦ ⟨(hm k).aemeasurable, (hd k).map_eq⟩) hind) u hR hF (by simpa only [hmgf] using hadj)
    (ae_of_all _ fun ω ↦ ?_)
  exact (isCadlag_comp_nat (hN.mono ω) (hN.rightCont ω) fun n ↦ ∑ i ∈ Finset.range n, X i ω).1

/-- Lundberg's bound at claim times. The surplus at the `n`-th arrival is the one after `n` claims,
because no two claims arrive together. -/
theorem embedded_ruin_le {X : ℕ → Ω → ℝ} {c R : ℝ} (u : ℝ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)
    (hadj : IsLundbergAdjustmentCoefficient rate c R fun r ↦ mgf (X 0) P r) :
    P {ω | ∃ n, surplus u (fun k ω ↦ c * interarrival N k ω - X k ω) n ω < 0}
      ≤ ENNReal.ofReal (Real.exp (-R * u)) := by
  refine (measure_mono_ae ?_).trans (hN.cramerLundberg_ruin_le hr u hc hR hm hi hd hind hadj)
  filter_upwards [hN.isArrivalCount hr, hN.ae_interarrival_pos hr] with ω h hpos
  rintro ⟨n, hn⟩
  let t : ℝ≥0 := ⟨arrivalTime (interarrival N) n ω, Finset.sum_nonneg fun k _ ↦ (hpos k).le⟩
  have hNt : N t ω = n := by
    refine le_antisymm (Nat.lt_succ_iff.1 (not_le.1 fun h1 ↦ ?_)) ((h t n).2 le_rfl)
    have h2 : arrivalTime (interarrival N) (n + 1) ω ≤ arrivalTime (interarrival N) n ω :=
      (h t _).1 h1
    rw [arrivalTime, Finset.sum_range_succ] at h2
    exact (lt_add_of_pos_right _ (hpos n)).not_ge h2
  refine ⟨t, ?_⟩
  rw [surplus_gap_eq] at hn
  rwa [cramerLundbergSurplus, compoundSum, hNt]

end MathFinLib.IsPoissonProcess
