/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# How long a market maker may wait for each side

The question: market orders reach a market maker after independent exponential waiting times, on
average two orders a minute, and each order is a buy with probability 1/4, else a sell. What is the
probability that no buy arrives in the first two minutes and no sell in the first minute?

The figures are illustrative. The buys and the sells are independent Poisson processes with
rates 1/2 and 3/2 a minute (`PoissonThinning.exists_thinned_streams_of_arrival_times`). The two
events are about different dates, so the independence of the two counts at one date is not enough:
the answer `exp (-1) * exp (-3/2) = exp (-5/2)`, about 8%, uses the independence of the processes.

The model has a constant rate and independent sides. Order flow in data is clustered, and a buy
makes another buy more likely, so the number is a benchmark and not a forecast.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 3.3.10

## Tags

market making, order flow, Poisson thinning, marked Poisson process, JEL G14, MSC 60G55, MSC 91G15
-/

@[expose] public section

namespace MathFinLib.Examples.OrderFlow

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ} {side : ℕ → Ω → Bool}

/-- The number of the orders up to minute `t` which are on the side `b` (`true` for a buy). -/
noncomputable def orders (ξ : ℕ → Ω → ℝ) (side : ℕ → Ω → Bool) (b : Bool) (t : ℝ≥0) (ω : Ω) : ℕ :=
  PoissonThinning.marksIn side {b} (arrivalCount ξ t ω) ω

/-- **No buy in two minutes and no sell in one**, at two orders a minute of which one in four is a
buy: the probability is `exp (-5/2)`. -/
theorem no_buy_no_sell (hξ : iIndepFun ξ P) (hξlaw : ∀ i, HasLaw (ξ i) (expMeasure 2) P)
    (hside : ∀ i, Measurable (side i)) (hsideind : iIndepFun side P)
    (hsideid : ∀ i, IdentDistrib (side i) (side 0) P P) (hbuy : P (side 0 ⁻¹' {true}) = 1 / 4)
    (hind : IndepFun (fun ω i ↦ ξ i ω) (fun ω i ↦ side i ω) P) :
    P.real {ω | orders ξ side true 2 ω = 0 ∧ orders ξ side false 1 ω = 0}
      = Real.exp (-(5 / 2)) := by
  have hr : (0 : ℝ≥0) < 2 := by norm_num
  have hlaw (i : ℕ) : HasLaw (ξ i) (expMeasure (2 : ℝ≥0)) P := hξlaw i
  obtain ⟨B, S, hB, hS, hBS, h⟩ := PoissonThinning.exists_thinned_streams_of_arrival_times
    hr hlaw hξ (isArrivalCount_arrivalCount hr hξ hlaw) hside hsideind hsideid hind
    (measurableSet_singleton true)
  have hp : (P (side 0 ⁻¹' {true})).toNNReal = 1 / 4 := by
    rw [hbuy, ENNReal.toNNReal_div]
    rfl
  have hc : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  rw [hp] at hB hS
  have hzero {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (t : ℝ≥0) :
      P.real (N t ⁻¹' {0}) = Real.exp (-(r * t)) :=
    (congrArg ENNReal.toReal (hN.measure_count_eq_zero t)).trans
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have hset : {ω | orders ξ side true 2 ω = 0 ∧ orders ξ side false 1 ω = 0}
      =ᵐ[P] B 2 ⁻¹' {0} ∩ S 1 ⁻¹' {0} := by
    refine Filter.eventuallyEqSet_iff.2 (h.mono fun ω hω ↦ ?_)
    simp only [orders, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, ← (hω 2).1, ← (hω 1).2, hc]
  have hBS' : IndepFun (B 2) (S 1) P :=
    hBS.comp (φ := fun f : ℝ≥0 → ℕ ↦ f 2) (ψ := fun f : ℝ≥0 → ℕ ↦ f 1) (by fun_prop) (by fun_prop)
  rw [measureReal_congr hset, measureReal_def, hBS'.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton 0) (measurableSet_singleton 0), ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hzero hB, hzero hS, ← Real.exp_add]
  congr 1
  have h3 : (((1 : ℝ≥0) - 1 / 4 : ℝ≥0) : ℝ) = 3 / 4 := by
    rw [NNReal.coe_sub (by rw [one_div]; exact inv_le_one_of_one_le₀ (by norm_num))]
    push_cast
    norm_num
  push_cast [h3]
  norm_num

end MathFinLib.Examples.OrderFlow
