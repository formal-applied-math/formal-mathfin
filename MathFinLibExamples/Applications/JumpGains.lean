/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Trading an announcement: gains when the price jumps

A company announces its result on one of the days `1, 2, 3, …`. The day `n + 1` has probability
`ν {n}`, for any law `ν`. At the announcement the discounted stock price moves once, from `100` to
`110` or to `90`, each with probability `1/2` and independently of the day. Trading is continuous
and the gain of a holding `H` is the stochastic integral of `H` against the price, which jumps.

* A **stop order** which sells at the announcement holds the stock up to and including the time of
  the jump, because the price is seen to move only at the jump itself. Its gain is the whole
  jump, `10` or `−10`: selling at the announcement does not protect from it.
* **Every predictable, locally bounded holding has an integrable gain with mean `0`**, whatever it
  makes of the calendar. Only finitely many days lie before the horizon, so the number of units held
  at the announcement is bounded.
* **Hindsight** is excluded. The holding "one unit at the time of the announcement if the price goes
  up" is adapted, since the price is known when it moves. Multiplied by the jump it would earn `10`
  or `0`. It is not predictable, so the integral does not admit it.

The example is a model with one jump of known size and a trader without costs. It says nothing about
prices which move before the announcement.

## Main results

* `stop_order_bears_the_jump`: the gain of the stop order.
* `mean_gain_eq_zero`: the gain of a predictable holding is integrable and has mean `0`.
* `stronglyAdapted_hindsight`, `not_predictable_hindsight`: adapted is not enough.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

trading gains, jump, earnings announcement, stop order, predictable holding, stochastic integral,
JEL G13, MSC 60H05
-/

@[expose] public section

namespace MathFinLib.Examples.JumpGains

open MeasureTheory ProbabilityTheory Filter Set MathFinLib
open scoped NNReal ENNReal Topology

/-- The price after the announcement: `110` if the result is good and `90` if it is bad. -/
noncomputable def value (up : Bool) : ℝ := if up then 110 else 90

/-- The day of the announcement. -/
def day (n : ℕ) : ℝ := n + 1

/-- The law of the result: good or bad with probability `1/2` each. -/
noncomputable def coin : Measure Bool := bernoulliMeasure true false ⟨2⁻¹, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

/-- What the market knows: from the announcement on everything, before it only that nothing has
been announced. -/
abbrev info : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Bool × ℕ)) :=
  Market.revealedFiltration fun ω ↦ day ω.2

/-- The mean of the price after the announcement is `100`. -/
theorem integral_value : ∫ x, value x ∂coin = 100 := by
  rw [coin, integral_bernoulliMeasure]
  norm_num [value]

variable (ν : Measure ℕ)

/-- The market: one stock, quoted at the mean of its later value, `100`, before the announcement,
with prices in units of the money market. -/
noncomputable def stock : Market Unit (Bool × ℕ) :=
  Market.revealed (coin.prod ν) (D := fun ω ↦ value ω.1) (θ := fun ω ↦ day ω.2)
    .of_discrete .of_discrete (∫ x, value x ∂coin) 0

theorem day_pos (n : ℕ) : 0 < day n := by
  unfold day
  positivity

/-- The **stop order**: one unit until the announcement, sold as soon as the price has moved. -/
noncomputable def stopOrder (z : ℝ≥0 × Bool × ℕ) : ℝ := if (z.1 : ℝ) ≤ day z.2.2 then 1 else 0

/-- The stop order is predictable: whether the announcement comes before `t` is known just before
`t`. -/
theorem stronglyMeasurable_stopOrder : StronglyMeasurable[info.predictable] stopOrder := by
  refine StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (X := fun t ω ↦ stopOrder (t, ω)) (fun t ↦ ?_) fun ω a ↦ ?_
  · exact (Market.measurable_revealedSpace_of_const_on (c := 1) .of_discrete fun ω hω ↦
      ite_eq_left (le_of_lt hω)).stronglyMeasurable
  · refine (continuousWithinAt_const (b := stopOrder (a, ω))).congr_of_eventuallyEq ?_ rfl
    rcases le_or_gt (a : ℝ) (day ω.2) with h | h
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < a)
      exact (ite_eq_left ((NNReal.coe_le_coe.2 ht.le).trans h)).trans (ite_eq_left h).symm
    · have hd : (day ω.2).toNNReal < a := by
        rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (day_pos _).le]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hd)] with t (ht : _ < t)
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (day_pos _).le] at ht
      exact (ite_eq_right ht.not_ge).trans (ite_eq_right h.not_ge).symm

section

variable [IsProbabilityMeasure ν] (T : ℝ≥0)

/-- **A stop order bears the jump.** Up to the horizon `T` its gain is `0` before the announcement
and the whole move of the price, `10` or `-10`, from the announcement on. -/
theorem stop_order_bears_the_jump : ∀ᵐ ω ∂coin.prod ν, ∀ t ≤ T,
    (stock ν).holdingGain T () stopOrder t ω
      = if day ω.2 ≤ t then (if ω.1 then 10 else -10) else 0 := by
  have hb : IsLocallyBounded info (coin.prod ν) stopOrder :=
    isLocallyBounded_of_bounded (c := 1) fun z ↦ by
      unfold stopOrder
      split_ifs <;> simp
  filter_upwards [Market.holdingGain_revealed (P := coin.prod ν) (hD := .of_discrete)
    (hθ := .of_discrete) (s₀ := ∫ x, value x ∂coin) (r := 0) (T := T)
    stronglyMeasurable_stopOrder hb] with ω h t ht
  refine (h t).trans ?_
  rw [min_eq_left ht, integral_value]
  have h1 : stopOrder ((day ω.2).toNNReal, ω) = 1 :=
    ite_eq_left (Real.coe_toNNReal _ (day_pos _).le).le
  have h2 : value ω.1 - 100 = if ω.1 then 10 else -10 := by
    unfold value
    split_ifs <;> norm_num
  simp only [day_pos, true_and, h1, one_mul, h2]

/-- **No predictable holding has a mean gain** other than `0`, if it is locally bounded: its gain is
integrable and has mean `0`. -/
theorem mean_gain_eq_zero {H : ℝ≥0 × Bool × ℕ → ℝ} (hH : StronglyMeasurable[info.predictable] H)
    (hb : IsLocallyBounded info (coin.prod ν) H) (t : ℝ≥0) :
    Integrable ((stock ν).holdingGain T () H t) (coin.prod ν) ∧
      ∫ ω, (stock ν).holdingGain T () H t ω ∂coin.prod ν = 0 := by
  refine Market.mean_holdingGain_revealed_prod .of_finite hH hb ?_
  -- only finitely many scenarios have the announcement before `t`
  set f : Bool × ℕ → ℝ := fun ω ↦ if 0 < day ω.2 ∧ day ω.2 ≤ (min t T : ℝ≥0)
    then H ((day ω.2).toNNReal, ω) else 0 with hf
  obtain ⟨N, hN⟩ := exists_nat_ge ((min t T : ℝ≥0) : ℝ)
  refine .of_bound (C := ∑ ω ∈ Finset.univ ×ˢ Finset.range N, |f ω|) .of_discrete
    (.of_forall fun ω ↦ ?_)
  by_cases h : ω.2 < N
  · exact Finset.single_le_sum (f := fun ω ↦ |f ω|) (fun _ _ ↦ abs_nonneg _) (by simp [h])
  · have h0 : f ω = 0 := ite_eq_right fun h1 ↦ h (by
      have := (lt_add_one (ω.2 : ℝ)).trans_le (h1.2.trans hN)
      exact_mod_cast this)
    rw [h0, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end

/-- **Hindsight**: one unit at the time of the announcement if the price goes up. -/
noncomputable def hindsight (z : ℝ≥0 × Bool × ℕ) : ℝ :=
  if (z.1 : ℝ) = day z.2.2 ∧ z.2.1 then 1 else 0

/-- Hindsight is adapted: at the time of the announcement the price is known. -/
theorem stronglyAdapted_hindsight : StronglyAdapted info fun t ω ↦ hindsight (t, ω) := fun t ↦
  (Market.measurable_revealedSpace_of_const_on (c := 0) .of_discrete fun ω hω ↦
    ite_eq_right fun h ↦ (show (t : ℝ) < day ω.2 from hω).ne h.1).stronglyMeasurable

/-- Hindsight is not predictable. -/
theorem not_predictable_hindsight : ¬StronglyMeasurable[info.predictable] hindsight := fun h ↦ by
  have e := Market.eq_of_predictable_revealed h (t := 1) one_pos (ω := (true, 0)) (ω' := (false, 0))
    (by simp [day]) (by simp [day])
  simp [hindsight, day] at e

end MathFinLib.Examples.JumpGains
