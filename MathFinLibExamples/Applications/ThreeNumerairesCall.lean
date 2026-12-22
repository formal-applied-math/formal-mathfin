/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# One call, three numéraires

A one-period market: a stock at `100` that ends at `150` or `80`, and a money account that grows
from `1` to `5/4` in the good state and stays at `1` in the bad one, its rate being known only at
the end of the period. Each state has pricing probability `1/2`. The call struck at `110` costs
`16`, whether the money account, the stock or the zero-coupon bond is the unit of account. The
measure changes with the unit: the good state has probability `3/5` under the stock numéraire and
`4/9` under the bond numéraire (the forward measure). The bond costs `9/10` today.

## Main results

* `pricing_money`, `pricing_stock`, `pricing_bond`: the three measures price the market in the
  three units.
* `call_money`, `call_stock`, `call_bond`: the call costs `16` under each.
* `prob_up_stock`, `prob_up_forward`: the probabilities of the good state.

## References

* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995]

## Tags

change of numéraire, forward measure, stock measure, call option, worked example, MSC 91G20,
JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib MathFinLib.Contracts
open scoped NNReal ENNReal

namespace MathFinLib.Examples.ThreeNumerairesCall

/-- Each state has probability one half. -/
noncomputable def Q : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure Q := ⟨by
  rw [Q, smul_apply, Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]⟩

/-- The stock at the end of the period. -/
def stockEnd (ω : Bool) : ℝ := if ω then 150 else 80

/-- The money account at the end of the period. -/
noncomputable def moneyEnd (ω : Bool) : ℝ := if ω then 5 / 4 else 1

/-- The stock price. -/
noncomputable def stock (t : ℝ≥0) (ω : Bool) : ℝ := if t < 1 then 100 else stockEnd ω

/-- The money account. -/
noncomputable def money (t : ℝ≥0) (ω : Bool) : ℝ := if t < 1 then 1 else moneyEnd ω

/-- The zero-coupon bond paying `1` at the end of the period. -/
noncomputable def bond (t : ℝ≥0) (_ : Bool) : ℝ := if t < 1 then 9 / 10 else 1

theorem stock_pos (t : ℝ≥0) (ω : Bool) : 0 < stock t ω := by
  unfold stock stockEnd
  split_ifs <;> norm_num

theorem money_pos (t : ℝ≥0) (ω : Bool) : 0 < money t ω := by
  unfold money moneyEnd
  split_ifs <;> norm_num

theorem bond_pos (t : ℝ≥0) (ω : Bool) : 0 < bond t ω := by
  unfold bond
  split_ifs <;> norm_num

/-- A price that is `x` before the end of the period and `Y` at the end is adapted. -/
theorem adapted_date (x : ℝ) (Y : Bool → ℝ) :
    StronglyAdapted (Market.dateFiltration Bool 1)
      fun t ω ↦ if t < 1 then x else Y ω := by
  intro t
  by_cases h : t < 1
  · simp only [h, ↓reduceIte]
    exact stronglyMeasurable_const
  · simp only [h, ↓reduceIte]
    rw [Market.dateFiltration_of_not_lt h]
    exact (measurable_of_finite Y).stronglyMeasurable

/-- The market: the stock in units of the money account. -/
noncomputable def market : Market Unit Bool where
  P := Q
  𝓕 := Market.dateFiltration Bool 1
  asset _ := stock
  numeraire := money
  numeraire_pos := money_pos
  asset_adapted _ := adapted_date 100 stockEnd
  numeraire_adapted t := by
    unfold money
    exact adapted_date 1 moneyEnd t

private theorem integral_Q (f : Bool → ℝ) : ∫ ω, f ω ∂Q = (f true + f false) / 2 := by
  rw [Q, integral_smul_measure, integral_count, Fintype.sum_bool, ENNReal.toReal_inv,
    smul_eq_mul]
  norm_num
  ring

/-- The two-value process with mean `x` frozen at the end of the period is a martingale: it is the
discounted asset of the one-date market at rate zero. -/
private theorem martingale_date (x : ℝ) (Y : Bool → ℝ) (h : (Y true + Y false) / 2 = x) :
    Martingale (fun t ω ↦ if min t 1 < 1 then x else Y ω) (Market.dateFiltration Bool 1) Q := by
  have hm := (Market.isPricingMeasure_oneDate (P := Q) (Q := Q) (X := Y) (s₀ := x) (r := 0)
    (τ := 1) (hX := measurable_of_finite Y) .rfl .rfl Integrable.of_finite
    (by rw [integral_Q, h]; simp)).martingale ()
  have he : (fun t ω ↦ if min t 1 < 1 then x else Y ω)
      = fun t ↦ (Market.oneDate Q (measurable_of_finite Y) x 0 1).deflated () (min t 1) := by
    funext t ω
    simp [Market.deflated, Market.oneDate]
  rw [he]
  exact hm

/-- `Q` prices the market in units of the money account. -/
theorem pricing_money : market.IsPricingMeasure 1 Q := by
  refine .of_isEquivProbMeasure ⟨inferInstance, .rfl, .rfl⟩ fun _ ↦ ?_
  have he : (fun t ω ↦ if min t 1 < 1 then (100 : ℝ) else stockEnd ω / moneyEnd ω)
      = fun t ↦ market.deflated () (min t 1) := by
    funext t ω
    change _ = stock (min t 1) ω / money (min t 1) ω
    unfold stock money
    split_ifs <;> simp
  rw [← he]
  exact martingale_date _ _ (by norm_num [stockEnd, moneyEnd])

private theorem stock_over_money :
    Martingale (fun t ω ↦ stock (min t 1) ω / money (min t 1) ω) market.𝓕 Q :=
  pricing_money.martingale ()

private theorem bond_over_money :
    Martingale (fun t ω ↦ bond (min t 1) ω / money (min t 1) ω) market.𝓕 Q := by
  have he : (fun t ω ↦ if min t 1 < 1 then (9 / 10 : ℝ) else 1 / moneyEnd ω)
      = fun t ω ↦ bond (min t 1) ω / money (min t 1) ω := by
    funext t ω
    unfold bond money
    split_ifs <;> simp
  rw [← he]
  exact martingale_date _ _ (by norm_num [moneyEnd])

theorem stock_adapted : StronglyAdapted market.𝓕 stock := adapted_date 100 stockEnd

theorem bond_adapted : StronglyAdapted market.𝓕 bond := by
  unfold bond
  exact adapted_date (9 / 10) fun _ ↦ 1

private theorem money_zero (ω : Bool) : market.numeraire 0 ω = 1 := by
  change money 0 ω = 1
  simp [money]

private theorem stock_zero (ω : Bool) : stock 0 ω = 100 := by simp [stock]

private theorem bond_zero (ω : Bool) : bond 0 ω = 9 / 10 := by simp [bond]

/-- The stock measure. -/
noncomputable def stockMeasure : Measure Bool :=
  numeraireMeasure Q (money 1) (stock 1) 1 100

/-- The market in units of the stock. -/
noncomputable def stockMarket : Market Unit Bool :=
  market.withNumeraire stock stock_pos stock_adapted

/-- The stock measure prices the market in units of the stock. -/
theorem pricing_stock : stockMarket.IsPricingMeasure 1 stockMeasure :=
  pricing_money.withNumeraire stock_pos stock_adapted money_zero stock_zero stock_over_money

/-- The market in units of the bond. -/
noncomputable def bondMarket : Market Unit Bool :=
  market.withNumeraire bond bond_pos bond_adapted

/-- The bond costs `9/10` and the forward measure prices the market in units of the bond. -/
theorem pricing_bond :
    (9 / 10 : ℝ) = ∫ ω, 1 / money 1 ω ∂Q ∧
      bondMarket.IsPricingMeasure 1 (forwardMeasure Q (money 1)) :=
  pricing_money.forwardMeasure bond_pos bond_adapted money_zero bond_zero
    (fun _ ↦ by simp [bond]) bond_over_money

/-- The call is worth `16` under the money numéraire. -/
theorem call_money : market.price Q (europeanCall (110 : ℝ) 1) = 16 := by
  change (Contract.pay 1 (europeanCallPayoff 110 1)).value Q market.deflator market.asset = 16
  rw [Contract.value_pay, integral_Q]
  change (money 0 true / money 1 true * max (stock 1 true - 110) 0
    + money 0 false / money 1 false * max (stock 1 false - 110) 0) / 2 = 16
  norm_num [money, stock, moneyEnd, stockEnd]

private theorem call_observable :
    ∀ p ∈ (europeanCallPayoff (110 : ℝ) 1 : Payoff Unit).obsList, p.2 ≤ (1 : ℝ≥0) := by
  simp [europeanCallPayoff, Payoff.obsList]

/-- The call is worth `16` under the stock numéraire. -/
theorem call_stock : stockMarket.price stockMeasure (europeanCall (110 : ℝ) 1) = 16 :=
  (Market.price_pay_withNumeraire_of_le (M := market) (Q := Q) stock_pos stock_adapted
    money_zero stock_zero stock_over_money le_rfl _ call_observable).trans call_money

/-- The call is worth `16` under the bond numéraire. -/
theorem call_bond : bondMarket.price (forwardMeasure Q (money 1)) (europeanCall (110 : ℝ) 1)
    = 16 := by
  have h := (Market.price_pay_withNumeraire_of_le (M := market) (Q := Q) bond_pos bond_adapted
    money_zero bond_zero bond_over_money le_rfl _ call_observable).trans call_money
  have hQ : forwardMeasure Q (money 1) = numeraireMeasure Q (money 1) (bond 1) 1 (9 / 10) := by
    rw [forwardMeasure, ← pricing_bond.1]
    congr 1
    funext ω
    simp [bond]
  rw [hQ]
  exact h

private theorem real_singleton_true (BT NT : Bool → ℝ) (B0 N0 : ℝ)
    (h : 0 ≤ NT true * B0 / (N0 * BT true)) :
    (numeraireMeasure Q BT NT B0 N0).real {true} = NT true * B0 / (N0 * BT true) / 2 := by
  rw [numeraireMeasure, Measure.real, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, Q, smul_apply, Measure.count_singleton, numeraireDensity,
    smul_eq_mul, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal h, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

/-- Under the stock numéraire the good state has probability `3/5`. -/
theorem prob_up_stock : stockMeasure.real {true} = 3 / 5 := by
  rw [stockMeasure, real_singleton_true] <;> norm_num [money, stock, moneyEnd, stockEnd]

/-- Under the forward measure the good state has probability `4/9`. -/
theorem prob_up_forward : (forwardMeasure Q (money 1)).real {true} = 4 / 9 := by
  have h : ∫ ω, 1 / money 1 ω ∂Q = 9 / 10 := pricing_bond.1.symm
  rw [forwardMeasure, h, real_singleton_true] <;> norm_num [money, moneyEnd]

end MathFinLib.Examples.ThreeNumerairesCall
