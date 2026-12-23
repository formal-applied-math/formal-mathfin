/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Funding, pricing and netting a dividend stream in two states

A stock is quoted at 5 and reveals its value, 8 or 2 with equal probability, on date 1. The
interest rate is zero. A claim pays the stock value on dates 1 and 2 and a terminal value of 2
on date 2, so it pays 18 in the high state and 6 in the low state, and is issued at 12.

The market is complete on the dates 0, 1, 2. Capital of 12 and predictable holdings, whose
gain on date 1 is that of two shares, reproduce the payments already made plus the value of the
payments still due. The same numbers are a discounted cash flow valuation with ex-payment
values 12, then the stock value plus 2, then 2.

With the stock as numéraire the high state has probability 4/5, and the ex-dividend values are
unchanged. Stopping on date 1 in the high state and on date 2 in the low state gives payments
plus continuation of 18 and 6, with mean 12. A book holding the claim and owing 7 on date 2 has
net value equal to the stock value less 5 on date 1: expected exposure 3/2, against 7 when the
two positions are not netted. Exposures here are under the pricing law.

The prices, the two states and the liability are illustrative.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  §2.4.
-/

@[expose] public section

open MathFinLib MathFinLib.Contracts MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.Examples.FundedDividendHedge

/-! ### The claim as a discounted cash flow problem -/

/-- The amounts paid by date: nothing at issue, then the stock value. -/
noncomputable def payoff (i : ℕ) : Payoff Unit := if i = 0 then .const 0 else .obs () i

/-- The stream of stock-value payments with a terminal value of 2 on date 2. -/
noncomputable def claim : Contract Unit :=
  (payFlows (fun i : ℕ ↦ (i : ℝ≥0)) payoff 3).both (.pay ((2 : ℕ) : ℝ≥0) (.const 2))

/-- The cash flow by date in each state. -/
def cashflow (i : ℕ) (b : Bool) : ℝ := if i = 0 then 0 else FairCoin.stockValue b

/-- The ex-payment value by date: 12, then the stock value plus 2, then the terminal value. -/
def value (i : ℕ) (b : Bool) : ℝ :=
  if i = 0 then 12 else if i = 1 then FairCoin.stockValue b + 2 else 2

/-- The market information at the integer dates. -/
noncomputable def dates : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ContinuousMarket.sampledFiltration FairCoin.market.𝓕 (Nat.mono_cast (α := ℝ≥0))

private theorem discountDenom_eq (i : ℕ) : DCF.discountDenom (fun _ ↦ 0) 0 i = 1 := by
  rw [DCF.discountDenom_zero_eq_pow (r := 0) (fun _ _ ↦ rfl)]
  norm_num

private theorem gains_eq (n : ℕ) (hn : n ≤ 2) (b : Bool) :
    DCF.discountedGains (fun _ ↦ 0) cashflow value n b = 2 * FairCoin.market.asset () n b + 2 := by
  have hA (i : ℕ) (hi : 1 ≤ i) : FairCoin.market.asset () i b = FairCoin.stockValue b :=
    FairCoin.asset_of_one_le (by exact_mod_cast hi) b
  have hsum (k : ℕ) : ∑ i ∈ Finset.range (k + 1), cashflow i b = k * FairCoin.stockValue b := by
    induction k with
    | zero => simp [cashflow]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [cashflow]
      ring
  simp only [DCF.discountedGains, DCF.discountedPayments, discountDenom_eq, inv_one, one_smul,
    Pi.add_apply, Finset.sum_apply, hsum]
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · norm_num [value, FairCoin.asset_zero]
  · rw [hA 1 le_rfl]
    norm_num [value]
    ring
  · rw [hA 2 one_le_two]
    norm_num [value]
    ring

private theorem gains_martingale :
    Martingale (fun n ↦ DCF.discountedGains (fun _ ↦ 0) cashflow value (min n 2)) dates
      FairCoin.law := by
  have h := ContinuousMarket.martingale_comp_monotone (FairCoin.isPricingMeasure_law.martingale ())
    (Nat.mono_cast (α := ℝ≥0))
  have h' := (h.add h).add (martingale_const dates FairCoin.law (2 : ℝ))
  have he : (fun n ↦ DCF.discountedGains (fun _ ↦ 0) cashflow value (min n 2)) =
      (fun n : ℕ ↦ FairCoin.market.deflated () (min (n : ℝ≥0) 2)) +
        (fun n : ℕ ↦ FairCoin.market.deflated () (min (n : ℝ≥0) 2)) + fun _ _ ↦ (2 : ℝ) := by
    funext n b
    have hn : min (n : ℝ≥0) 2 = ((min n 2 : ℕ) : ℝ≥0) := by rw [Nat.cast_min, Nat.cast_ofNat]
    simp only [Pi.add_apply, gains_eq _ (min_le_right n 2), Market.deflated,
      FairCoin.numeraire_eq, div_one,
      hn]
    ring
  rw [he]
  exact h'

private theorem cashflow_eval (i : ℕ) (b : Bool) :
    cashflow i b = (payoff i).eval (scenarioAt FairCoin.market.asset b) := by
  rcases i with _ | i
  · simp [cashflow, payoff, Payoff.eval]
  · have h : (1 : ℝ≥0) ≤ ((i + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_add_left 1 i
    simp only [cashflow, payoff, Nat.add_one_ne_zero, ite_false, Payoff.eval, scenarioAt]
    exact (FairCoin.asset_of_one_le h b).symm

private theorem payoff_observed (i : ℕ) : ∀ p ∈ (payoff i).obsList, p.2 ≤ (i : ℝ≥0) := by
  intro p hp
  unfold payoff at hp
  split_ifs at hp <;> simp_all [Payoff.obsList]

/-- The claim satisfies the cashflow valuation hypotheses, its ex-dividend value before date 2
is the discounted cash flow value, and its deflated gains are the discounted gains. -/
theorem dynamicValue :
    FairCoin.market.CashflowValueInputs FairCoin.law claim ∧ ∀ t < 2,
      FairCoin.market.exDividendPriceAt FairCoin.law (t : ℕ) claim =ᵐ[FairCoin.law] value t ∧
      FairCoin.market.deflatedGains FairCoin.law claim (t : ℕ) =ᵐ[FairCoin.law]
        DCF.discountedGains (fun _ ↦ 0) cashflow value t :=
  DCF.dynamicValue_payFlows_withContinuation (M := FairCoin.market) (F := dates) (V := value)
    (a := payoff) (b := .const 2) (u := 2) FairCoin.isPricingMeasure_law gains_martingale (fun _ _
      ↦ by norm_num)
    (fun _ _ ↦ rfl) (fun i _ ω ↦ by rw [FairCoin.deflator_eq, discountDenom_eq, inv_one])
    (fun i _ b ↦ cashflow_eval i b) (fun _ ↦ rfl) (fun i _ ↦ payoff_observed i)
    (by simp [Payoff.obsList]) (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite

/-! ### The hedge -/

/-- The stock market is complete on the dates 0, 1, 2. -/
theorem complete : IsCompleteMarket dates FairCoin.market.P (fun n ↦
    FairCoin.market.deflatedVector n) 2 := by
  intro H _ _
  let h : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ ↦ (H true - H false) / 6
  refine ⟨(H true + H false) / 2, fun _ _ ↦ h, fun _ _ ↦ stronglyMeasurable_const,
    ⟨‖h‖, fun _ _ _ ↦ le_rfl⟩, .of_forall fun b ↦ ?_⟩
  have h1 : FairCoin.market.asset () ((1 : ℕ) : ℝ≥0) b = FairCoin.stockValue b :=
    FairCoin.asset_of_one_le (by norm_num) b
  have h2 : FairCoin.market.asset () ((2 : ℕ) : ℝ≥0) b = FairCoin.stockValue b :=
    FairCoin.asset_of_one_le (by norm_num) b
  simp only [martingaleTransform, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    PiLp.inner_apply, Fintype.sum_unique, PiLp.sub_apply, Market.deflatedVector,
    Market.deflated, FairCoin.numeraire_eq, div_one, h, RCLike.inner_apply, conj_trivial]
  change H b = _ + ((FairCoin.market.asset () ((1 : ℕ) : ℝ≥0) b - FairCoin.market.asset () ((0 :
    ℕ) : ℝ≥0) b) * _
    + (FairCoin.market.asset () ((2 : ℕ) : ℝ≥0) b - FairCoin.market.asset () ((1 : ℕ) : ℝ≥0) b) * _)
  rw [h1, h2, Nat.cast_zero, FairCoin.asset_zero]
  cases b <;> simp [FairCoin.stockValue] <;> ring

/-- The claim is issued at 12. -/
theorem price_claim : FairCoin.market.price FairCoin.law claim = 12 := by
  have h : FairCoin.market.cashflowPV claim = fun b ↦ 2 * FairCoin.stockValue b + 2 := by
    funext b
    rw [Market.cashflowPV, claim, HasCashflows.pathPV_contract, Contract.pathPV_both,
      Contract.pathPV_pay, pathPV_payFlows]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, FairCoin.deflator_eq, ← cashflow_eval,
      Payoff.eval, cashflow]
    norm_num
    ring
  rw [Market.price_eq_integral_cashflowPV, h, FairCoin.integral_eq]
  norm_num [FairCoin.stockValue]

/-- **The funded hedge.** Starting from 12, predictable holdings produce on date 1 the payment
made plus the value of the payments still due. Their gain is that of two shares, and the account
net of the payment is the ex-dividend price. -/
theorem funded_hedge :
    ∃ φ : ℕ → Bool → EuclideanSpace ℝ Unit,
      (∀ n < (2 : ℕ), StronglyMeasurable[FairCoin.market.𝓕 (n : ℕ)] (φ (n + 1))) ∧
      ∀ b, martingaleTransform φ (fun n ↦ FairCoin.market.deflatedVector n) 1 b
          = 2 * (FairCoin.stockValue b - 5) ∧
        12 + martingaleTransform φ (fun n ↦ FairCoin.market.deflatedVector n) 1 b
          - FairCoin.market.paidPV ((1 : ℕ) : ℝ≥0) claim b
          = FairCoin.market.exDividendPriceAt FairCoin.law ((1 : ℕ) : ℝ≥0) claim b := by
  have : IsFiniteMeasure FairCoin.market.P := inferInstanceAs (IsFiniteMeasure FairCoin.law)
  obtain ⟨φ, hφ, -, h⟩ := DCF.exists_predictable_gains_discountedGains (M := FairCoin.market)
    (F := dates) (V := value) (a := payoff) (b := .const 2) (u := 2) FairCoin.isPricingMeasure_law
      complete
    gains_martingale (fun _ _ ↦ by norm_num) (fun _ _ ↦ rfl)
    (fun i _ ω ↦ by rw [FairCoin.deflator_eq, discountDenom_eq, inv_one])
    (fun i _ b ↦ cashflow_eval i b) (fun _ ↦ rfl) (fun i _ ↦ payoff_observed i)
    (by simp [Payoff.obsList]) (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite
  refine ⟨φ, hφ, fun b ↦ ?_⟩
  have h1 := congrFun (FairCoin.eq_of_ae (h 1 (by norm_num))) b
  change FairCoin.market.price FairCoin.law claim + _ = _ at h1
  rw [price_claim, gains_eq _ one_le_two, FairCoin.asset_of_one_le (by norm_num)] at h1
  have hx := congrFun (FairCoin.eq_of_ae ((dynamicValue.2 1 (by norm_num)).2)) b
  have hv := congrFun (FairCoin.eq_of_ae ((dynamicValue.2 1 (by norm_num)).1)) b
  change FairCoin.market.paidPV ((1 : ℕ) : ℝ≥0) claim b +
    FairCoin.market.deflator ((1 : ℕ) : ℝ≥0) b * FairCoin.market.exDividendPriceAt FairCoin.law
      ((1 : ℕ) : ℝ≥0)
      claim b
      = _ at hx
  rw [FairCoin.deflator_eq, one_mul, gains_eq _ one_le_two, FairCoin.asset_of_one_le (by
    norm_num)] at hx
  exact ⟨by linarith, by linarith⟩

/-! ### The stock as numéraire -/

/-- The deflated stock is a martingale up to date 2. -/
private theorem stock_martingale : Martingale
    (fun t ω ↦ FairCoin.market.asset () (min t 2) ω / FairCoin.market.numeraire (min t 2) ω)
      FairCoin.market.𝓕 FairCoin.law :=
  FairCoin.isPricingMeasure_law.martingale ()

/-- The market with the stock as unit of account. -/
noncomputable def stockMarket : Market Unit Bool :=
  FairCoin.market.withNumeraire (FairCoin.market.asset ()) FairCoin.asset_pos
    (FairCoin.market.asset_adapted ())

/-- The pricing law of the stock numéraire. -/
noncomputable def stockLaw : Measure Bool :=
  numeraireMeasure FairCoin.law (FairCoin.market.numeraire 2) (FairCoin.market.asset () 2) 1 5

/-- The stock law prices the market with the stock as numéraire. -/
theorem stockLaw_prices : stockMarket.IsPricingMeasure 2 stockLaw :=
  FairCoin.isPricingMeasure_law.withNumeraire FairCoin.asset_pos (FairCoin.market.asset_adapted
    ()) (FairCoin.numeraire_eq 0) FairCoin.asset_zero
    stock_martingale

/-- The density is 8/5 in the high state and 2/5 in the low state, so the high state has
probability 4/5 under the stock law. -/
theorem stockLaw_high : stockLaw {true} = ENNReal.ofReal (4 / 5) := by
  have hQ : FairCoin.law {true} = ENNReal.ofReal (1 / 2) := by
    rw [← FairCoin.real_singleton true, ofReal_measureReal]
  rw [stockLaw, numeraireMeasure, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, hQ, numeraireDensity, FairCoin.numeraire_eq,
    FairCoin.asset_of_one_le (by norm_num), ← ENNReal.ofReal_mul (by norm_num
      [FairCoin.stockValue])]
  norm_num [FairCoin.stockValue]

/-- The ex-dividend values of the claim do not depend on the numéraire. -/
theorem exDividend_stockNumeraire (s : ℝ≥0) :
    stockMarket.exDividendPriceAt stockLaw s claim =ᵐ[FairCoin.law]
      FairCoin.market.exDividendPriceAt FairCoin.law s claim := by
  let d : ℕ → ℝ≥0 := fun i ↦ (min i 2 : ℕ)
  let a : ℕ → Payoff Unit := fun i ↦ if i < 3 then payoff i else .const 2
  have hc : claim = payFlows d a 4 := rfl
  have hobs (i : ℕ) (hi : i < 4) : ∀ p ∈ (a i).obsList, p.2 ≤ d i := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [a, d, payoff, Payoff.obsList]
  have hd (i : ℕ) (_ : i < 4) : d i ≤ 2 :=
    (Nat.cast_le.mpr (min_le_right i 2)).trans_eq Nat.cast_ofNat
  rw [hc]
  exact Market.exDividendPriceAt_payFlows_withNumeraire (M := FairCoin.market) (Q := FairCoin.law)
    FairCoin.asset_pos
    (FairCoin.market.asset_adapted ()) (FairCoin.numeraire_eq 0) FairCoin.asset_zero
      stock_martingale d a 4 hd hobs
    (fun _ _ ↦ Integrable.of_finite) s

/-! ### Stopping at a date that depends on the state -/

/-- Stop on date 1 in the high state and on date 2 in the low state. -/
def stop (b : Bool) : WithTop ℝ≥0 := ((if b then 1 else 2 : ℝ≥0) : WithTop ℝ≥0)

/-- The rule is a stopping time: before date 1 it has stopped in no state, and from date 1
on the state is known. -/
theorem isStoppingTime_stop : IsStoppingTime FairCoin.market.𝓕 stop := by
  intro t
  by_cases ht : t < 1
  · have h : {b | stop b ≤ (t : WithTop ℝ≥0)} = ∅ := by
      refine eq_empty_of_forall_notMem fun b hb ↦ ?_
      have h1 : (if b then 1 else 2 : ℝ≥0) ≤ t := WithTop.coe_le_coe.mp hb
      refine (lt_of_lt_of_le ht (le_trans ?_ h1)).false
      split_ifs <;> norm_num
    rw [h]
    exact @MeasurableSet.empty _ (FairCoin.market.𝓕 t)
  · change MeasurableSet[Market.dateFiltration Bool 1 t] _
    rw [Market.dateFiltration_of_not_lt ht]
    exact .of_discrete

/-- At issue the value is the mean of the payments up to the stopping date plus the value of
what remains there: 18 in the high state and 6 in the low state. -/
theorem value_at_stopping :
    FairCoin.law[fun b ↦ if b then (18 : ℝ) else 6 |
        (isStoppingTime_const FairCoin.market.𝓕 (0 : ℝ≥0)).measurableSpace] =ᵐ[FairCoin.law] fun _
          ↦ 12 := by
  have h := Market.exDividendPriceAt_stopping_recursion dynamicValue.1
    (isStoppingTime_const FairCoin.market.𝓕 (0 : ℝ≥0)) isStoppingTime_stop
    (fun b ↦ WithTop.coe_le_coe.mpr zero_le) (T := 2)
    (fun b ↦ WithTop.coe_le_coe.mpr (by split_ifs <;> norm_num)) (grid := {0})
    (fun _ ↦ ⟨0, by simp, rfl⟩) (finite_range stop).countable
  have h0 : FairCoin.market.exDividendPriceAt FairCoin.law 0 claim = fun _ ↦ 12 := by
    have h := FairCoin.eq_of_ae ((dynamicValue.2 0 (by norm_num)).1)
    rw [Nat.cast_zero] at h
    exact h
  have h1 : FairCoin.market.exDividendPriceAt FairCoin.law 1 claim = fun b ↦ FairCoin.stockValue b
    + 2 := by
    have h := FairCoin.eq_of_ae ((dynamicValue.2 1 (by norm_num)).1)
    rw [Nat.cast_one] at h
    exact h
  have h2 : FairCoin.market.exDividendPriceAt FairCoin.law 2 claim = 0 := by
    refine Market.exDividendPriceAt_eq_zero_of_dates_le 2 fun b p hp ↦ ?_
    change p ∈ claim.cashflows (scenarioAt FairCoin.market.asset b) at hp
    simp only [claim, payFlows, Contract.cashflows, List.mem_append, List.mem_singleton,
      List.not_mem_nil, false_or] at hp
    rcases hp with ((rfl | rfl) | rfl) | rfl <;> norm_num
  have hpay : (fun b ↦ FairCoin.market.intervalPV (0 : ℝ≥0) (if b then 1 else 2) claim b +
      FairCoin.market.deflator (if b then 1 else 2) b *
        FairCoin.market.exDividendPriceAt FairCoin.law (if b then 1 else 2) claim b) =
      fun b ↦ if b then (18 : ℝ) else 6 := by
    funext b
    have hpv (v : ℝ≥0) : FairCoin.market.intervalPV 0 v claim b =
        (∑ i ∈ Finset.range 3, (if 0 < (i : ℝ≥0) ∧ (i : ℝ≥0) ≤ v then 1 else 0) * cashflow i b)
          + (if 0 < ((2 : ℕ) : ℝ≥0) ∧ ((2 : ℕ) : ℝ≥0) ≤ v then 1 else 0) * 2 := by
      rw [Market.intervalPV, HasCashflows.intervalPV, claim, HasCashflows.pathPV_contract,
        Contract.pathPV_both, Contract.pathPV_pay, pathPV_payFlows]
      simp only [FairCoin.deflator_eq, ← cashflow_eval, Payoff.eval]
    rw [FairCoin.deflator_eq, one_mul, hpv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, h2]
      norm_num [Finset.sum_range_succ, cashflow, FairCoin.stockValue]
    · simp only [↓reduceIte, h1]
      norm_num [Finset.sum_range_succ, cashflow, FairCoin.stockValue]
  have hl : stoppedValue (fun t ω ↦ FairCoin.market.deflator t ω *
    FairCoin.market.exDividendPriceAt FairCoin.law t
    claim ω)
      (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) = fun _ ↦ (12 : ℝ) := by
    funext b
    change FairCoin.market.deflator 0 b * FairCoin.market.exDividendPriceAt FairCoin.law 0 claim b
      = 12
    rw [FairCoin.deflator_eq, one_mul, h0]
  rw [hl] at h
  have hr : (fun ω ↦ FairCoin.market.intervalPV ((fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) ω).untopA
        (stop ω).untopA claim ω +
      stoppedValue (fun t v ↦ FairCoin.market.deflator t v * FairCoin.market.exDividendPriceAt
        FairCoin.law t claim v)
        stop ω) = fun b ↦ if b then (18 : ℝ) else 6 :=
    hpay
  rw [hr] at h
  exact h.symm

/-! ### Netting a two-trade book -/

/-- The claim and a fixed liability of 7 due on date 2. -/
noncomputable def book : Fin 2 → Contract Unit := ![claim, .pay 2 (.const (-7))]

private theorem liability_value :
    FairCoin.market.exDividendPriceAt FairCoin.law 1 (Contract.pay 2 (.const (-7)) : Contract
      Unit) =
      fun _ ↦ -7 := by
  have h : FairCoin.market.remainingPV 1 (Contract.pay 2 (.const (-7)) : Contract Unit) =
      fun _ ↦ (-7 : ℝ) := by
    funext b
    have h12 : (1 : ℝ≥0) < 2 := by norm_num
    simp [Market.remainingPV, HasCashflows.remainingPV, Contract.pathPV_pay, h12,
      FairCoin.deflator_eq,
      Payoff.eval]
  unfold Market.exDividendPriceAt
  rw [h, condExp_const (FairCoin.market.𝓕.le 1)]
  funext b
  rw [FairCoin.deflator_eq, div_one]

private theorem claim_value :
    FairCoin.market.exDividendPriceAt FairCoin.law 1 claim = fun b ↦ FairCoin.stockValue b + 2 := by
  have h := FairCoin.eq_of_ae ((dynamicValue.2 1 (by norm_num)).1)
  rw [Nat.cast_one] at h
  exact h

/-- On date 1 the net value of the book is the stock value less 5: 3 or −3. -/
theorem book_mark :
    FairCoin.market.netExDividendValue FairCoin.law Finset.univ book 1 = fun b ↦
      FairCoin.stockValue b - 5 := by
  funext b
  simp only [Market.netExDividendValue, Fin.sum_univ_two, book, Matrix.cons_val_zero,
    Matrix.cons_val_one, claim_value, liability_value]
  ring

/-- The expected exposure of the netted book on date 1 is 3/2. Without netting the two
positions contribute 7. -/
theorem book_exposure :
    CVA.expectedExposure (fun t ↦ FairCoin.market.netExDividendValue FairCoin.law Finset.univ book
      t.toNNReal) FairCoin.law 1
        = 3 / 2 ∧
    ∑ i : Fin 2, CVA.expectedExposure
      (fun t ↦ FairCoin.market.exDividendPriceAt FairCoin.law t.toNNReal (book i)) FairCoin.law 1
        = 7 := by
  constructor
  · rw [CVA.expectedExposure, Real.toNNReal_one, book_mark, FairCoin.integral_eq]
    norm_num [FairCoin.stockValue]
  · simp only [Fin.sum_univ_two, CVA.expectedExposure, Real.toNNReal_one, book,
      Matrix.cons_val_zero, Matrix.cons_val_one, claim_value, liability_value, FairCoin.integral_eq]
    norm_num [FairCoin.stockValue]

end MathFinLib.Examples.FundedDividendHedge
