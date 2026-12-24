/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What a year in a liquidity pool must earn in fees

A provider deposits one coin worth `100` and `100` in cash in a constant-product pool. A year later
the position is worth twice the square root of the product of the deposits times the coin's price,
and the alternative was to hold the coin and the cash. In every market, under every measure that
makes the hold integrable, the position before fees is worth no more than the hold.

In a Black–Scholes market with zero interest and a volatility of `80 %`, the hold is worth `200`
and the position `200 e^{−2/25}`, about `184.62`. The fees of the year must be worth between
`15.37` and `15.38` today for the provider to break even.

The pool charges no fee here and sits at the market price at the end of the year. The statement is
about the value at one date, not about the path of the pool.

## Main results

* `pool_le_deposit`: in any market the position is worth no more than the deposit.
* `value_deposit`: the deposit is worth `200` in the Black–Scholes market.
* `value_pool`: the position is worth `200 e^{−2/25}`.
* `breakEven_fees`: the difference is between `15.37` and `15.38`.

## References

* [G. Angeris et al., *An analysis of Uniswap markets*][AngerisKaoChiangNoyesChitra2021]

## Tags

impermanent loss, liquidity provider, constant product, automated market maker, break-even fees,
MSC 91G20, JEL G23
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set MathFinLib MathFinLib.Contracts MathFinLib.DeFi
open scoped NNReal

namespace MathFinLib.Examples.ImpermanentLoss

/-- The pool position after one year: one coin and `100` in cash, rebalanced by the pool. -/
noncomputable def pool : Contract Unit := .pay 1 (constantProductPayoff (1 * 100) 1)

/-- The same coin and cash, held for the year. -/
noncomputable def deposit : Contract Unit := .pay 1 (hodlPayoff 1 100 1)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- **The position is never worth more than the deposit**, whatever the model of the price. -/
theorem pool_le_deposit (M : Market Unit Ω) (hS : ∀ ω, 0 < M.asset () 1 ω)
    (hint : Integrable (fun ω ↦ M.deflator 1 ω * (1 * M.asset () 1 ω + 100)) Q) :
    M.price Q pool ≤ M.price Q deposit :=
  price_constantProductPayoff_le_hodl M Q 1 hS one_pos (by norm_num) hint

variable [IsProbabilityMeasure Q] {Z : Ω → ℝ}

/-- The coin starts at `100`, with no interest and a volatility of `80 %`. -/
noncomputable abbrev coin (Z : Ω → ℝ) : Unit → ℝ≥0 → Ω → ℝ :=
  BlackScholes.assets 100 0 (4 / 5) 1 Z

private lemma lognormal (hZ : HasLaw Z (gaussianReal 0 1) Q) : LognormalHyp Q 1 0 (4 / 5) 1 Z :=
  ⟨one_pos, by norm_num, one_pos, hZ⟩

private lemma coin_eq (Z : Ω → ℝ) (ω : Ω) :
    scenarioAt (coin Z) ω () 1 = bsTerminal 1 0 (4 / 5) 1 (Z ω) * 100 / 1 := by
  simp only [scenarioAt, coin, BlackScholes.assets, bsTerminal]
  ring

/-- **The deposit is worth `200`.** -/
theorem value_deposit (hZ : HasLaw Z (gaussianReal 0 1) Q) :
    deposit.value Q (fun _ _ ↦ 1) (coin Z) = 200 := by
  have h := integral_hodlValue_lognormal (x0 := 1) (y0 := 100) one_pos (lognormal hZ)
  rw [deposit, Contract.value_pay]
  simp only [hodlPayoff, Payoff.eval, coin_eq, one_mul] at h ⊢
  rw [h, zero_mul, Real.exp_zero]
  norm_num

/-- **The position is worth `200 e^{−2/25}`.** -/
theorem value_pool (hZ : HasLaw Z (gaussianReal 0 1) Q) :
    pool.value Q (fun _ _ ↦ 1) (coin Z) = 200 * rexp (-(2 / 25)) := by
  have h := integral_lpValue_lognormal (x0 := 1) (y0 := 100) one_pos (by norm_num) (lognormal hZ)
  have hpos (ω : Ω) : 0 < bsTerminal 1 0 (4 / 5) 1 (Z ω) := mul_pos one_pos (Real.exp_pos _)
  rw [pool, Contract.value_pay]
  have hpt (ω : Ω) : 1 * (constantProductPayoff (1 * 100) 1).eval (scenarioAt (coin Z) ω)
      = impermanentLossReservesX 1 100 (bsTerminal 1 0 (4 / 5) 1 (Z ω))
          * (bsTerminal 1 0 (4 / 5) 1 (Z ω) * 100 / 1)
        + impermanentLossReservesY 1 100 (bsTerminal 1 0 (4 / 5) 1 (Z ω)) := by
    have hs : 0 < scenarioAt (coin Z) ω () 1 := by
      rw [coin_eq]
      exact div_pos (mul_pos (hpos ω) (by norm_num)) one_pos
    rw [one_mul, eval_constantProductPayoff one_pos (by norm_num) 1 _ hs, coin_eq,
      show bsTerminal 1 0 (4 / 5) 1 (Z ω) * 100 / 1 * 1 / 100 = bsTerminal 1 0 (4 / 5) 1 (Z ω) by
        ring]
  simp_rw [hpt]
  rw [h]
  norm_num

/-- **The fees that break even** are worth between `15.37` and `15.38`. -/
theorem breakEven_fees (hZ : HasLaw Z (gaussianReal 0 1) Q) :
    deposit.value Q (fun _ _ ↦ 1) (coin Z) - pool.value Q (fun _ _ ↦ 1) (coin Z)
      ∈ Ioo (1537 / 100 : ℝ) (1538 / 100) := by
  have h := Real.exp_bound (x := -(2 / 25)) (by rw [abs_neg, abs_of_pos] <;> norm_num)
    (n := 5) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [value_deposit hZ, value_pool hZ]
  constructor <;> norm_num at * <;> linarith [h.1, h.2]

end MathFinLib.Examples.ImpermanentLoss
