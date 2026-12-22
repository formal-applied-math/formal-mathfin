/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How often to rebalance a sold call

A seller receives the Black–Scholes premium for a one-year call struck at `100`, with spot `100`,
rate `5%` and volatility `20%`, and holds the call delta between equally spaced rebalancing dates.
The driver is BrownianMotion's canonical Brownian motion, and its law `gaussianLimit` is used here
as the **risk-neutral** law: the stock drifts at the rate `5%`. Losses are in units of time-zero
currency.

The seller's `97.5%` expected shortfall is at most `5` for every grid of at least `650` dates, and
at most `5/2` once such a grid is refined fourfold. The numbers `650` and `5` come from the
library's upper bound. They are sufficient for the guarantee and are not claimed to be the smallest
number of dates or the exact shortfall. Nothing here bounds the shortfall under a physical law with
another drift, and there are no transaction costs.

The parameters are illustrative.

## What the library supplies

* `expectedShortfall_callGridLoss_le` and `tendsto_expectedShortfall_callGridLoss`: the bound of
  order `1/√n` and its limit.
* `uniformCallStrategy_isSelfFinancing`: the rebalanced hedge is funded from the premium through
  the bank account.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management*][McNeilFreyEmbrechts],
  §2.3

## Tags

European call, delta hedging, time discretisation, expected shortfall, self-financing strategy,
MSC 91G20, MSC 91G70, JEL G13, JEL G32
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib MathFinLib.ContinuousMarket MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open scoped NNReal

namespace MathFinLib.Examples.DiscreteDeltaHedge

local notation "hBrownian" => isBrownianReal_brownian.toIsPreBrownianReal

/-- The seller's loss with `n` equally spaced rebalancing dates, under the risk-neutral law. -/
noncomputable def sellerLoss (n : ℕ) : (ℝ≥0 → ℝ) → ℝ :=
  callGridLoss gaussianLimit measurable_brownian 100 0.05 0.2 100 1 n

/-- The squared constant of the `97.5%` bound for the sample call is at most `16250`. -/
theorem sample_constant_sq_le : discreteCallESConstant 0.975 0.2 100 1 ^ 2 ≤ 16250 := by
  have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 0.04) (by norm_num))).2
  have he : ((0.2 : ℝ)) ^ 2 * ((1 : ℝ≥0) : ℝ) = 0.04 := by norm_num
  unfold discreteCallESConstant
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), he]
  norm_num at h ⊢
  linarith

private theorem expectedShortfall_sellerLoss_le_of_sq {b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : 0 < n)
    (h : 16250 ≤ b ^ 2 * n) :
    expectedShortfall (sellerLoss n) gaussianLimit 0.975 ≤ b := by
  refine (expectedShortfall_callGridLoss_le (r := 0.05) hBrownian measurable_brownian
    continuous_brownian (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hn).2.trans ?_
  rw [div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))]
  refine (sq_le_sq₀ ?_ (by positivity)).1 ?_
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact sample_constant_sq_le.trans h

/-- With at least `650` rebalancing dates the seller's `97.5%` expected shortfall is between
`0` and `5`. -/
theorem expectedShortfall_le_five {n : ℕ} (hn : 650 ≤ n) :
    0 ≤ expectedShortfall (sellerLoss n) gaussianLimit 0.975 ∧
      expectedShortfall (sellerLoss n) gaussianLimit 0.975 ≤ 5 := by
  have hn0 : 0 < n := by omega
  have hc : (650 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(expectedShortfall_callGridLoss_le (r := 0.05) hBrownian measurable_brownian
    continuous_brownian (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hn0).1, expectedShortfall_sellerLoss_le_of_sq (by norm_num) hn0 ?_⟩
  linarith

/-- Refining such a grid fourfold halves the guaranteed amount. This compares the two
guarantees, not the two shortfalls. -/
theorem expectedShortfall_fourfold_le {n : ℕ} (hn : 650 ≤ n) :
    expectedShortfall (sellerLoss (4 * n)) gaussianLimit 0.975 ≤ 5 / 2 := by
  have hc : (650 : ℝ) ≤ n := by exact_mod_cast hn
  refine expectedShortfall_sellerLoss_le_of_sq (by norm_num) (by omega) ?_
  push_cast
  linarith

/-- Under the risk-neutral law the guarantee can be made as small as desired. -/
theorem expectedShortfall_tendsto_zero :
    Tendsto (fun n ↦ expectedShortfall (sellerLoss n) gaussianLimit 0.975) atTop (𝓝 0) :=
  tendsto_expectedShortfall_callGridLoss (r := 0.05) hBrownian measurable_brownian
    continuous_brownian (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The hedge with `650` dates is self-financing: the premium funds the initial position and
every rebalance goes through the bank account. -/
theorem hedge_isSelfFinancing :
    let M := market gaussianLimit measurable_brownian 100 0.05 0.05 0.2
    let A : SimpleStrategy M.𝓕 ℝ :=
      uniformCallStrategy measurable_brownian 100 0.05 0.2 100 1 650
    letI : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure gaussianLimit)
    IsSelfFinancing
      (itoMarket hBrownian measurable_brownian continuous_brownian 1 100 0.05 0.05 0.2)
      A.shares (A.bankUnits (M.price gaussianLimit (europeanCall 100 1))) :=
  uniformCallStrategy_isSelfFinancing hBrownian measurable_brownian continuous_brownian
    100 0.05 0.2 100 1 650

end MathFinLib.Examples.DiscreteDeltaHedge
