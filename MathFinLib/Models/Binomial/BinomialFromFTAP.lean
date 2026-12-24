/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAPTwoState
public import MathFinLib.Pricing.PricingKernel
public import MathFinLib.Models.Binomial.ReplicatingUniqueness

/-!
# The one-period binomial price is the two-state FTAP pricing kernel

`Models/Binomial/Model.lean` evaluates the two payoffs at the discounted CRR state prices.
`binomialOptionPriceOnePeriod_eq_formula` gives the expression `e^{−r}·(q·V_u + (1−q)·V_d)`
with `q = crrUpProb u d r = (e^r − d)/(u − d)`, and the model checks it
against the replicating portfolio. In a market with two states and excess returns `z_up` and
`z_down` the martingale measure has the weights `centringWeight z_up z_down` and
`centringWeight z_down z_up` (`Pricing/FTAP/FTAPTwoState.lean`), and `Pricing/PricingKernel.lean`
discounts them into state prices and the linear pricing functional `pricingKernelTwoState`.

This file connects the two. Under `BinomialNoArb u d r` the binomial excess returns
`z_up = u − e^r > 0`, `z_down = d − e^r < 0` have opposite signs, the martingale weights
are `q` and `1 − q` (`centringWeight_binomial_up`, `centringWeight_binomial_down`), and so the
binomial price is the pricing-kernel price
(`binomialOptionPriceOnePeriod_eq_pricingKernel`). With the uniqueness of the replicating
portfolio (`Models.Binomial.ReplicatingUniqueness`) this gives the law of one price in both
readings: every replicating portfolio costs the FTAP state-price value of the claim
(`binomial_replication_cost_eq_pricingKernel`).

For a single period and two states, `binomialOptionPriceOnePeriod` agrees with the pricing
kernel built from the FTAP weights.

## Main results

* `binomial_excess_return_signs`, `binomial_emm_exists`, `binomial_no_arbitrage`: the signs of the
  excess returns, an EMM, and no arbitrage for the binomial excess-return market.
* `centringWeight_binomial_up`, `centringWeight_binomial_down`: the martingale weights are `q` and
  `1 − q`.
* `binomialOptionPriceOnePeriod_eq_pricingKernel`: the binomial price is the two-state
  pricing kernel `pricingKernelTwoState (u − e^r) (d − e^r) r`.
* `binomial_replication_cost_eq_pricingKernel`: for `S₀ > 0` and `BinomialNoArb`, every
  replicating portfolio costs that price.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  §1.1

## Tags

fundamental theorem of asset pricing, state prices, pricing kernel, risk-neutral probability,
law of one price, two-state market, MSC 91G20, MSC 91G10, JEL G12
-/

@[expose] public section

namespace MathFinLib

/-- **Excess-return signs from `BinomialNoArb`**: under `d < e^r < u`,
the up-state excess return `z_u = u − e^r > 0` and the down-state
excess return `z_d = d − e^r < 0`. -/
theorem binomial_excess_return_signs {u d r : ℝ} (h : BinomialNoArb u d r) :
    0 < u - Real.exp r ∧ d - Real.exp r < 0 :=
  ⟨sub_pos.mpr h.lt_u, sub_neg.mpr h.d_lt⟩

/-- **The binomial market has an EMM**: under `BinomialNoArb` the excess returns `u − e^r` and
`d − e^r` have opposite signs. -/
theorem binomial_emm_exists {u d r : ℝ} (h : BinomialNoArb u d r) :
    HasEMMMultiState fun _ : Fin 1 ↦ ![u - Real.exp r, d - Real.exp r] :=
  hasEMMMultiState_two_iff.2 <| Or.inr <|
    mul_neg_of_pos_of_neg (binomial_excess_return_signs h).1 (binomial_excess_return_signs h).2

/-- **The martingale weight of the up state is the binomial up-probability**
`q = (e^r − d) / (u − d)`. No hypothesis is needed. -/
theorem centringWeight_binomial_up (u d r : ℝ) :
    centringWeight (u - Real.exp r) (d - Real.exp r) = crrUpProb u d r := by
  rw [centringWeight, crrUpProb, sub_sub_sub_cancel_right, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- **The martingale weight of the down state is `1 − q`** under `BinomialNoArb`. -/
theorem centringWeight_binomial_down {u d r : ℝ} (h : BinomialNoArb u d r) :
    centringWeight (d - Real.exp r) (u - Real.exp r) = 1 - crrUpProb u d r := by
  rw [one_sub_crrUpProb h, centringWeight, sub_sub_sub_cancel_right]

/-- **No-arbitrage in the binomial market** (forward FTAP applied):
`BinomialNoArb` ⟹ no portfolio can produce a sure non-negative excess
return with at least one strictly positive outcome. -/
theorem binomial_no_arbitrage {u d r : ℝ} (h : BinomialNoArb u d r) :
    ¬ HasArbitrageMultiState fun _ : Fin 1 ↦ ![u - Real.exp r, d - Real.exp r] :=
  noArbitrage_of_emm_multi _ (binomial_emm_exists h)

/-- **The one-period binomial price is the FTAP pricing kernel.** Under `BinomialNoArb`, the
risk-neutral price `e^{−r}·(q·V_u + (1−q)·V_d)` equals the two-state state-price value
`ψ_up·V_u + ψ_down·V_d` whose state prices `ψ` are the discounted martingale weights of the excess
returns `(u − e^r, d − e^r)`. -/
theorem binomialOptionPriceOnePeriod_eq_pricingKernel {u d r : ℝ} (h : BinomialNoArb u d r)
    (V_u V_d : ℝ) :
    binomialOptionPriceOnePeriod u d r V_u V_d =
      pricingKernelTwoState (u - Real.exp r) (d - Real.exp r) r V_u V_d := by
  simp only [pricingKernelTwoState, statePricePricing, statePricesTwoState,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    centringWeight_binomial_up, centringWeight_binomial_down h,
    binomialOptionPriceOnePeriod_eq_formula]
  ring

/-- **Law of one price, FTAP form.** Under `BinomialNoArb` and `S₀ > 0`, every portfolio
`(Δ, B)` replicating `(V_u, V_d)` costs the FTAP state-price value of the claim:
`Δ·S₀ + B = pricingKernelTwoState (u − e^r) (d − e^r) r V_u V_d`. Combines the uniqueness
of the replicating portfolio (`binomial_replication_cost_eq_price`) with
`binomialOptionPriceOnePeriod_eq_pricingKernel`. -/
theorem binomial_replication_cost_eq_pricingKernel {S₀ u d r V_u V_d Δ B : ℝ} (hS₀ : 0 < S₀)
    (h : BinomialNoArb u d r) (h_up : Δ * (S₀ * u) + B * Real.exp r = V_u)
    (h_down : Δ * (S₀ * d) + B * Real.exp r = V_d) :
    Δ * S₀ + B = pricingKernelTwoState (u - Real.exp r) (d - Real.exp r) r V_u V_d :=
  (binomial_replication_cost_eq_price hS₀ h h_up h_down).trans
    (binomialOptionPriceOnePeriod_eq_pricingKernel h V_u V_d)

end MathFinLib
