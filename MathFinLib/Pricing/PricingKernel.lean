/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.StatePrices
public import MathFinLib.Pricing.FTAP.FTAPTwoState
public import MathFinLib.Pricing.ConvexPricingFunctional

/-!
# The pricing kernel of a market with two states

In a market with two states and one asset with excess returns `z_up > 0 > z_down`, the martingale
measure has the weights `centringWeight z_up z_down` and `centringWeight z_down z_up`
(`Pricing/FTAP/FTAPTwoState.lean`). Discounted by `e^{−rT}` they are state prices, and with state
prices the value of a claim is the linear functional `statePricePricing` of
`Pricing/StatePrices.lean`.

`statePricesTwoState` is defined by the martingale weights, and `pricingKernelTwoState` is the case
of two states of `statePricePricing`. So the state prices are positive and sum to the bond price
because the weights are positive and sum to one, and linearity and monotonicity are those of the
general functional.

## Main definitions

* `statePricesTwoState`: the state prices, `exp (-rT)` times the weights of the martingale
  measure.
* `pricingKernelTwoState`: the two-state instance of `statePricePricing` with those state
  prices, applied to the payoff `(X_up, X_down)`.

## Main results

* `statePricesTwoState_nonneg`: for `z_up > 0 > z_down` the state prices are non-negative.
* `statePricesTwoState_sum_eq_bond`: they sum to `e^{−rT}`, the price of the zero-coupon bond.
* `pricingKernelTwoState_linear`, `pricingKernelTwoState_bond`, `pricingKernelTwoState_nonneg`:
  linearity of the pricing functional, the unit payoff priced at `e^{−rT}`, and non-negative
  payoffs priced non-negatively (the last two under the sign data), consumed from `StatePrices`.
* `stateprice_call_butterfly_nonneg` — the headline: under the sign data, the butterfly
  combination of state-price call values is non-negative, wiring `ConvexPricingFunctional` to
  the FTAP state prices (corpus entry `mf-pricing-kernel-butterfly`).

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  §1.1
* [T. Nagy, *From Itô to Black--Scholes: A Machine-Verified Derivation in Lean 4*][Nagy2026], §7

## Tags

stochastic discount factor, state prices, fundamental theorem of asset pricing, Arrow–Debreu,
two-state market, MSC 91G20, MSC 91G15, JEL G12
-/

@[expose] public section

namespace MathFinLib

/-- **The state prices of a market with two states**: the weights of the martingale measure,
discounted by `e^{−rT}`. -/
noncomputable def statePricesTwoState (z_up z_down rT : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-rT) * centringWeight z_up z_down, Real.exp (-rT) * centringWeight z_down z_up]

/-- **The state prices are non-negative** when `z_up > 0 > z_down`. -/
theorem statePricesTwoState_nonneg (z_up z_down rT : ℝ)
    (h_up : 0 < z_up) (h_down : z_down < 0) :
    ∀ i, 0 ≤ statePricesTwoState z_up z_down rT i :=
  Fin.forall_fin_two.2
    ⟨(mul_pos (Real.exp_pos _) (centringWeight_pos (mul_neg_of_pos_of_neg h_up h_down))).le,
      (mul_pos (Real.exp_pos _) (centringWeight_pos (mul_neg_of_neg_of_pos h_down h_up))).le⟩

/-- **State prices sum to the bond price** `e^{−rT}` (the zero-coupon
bond pays `1` in both states; its no-arb price equals `Σ q_state_i · 1
= Σ q_state_i`). This is the *discount-consistency* condition. -/
theorem statePricesTwoState_sum_eq_bond (z_up z_down rT : ℝ)
    (h_up : 0 < z_up) (h_down : z_down < 0) :
    statePricesTwoState z_up z_down rT 0 +
      statePricesTwoState z_up z_down rT 1 = Real.exp (-rT) := by
  change Real.exp (-rT) * centringWeight z_up z_down +
      Real.exp (-rT) * centringWeight z_down z_up = Real.exp (-rT)
  rw [← mul_add, centringWeight_add_swap (h_down.trans h_up).ne', mul_one]

/-- **Pricing kernel for a two-state market** (FTAP-derived): the
two-state instance of the `StatePrices` linear pricing functional,

  `V_0(X) = statePricePricing univ q_state ![X_up, X_down]
          = q_state_up · X_up + q_state_down · X_down`,

with `q_state` the discounted weights of the martingale measure. -/
noncomputable def pricingKernelTwoState
    (z_up z_down rT : ℝ) (X_up X_down : ℝ) : ℝ :=
  statePricePricing Finset.univ (statePricesTwoState z_up z_down rT)
    ![X_up, X_down]

/-- **Linearity in payoff** of the two-state pricing kernel:
`V_0(α X + β Y) = α V_0(X) + β V_0(Y)`. Direct consequence of state-price
linearity (`statePricePricing_add` + `statePricePricing_smul`). -/
theorem pricingKernelTwoState_linear
    (z_up z_down rT : ℝ) (α β X_up X_down Y_up Y_down : ℝ) :
    pricingKernelTwoState z_up z_down rT
        (α * X_up + β * Y_up) (α * X_down + β * Y_down) =
      α * pricingKernelTwoState z_up z_down rT X_up X_down +
      β * pricingKernelTwoState z_up z_down rT Y_up Y_down := by
  unfold pricingKernelTwoState
  have h := statePricePricing_add Finset.univ
      (statePricesTwoState z_up z_down rT)
      (fun i ↦ α * (![X_up, X_down] : Fin 2 → ℝ) i)
      (fun i ↦ β * (![Y_up, Y_down] : Fin 2 → ℝ) i)
  have hα := statePricePricing_smul Finset.univ
      (statePricesTwoState z_up z_down rT) (![X_up, X_down] : Fin 2 → ℝ) α
  have hβ := statePricePricing_smul Finset.univ
      (statePricesTwoState z_up z_down rT) (![Y_up, Y_down] : Fin 2 → ℝ) β
  calc statePricePricing Finset.univ (statePricesTwoState z_up z_down rT)
        ![α * X_up + β * Y_up, α * X_down + β * Y_down]
      = statePricePricing Finset.univ (statePricesTwoState z_up z_down rT)
          (fun i ↦ α * (![X_up, X_down] : Fin 2 → ℝ) i +
            β * (![Y_up, Y_down] : Fin 2 → ℝ) i) := by
        congr 1
        funext i
        fin_cases i <;> simp
    _ = α * statePricePricing Finset.univ
            (statePricesTwoState z_up z_down rT) ![X_up, X_down] +
          β * statePricePricing Finset.univ
            (statePricesTwoState z_up z_down rT) ![Y_up, Y_down] := by
        rw [h, hα, hβ]

/-- **Bond pricing via the kernel**: the zero-coupon bond `(1, 1)` is
priced at `e^{−rT}` — the unit payoff through `statePricePricing_one`
plus the state-price sum (`statePricesTwoState_sum_eq_bond`). -/
theorem pricingKernelTwoState_bond
    (z_up z_down rT : ℝ) (h_up : 0 < z_up) (h_down : z_down < 0) :
    pricingKernelTwoState z_up z_down rT 1 1 = Real.exp (-rT) := by
  unfold pricingKernelTwoState
  rw [show (![(1 : ℝ), 1] : Fin 2 → ℝ) = fun _ ↦ (1 : ℝ) from by
    funext i; fin_cases i <;> rfl]
  rw [statePricePricing_one, Fin.sum_univ_two]
  exact statePricesTwoState_sum_eq_bond z_up z_down rT h_up h_down

/-- **No-arbitrage monotonicity** for the two-state pricing kernel:
non-negative payoffs ⟹ non-negative price, via
`statePricePricing_nonneg` + `statePricesTwoState_nonneg`. -/
theorem pricingKernelTwoState_nonneg
    (z_up z_down rT : ℝ) (X_up X_down : ℝ)
    (h_up : 0 < z_up) (h_down : z_down < 0)
    (hXu : 0 ≤ X_up) (hXd : 0 ≤ X_down) :
    0 ≤ pricingKernelTwoState z_up z_down rT X_up X_down := by
  unfold pricingKernelTwoState
  refine statePricePricing_nonneg _ _ _
      (fun i _ ↦ statePricesTwoState_nonneg z_up z_down rT h_up h_down i)
      (fun i _ ↦ ?_)
  fin_cases i
  · exact hXu
  · exact hXd

/-- **No-arbitrage ⟹ butterfly spreads cost ≥ 0** (FTAP + convex pricing).
The FTAP two-state state prices are non-negative
(`statePricesTwoState_nonneg`, a consequence of `z_up > 0 > z_down`), so
the call price `K ↦ statePricePricing univ q (max (S · − K) 0)` is
convex in the strike and the butterfly combination
`C(K₁) − 2·C((K₁+K₃)/2) + C(K₃)` is non-negative
(`Pricing/ConvexPricingFunctional.callPrice_finiteState_butterfly_nonneg`).

This is the canonical static no-arbitrage constraint on observed option
prices — butterfly spreads cannot have negative cost — derived here from the
FTAP state-price construction rather than assumed. It is the first downstream
consumer of `ConvexPricingFunctional`, wiring the convex-pricing principle to
the FTAP / state-price framework. -/
theorem stateprice_call_butterfly_nonneg
    (z_up z_down rT : ℝ) (h_up : 0 < z_up) (h_down : z_down < 0)
    (S : Fin 2 → ℝ) (K₁ K₃ : ℝ) :
    0 ≤ statePricePricing Finset.univ (statePricesTwoState z_up z_down rT)
          (fun i ↦ max (S i - K₁) 0)
        - 2 * statePricePricing Finset.univ (statePricesTwoState z_up z_down rT)
          (fun i ↦ max (S i - (K₁ + K₃) / 2) 0)
        + statePricePricing Finset.univ (statePricesTwoState z_up z_down rT)
          (fun i ↦ max (S i - K₃) 0) :=
  callPrice_finiteState_butterfly_nonneg Finset.univ S
    (statePricesTwoState z_up z_down rT)
    (fun i _ ↦ statePricesTwoState_nonneg z_up z_down rT h_up h_down i) K₁ K₃

end MathFinLib
