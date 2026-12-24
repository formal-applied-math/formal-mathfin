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
# Pricing kernel of the two-state market

`Pricing/StatePrices.lean` defines the linear pricing functional `V_0(X) = Σ q_i · X_i` of
Arrow–Debreu state prices `q_i`. `Pricing/FTAP/FTAPTwoState.lean` shows that a two-state market with
discounted excess returns `z_up > 0 > z_down` has the pricing weights
`emmWeightUp = −z_down/(z_up − z_down)` and `emmWeightDown = z_up/(z_up − z_down)`
(`emm_of_signs`).

Here the state prices are those weights times the discount factor, `statePricesTwoState`, and
`pricingKernelTwoState` is `statePricePricing` at them, so its linearity, bond price and
monotonicity come from `StatePrices`. That the state prices are nonnegative and sum to the bond
price follows from the signs, that is, from the absence of arbitrage.

## Main definitions

* `statePricesTwoState`: the two-state state-price vector, `exp (-rT)` times the canonical EMM
  weights built from `z_up` and `z_down`.
* `pricingKernelTwoState`: the two-state instance of `statePricePricing` with those state
  prices, applied to the payoff `(X_up, X_down)`.

## Main results

* `statePricesTwoState_nonneg`: under the FTAP sign data `z_up > 0 > z_down`, the state prices
  are non-negative.
* `statePricesTwoState_sum_eq_bond`: under the same data, the state prices sum to `e^{−rT}`
  (the zero-coupon bond price) — Π(`1` payoff) consistency.
* `pricingKernelTwoState_linear`, `pricingKernelTwoState_bond`, `pricingKernelTwoState_nonneg`:
  linearity of the pricing functional, the unit payoff priced at `e^{−rT}`, and non-negative
  payoffs priced non-negatively (the last two under the sign data), consumed from `StatePrices`.
* `stateprice_call_butterfly_nonneg` — the headline: under the sign data, the butterfly
  combination of state-price call values is non-negative, wiring `ConvexPricingFunctional` to
  the FTAP state prices (corpus entry `mf-pricing-kernel-butterfly`).

## References

* [T. Nagy, *From Itô to Black--Scholes: A Machine-Verified Derivation in Lean 4*][Nagy2026], §7

## Tags

stochastic discount factor, state prices, fundamental theorem of asset pricing, Arrow–Debreu,
two-state market, MSC 91G20, MSC 91G15, JEL G12
-/

@[expose] public section

namespace MathFinLib

/-- **Two-state state-price vector**: the EMM weights of the
two-state market (`emm_of_signs`) times the discount factor:

  `q_state_up = e^{−rT} · emmWeightUp`,
  `q_state_down = e^{−rT} · emmWeightDown`. -/
noncomputable def statePricesTwoState (z_up z_down rT : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-rT) * emmWeightUp z_up z_down,
    Real.exp (-rT) * emmWeightDown z_up z_down]

/-- **State prices are non-negative** when the FTAP sign condition
holds (`z_up > 0, z_down < 0`): positivity of the EMM weights
times positivity of the discount factor `e^{−rT}`. -/
theorem statePricesTwoState_nonneg (z_up z_down rT : ℝ)
    (h_up : 0 < z_up) (h_down : z_down < 0) :
    ∀ i, 0 ≤ statePricesTwoState z_up z_down rT i := by
  intro i
  have h_diff_pos : 0 < z_up - z_down := by linarith
  have h_exp_pos : 0 < Real.exp (-rT) := Real.exp_pos _
  have hup : 0 ≤ Real.exp (-rT) * emmWeightUp z_up z_down :=
    mul_nonneg h_exp_pos.le (div_pos (neg_pos.mpr h_down) h_diff_pos).le
  have hdown : 0 ≤ Real.exp (-rT) * emmWeightDown z_up z_down :=
    mul_nonneg h_exp_pos.le (div_pos h_up h_diff_pos).le
  fin_cases i
  · exact hup
  · exact hdown

/-- **State prices sum to the bond price** `e^{−rT}` (the zero-coupon
bond pays `1` in both states; its no-arb price equals `Σ q_state_i · 1
= Σ q_state_i`). This is the *discount-consistency* condition. -/
theorem statePricesTwoState_sum_eq_bond (z_up z_down rT : ℝ)
    (h_up : 0 < z_up) (h_down : z_down < 0) :
    statePricesTwoState z_up z_down rT 0 +
      statePricesTwoState z_up z_down rT 1 = Real.exp (-rT) := by
  have h_diff_ne : z_up - z_down ≠ 0 := by
    have h : 0 < z_up - z_down := by linarith
    exact h.ne'
  change Real.exp (-rT) * emmWeightUp z_up z_down +
      Real.exp (-rT) * emmWeightDown z_up z_down = Real.exp (-rT)
  unfold emmWeightUp emmWeightDown
  field_simp
  ring

/-- **Pricing kernel for a two-state market** (FTAP-derived): the
two-state instance of the `StatePrices` linear pricing functional,

  `V_0(X) = statePricePricing univ q_state ![X_up, X_down]
          = q_state_up · X_up + q_state_down · X_down`,

with `q_state` the discounted EMM weights. -/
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
