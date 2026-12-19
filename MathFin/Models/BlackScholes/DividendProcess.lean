/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.DiscreteDividends
public import MathFin.Models.BlackScholes.Market
public import MathFin.Models.BlackScholes.ImpliedVolatility
public import MathFin.Models.BlackScholes.Dividends
public import MathFin.Contracts.Instruments.FixedIncome
public import MathFin.Pricing.NoArbitrageDerivations

/-!
# The discrete-dividend process layer

An affine dividend schedule pays a cash amount `α i` and a proportional amount `β i` at each
ex-date, so the price drops from the pre-ex-date level `S` to `S · (1 − β i) − α i`
(White 2012, eq. (18), following Buehler 2010 and Bermúdez 2006). `DiscreteDividends.lean`
carries the value level for cash dividends: the adjusted forward, the ex-date strike map on
the call side, the escrowed forward. This module adds the process level and the option-level
identities:

* **The affine recursion** `affineDrop`: the ex-dividend price after the first `k` ex-dates,
  and the carried-value identity that sums the recursion in closed form.
* **The reinvestment ladder and the growth factor** (eqs. (20), (24)): a position of shares
  multiplies by `1 / (1 − β i)` at each ex-date (the proportional part buys shares, the cash
  part is carried as bonds), and the growth factor at the flat rate `r` is
  `R = e^{r Δ} · ∏ (1 − β i)`.
* **The affine forward** (eq. (26)): at the state prices of
  `forward_price_from_no_arbitrage` with the ladder's stock constraint, the fair forward on
  the terminal value alone is `F = R · (S₀ − ∑ α i · e^{−r τ i} / ∏_{j < i} (1 − β j))`; at
  `β = 0` this is `DiscreteDividends.lean`'s cash-only forward (Hull, eq. (5.2)).
* **The stock floor** (eq. (27)): nonnegative state prices and nonnegative terminal prices
  make the spot dominate the ladder-discounted value of the remaining cash dividends,
  `S₀ ≥ ∑ α i · e^{−r τ i} / ∏_{j < i} (1 − β j)`.
* **Parity and bounds with discrete dividends** (Hull, eqs. (11.8) to (11.10)): the put-side
  ex-date strike map (the call side is `DiscreteDividends.lean`'s), and
  `c + D + K e^{−rT} = p + S₀` with `D` the price of the dividend schedule
  `fixedFlows`, giving the lower bounds
  `c ≥ max (S₀ − D − K e^{−rT}, 0)` and `p ≥ max (D + K e^{−rT} − S₀, 0)`.
* **Proportional discrete dividends are a continuous yield for Europeans**: if
  `e^{−qT} = ∏ (1 − β i)`, the expected discounted payoff of the proportional model is the
  continuous-yield formula `bsDivCallFormula K r q σ S₀ T` exactly.
* **The escrowed value and the ex-date implied-volatility jump** (Hull, ch. 15): the escrowed
  value function is invariant under moving an ex-date dividend from the still-to-come
  deduction to the already-paid spot, while the volatility that reproduces the same value at
  the reduced spot strictly exceeds the pre-ex-date volatility whenever the value stays in
  the no-arbitrage range there.

The piecewise-lognormal discrete-dividend model has no closed-form vanilla price, and none is
claimed here (Healy 2021); the escrowed value is Hull's substitution model, exact for the
forward and an approximation in general.

## Main definitions

* `MathFin.affineDrop β α k S`: the ex-dividend price after the first `k` ex-dates of the
  affine schedule.
* `MathFin.retentionProd β i`: the retention product `∏_{j < i} (1 − β j)` of the ladder.
* `MathFin.dividendGrowthFactor r Δ β n`: the growth factor `R = e^{r Δ} · ∏_{i < n} (1 − β i)`
  at the flat rate `r` over a horizon of length `Δ` (White, eq. (24), `P = e^{−r Δ}`).
* `MathFin.cumDividendPut C K T`: the European put with strike `K` on the stock whose terminal
  price is the ex-dividend value, as a contract on the stock's dividend-free twin.
* `MathFin.escrowedCallValue I K r σ S T`: the escrowed substitution — the Black–Scholes
  formula at the spot reduced by the dividends' present value `I`.

## Main results

* `MathFin.affineDrop_carry_eq`: the carried-value identity — the initial value grown by the
  retention product equals the ex-dividend value plus the carried dividends.
* `MathFin.forward_price_affineDividends`: the affine-dividend forward at the state prices
  (White, eq. (26)).
* `MathFin.stockFloor_affineDividends`, `MathFin.stockFloor_cashDividends`: the stock floor
  (White, eq. (27)); the cash-only form is `S₀ ≥ ∑ α i · e^{−r τ i}`.
* `MathFin.cumDividendPut_equiv`, `MathFin.price_cumDividendPut`,
  `MathFin.price_cumDividendPut_eq_bsShiftedStrike`: the put-side strike map, static and
  priced.
* `MathFin.price_fixedFlows_blackScholes`: the dividend schedule's price in the
  Black–Scholes market.
* `MathFin.price_cumDividendParity`: parity with discrete dividends, `c + D + K e^{−rT} = p + S₀`
  (Hull, eq. (11.10)).
* `MathFin.price_cumDividendCall_ge`, `MathFin.price_cumDividendPut_ge`: the lower bounds
  (Hull, eqs. (11.8) and (11.9)).
* `MathFin.price_proportionalDivCall_eq_bsDiv`: proportional discrete dividends equal a
  continuous yield for Europeans.
* `MathFin.escrowedCallValue_exDate_eq`: value continuity across an ex-date.
* `MathFin.impliedVol_exDate_gt`: the implied volatility marked on the same value at the
  post-ex-date spot strictly exceeds the pre-ex-date volatility when the value stays in the
  no-arbitrage range at the reduced spot.

## References

* [R. White, *Equity Variance Swaps with Dividends*][White2012EquityVarianceSwaps], eqs. (18),
  (20), (24), (26), (27) (the affine recursion, the ladder, the growth factor, the forward,
  the floor; following Buehler 2010 and Bermúdez 2006).
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 11, eqs. (11.8) to
  (11.10) (the dividend lower bounds and parity); ch. 5, eq. (5.2) (known income); ch. 15,
  "Dividends" (the escrowed substitution).
* [J. C. Hull, *Options, Futures, and Other Derivatives 11th edition, lecture
  slides*][HullOFOD11eSlides], ch. 11 slides 19 and 20 (the equation numbers and (11.10)'s
  printed form; the deck renders (11.8) and (11.9) as equation-editor objects, so their
  formulas are stated here in the equivalent conjunction form and checked against the
  book's chapter).
* [J. Healy, *The Pricing of Vanilla Options with Cash Dividends as a Classic Vanilla Basket
  Option Problem*][Healy2021CashDividends], §2 (no closed form under the piecewise-lognormal
  model).

## Tags

discrete dividends, affine dividends, dividend process, growth factor, stock floor,
put-call parity, ex-dividend, escrowed model, implied volatility, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open MathFin.Contracts
open scoped NNReal

/-! ### The affine dividend recursion -/

/-- The **ex-dividend price after the first `k` ex-dates** of an affine schedule: each
ex-date `i` applies the affine drop `s ↦ (1 − β i) · s − α i` to the running price, so that
`affineDrop β α (k+1) S = (1 − β k) · affineDrop β α k S − α k` (White, eq. (18): the price
just after the ex-date is `S τ = S τ⁻ (1 − β) − α`). The schedule is read in date order; the
statement carries no date hypothesis, and `k` counts the ex-dates between the reference date
and the horizon. The recursion can drive the price below zero when the dividends exceed the
carried value; the stock floor below bounds that from the no-arbitrage side. -/
def affineDrop (β α : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, S => S
  | k + 1, S => (1 - β k) * affineDrop β α k S - α k

@[simp]
theorem affineDrop_zero (β α : ℕ → ℝ) (S : ℝ) : affineDrop β α 0 S = S := rfl

@[simp]
theorem affineDrop_succ (β α : ℕ → ℝ) (k : ℕ) (S : ℝ) :
    affineDrop β α (k + 1) S = (1 - β k) * affineDrop β α k S - α k := rfl

/-- **The carried-value identity.** The initial price grown by the retention product equals
the ex-dividend price plus the dividends carried forward at the retention factors of the
dates still to come:

  `S · ∏_{j < k} (1 − β j) = s_k + ∑_{i < k} α i · ∏_{i < j < k} (1 − β j)`,

where `s_k = affineDrop β α k S`. It is the one-period bookkeeping `(1 − β) s = s⁺ + α` summed
over the ladder, and is the discrete identity behind the replication cost of White's eq. (25):
the factor of `α i` is the retention product of the ex-dates after `i`, the growth a dividend
paid at `τ i` misses by being priced before the later drops. -/
theorem affineDrop_carry_eq (β α : ℕ → ℝ) (S : ℝ) (k : ℕ) :
    S * ∏ j ∈ Finset.range k, (1 - β j)
      = affineDrop β α k S
        + ∑ i ∈ Finset.range k, α i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - β j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ i < k, ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - β j)
          = (∏ j ∈ Finset.Ico (i + 1) k, (1 - β j)) * (1 - β k) := fun i _ ↦
      Finset.prod_Ico_succ_top (by omega) _
    have hsum : ∑ i ∈ Finset.range k, α i * ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - β j)
        = (∑ i ∈ Finset.range k, α i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - β j)) * (1 - β k) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hsplit i (Finset.mem_range.1 hi)]; ring
    rw [affineDrop_succ, Finset.prod_range_succ, ← mul_assoc, Finset.sum_range_succ,
      Finset.Ico_self, Finset.prod_empty, hsum, ih]
    ring

/-! ### The retention ladder and the growth factor -/

/-- **The retention product** of the first `i` ex-dates: `∏_{j < i} (1 − β j)`, the share of
the value that survives the proportional drops. It is the ladder's per-date factor: across
the `i`-th ex-date a position of shares multiplies by `1 / (1 − β i)` (White, eq. (20)), so
the shares held after the first `i` ex-dates are the initial shares over `retentionProd β i`. -/
def retentionProd (β : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ Finset.range i, (1 - β j)

@[simp]
theorem retentionProd_succ (β : ℕ → ℝ) (i : ℕ) :
    retentionProd β (i + 1) = retentionProd β i * (1 - β i) := by
  simp only [retentionProd]
  rw [Finset.prod_range_succ]

theorem retentionProd_pos {β : ℕ → ℝ} {i : ℕ} (hβ : ∀ j ∈ Finset.range i, β j < 1) :
    0 < retentionProd β i :=
  Finset.prod_pos fun j hj ↦ by have := hβ j hj; linarith

/-- **The growth factor** `R = e^{r Δ} · ∏_{i < n} (1 − β i)` of a reinvested position at the
flat rate `r` over a horizon of length `Δ` (White, eq. (24), `R(t, T) = ∏ (1 − β j) / P(t, T)`
with `P(t, T) = e^{−r Δ}`): the retained share of the value times the money-market growth of
the carried cash. Positive whenever every proportional rate is below one, which is the
reading of a dividend share; the affine forward and the stock floor below divide by it and by
its prefixes. -/
noncomputable def dividendGrowthFactor (r Δ : ℝ) (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (r * Δ) * retentionProd β n

theorem dividendGrowthFactor_pos {β : ℕ → ℝ} {n : ℕ} (hβ : ∀ i ∈ Finset.range n, β i < 1)
    (r Δ : ℝ) : 0 < dividendGrowthFactor r Δ β n :=
  mul_pos (Real.exp_pos _) (retentionProd_pos hβ)

/-! ### The affine-dividend forward and the stock floor -/

variable {ι : Type*}

/-- **The affine-dividend forward** (White, eq. (26)). In the state-price setting of
`forward_price_from_no_arbitrage`, a stock whose price follows the affine recursion at the
ex-dates carries the ladder's stock constraint: the state price of its terminal value, over
the retention product, plus the cash dividends carried at the ladder's discount, is the spot,

  `Λ(S) / ∏_{j < n} (1 − β j) + ∑_{i < n} α i · e^{−r τ i} / ∏_{j < i} (1 − β j) = S₀`,

because one share bought today, run through the ladder (shares multiply by `1 / (1 − β i)`,
the cash `α i` is carried as bonds), delivers `1 / ∏_{j < n} (1 − β j)` shares at `T` plus
the carried cash. The fair forward on the terminal value alone is then the grown retention
product times the reduced spot,

  `F = e^{r T} · ∏_{j < n} (1 − β j) · (S₀ − ∑_{i < n} α i · e^{−r τ i} / ∏_{j < i} (1 − β j))`,

which is `forward_price_from_no_arbitrage` applied at the spot `Λ(S)` reduced by the carried
dividends. At `β = 0` the constraint and the forward are `DiscreteDividends.lean`'s
cash-only forms (Hull, eq. (5.2)). The financial reading places the ex-dates in `[0, T]` and
the rates below one; the statement carries neither as a hypothesis, but the divisions need
the retention products to be nonzero. -/
theorem forward_price_affineDividends
    (s : Finset ι) (q : ι → ℝ) (S : ι → ℝ) (S₀ r T : ℝ) (α β : ℕ → ℝ) (τ : ℕ → ℝ) (n : ℕ)
    (hβ : ∀ i ∈ Finset.range n, β i < 1)
    (h_bond : ∑ i ∈ s, q i = Real.exp (-(r * T)))
    (h_stock : statePricePricing s q S / retentionProd β n
        + ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i = S₀)
    (F : ℝ) :
    statePricePricing s q (fun i ↦ S i - F) = 0 ↔
      F = Real.exp (r * T) * retentionProd β n
        * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i) := by
  have hβn : 0 < retentionProd β n := retentionProd_pos hβ
  have h1 : statePricePricing s q S / retentionProd β n
      = S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i := by
    linarith
  have h2 : statePricePricing s q S
      = retentionProd β n * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
          / retentionProd β i) := ((div_eq_iff hβn.ne').mp h1).trans (mul_comm _ _)
  have h := forward_price_from_no_arbitrage s q S (Real.exp (-(r * T)))
    (retentionProd β n * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
      / retentionProd β i)) F (Real.exp_ne_zero _) h_bond h2
  rw [h, eq_div_iff (Real.exp_ne_zero (-(r * T)))]
  have hexp : Real.exp (r * T) * Real.exp (-(r * T)) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero (r * T))]
  constructor
  · intro hc
    calc F = F * (Real.exp (r * T) * Real.exp (-(r * T))) := by rw [hexp, mul_one]
      _ = Real.exp (r * T) * (F * Real.exp (-(r * T))) := by ring
      _ = Real.exp (r * T) * (retentionProd β n
            * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i)) := by
            rw [hc]
      _ = Real.exp (r * T) * retentionProd β n
            * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i) := by
            ring
  · intro hc
    calc F * Real.exp (-(r * T))
          = Real.exp (r * T) * (retentionProd β n
              * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i))
            * Real.exp (-(r * T)) := by rw [hc]; ring
      _ = retentionProd β n
            * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i) := by
            linear_combination hexp * (retentionProd β n
              * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i))

/-- **The stock floor** (White, eq. (27)): the dividend assumption imposes a floor on the
stock price equal to the ladder-discounted value of the remaining cash dividends. With
nonnegative state prices and nonnegative terminal prices — the reading of a traded stock
under a pricing measure, as produced by `exists_statePrices_of_hasEMM` — the ladder's stock
constraint forces

  `S₀ ≥ ∑_{i < n} α i · e^{−r τ i} / ∏_{j < i} (1 − β j)`. -/
theorem stockFloor_affineDividends
    (s : Finset ι) (q : ι → ℝ) (S : ι → ℝ) (S₀ r : ℝ) (α β : ℕ → ℝ) (τ : ℕ → ℝ) (n : ℕ)
    (hβ : ∀ i ∈ Finset.range n, β i < 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hS : ∀ i ∈ s, 0 ≤ S i)
    (h_stock : statePricePricing s q S / retentionProd β n
        + ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i = S₀) :
    ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β i ≤ S₀ := by
  have hβn : 0 < retentionProd β n := retentionProd_pos hβ
  have hΛ : 0 ≤ statePricePricing s q S := by
    simp only [statePricePricing]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hq i hi) (hS i hi)
  have h1 : 0 ≤ statePricePricing s q S / retentionProd β n := div_nonneg hΛ hβn.le
  linarith

/-- **The stock floor for cash dividends**: at `β = 0` the ladder is the plain present value,
and the floor is `S₀ ≥ ∑ α i · e^{−r τ i}`, the reading of Hull's `S₀ ≥ D` for a stock paying
known dividends. -/
theorem stockFloor_cashDividends
    (s : Finset ι) (q : ι → ℝ) (S : ι → ℝ) (S₀ r : ℝ) (α : ℕ → ℝ) (τ : ℕ → ℝ) (n : ℕ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hS : ∀ i ∈ s, 0 ≤ S i)
    (h_stock : statePricePricing s q S
        + ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) = S₀) :
    ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) ≤ S₀ := by
  have h := stockFloor_affineDividends s q S S₀ r α (fun _ ↦ 0) τ n (fun i _ ↦ by norm_num)
    hq hS (by simpa [retentionProd] using h_stock)
  simpa [retentionProd] using h

end MathFin
