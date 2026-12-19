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
public import MathFin.Models.BlackScholes.ScalingInvariance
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
  the terminal value alone is `F = R · (S₀ − ∑ α i · e^{−r τ i} / ∏_{j ≤ i} (1 − β j))`; at
  `β = 0` this is `DiscreteDividends.lean`'s cash-only forward (Hull, eq. (5.2)).
* **The stock floor** (eq. (27)): nonnegative state prices and nonnegative terminal prices
  make the spot dominate the ladder-discounted value of the remaining cash dividends,
  `S₀ ≥ ∑ α i · e^{−r τ i} / ∏_{j ≤ i} (1 − β j)`.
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

  `Λ(S) / ∏_{j < n} (1 − β j) + ∑_{i < n} α i · e^{−r τ i} / ∏_{j ≤ i} (1 − β j) = S₀`,

because one share bought today, run through the ladder (shares multiply by `1 / (1 − β i)`,
the cash `α i` is carried as bonds on the post-drop share count, White, eq. (23)), delivers
`1 / ∏_{j < n} (1 − β j)` shares at `T` plus the carried cash. The fair forward on the
terminal value alone is then the grown retention product times the reduced spot,

  `F = e^{r T} · ∏_{j < n} (1 − β j) · (S₀ − ∑_{i < n} α i · e^{−r τ i} / ∏_{j ≤ i} (1 − β j))`,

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
        + ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β (i + 1) = S₀)
    (F : ℝ) :
    statePricePricing s q (fun i ↦ S i - F) = 0 ↔
      F = Real.exp (r * T) * retentionProd β n
        * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
            / retentionProd β (i + 1)) := by
  have hβn : 0 < retentionProd β n := retentionProd_pos hβ
  have h1 : statePricePricing s q S / retentionProd β n
      = S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β (i + 1) := by
    linarith
  have h2 : statePricePricing s q S
      = retentionProd β n * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
          / retentionProd β (i + 1)) := ((div_eq_iff hβn.ne').mp h1).trans (mul_comm _ _)
  have h := forward_price_from_no_arbitrage s q S (Real.exp (-(r * T)))
    (retentionProd β n * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
      / retentionProd β (i + 1))) F (Real.exp_ne_zero _) h_bond h2
  rw [h, eq_div_iff (Real.exp_ne_zero (-(r * T)))]
  have hexp : Real.exp (r * T) * Real.exp (-(r * T)) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero (r * T))]
  constructor
  · intro hc
    calc F = F * (Real.exp (r * T) * Real.exp (-(r * T))) := by rw [hexp, mul_one]
      _ = Real.exp (r * T) * (F * Real.exp (-(r * T))) := by ring
      _ = Real.exp (r * T) * (retentionProd β n
            * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
              / retentionProd β (i + 1))) := by
            rw [hc]
      _ = Real.exp (r * T) * retentionProd β n
            * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
              / retentionProd β (i + 1)) := by
            ring
  · intro hc
    calc F * Real.exp (-(r * T))
          = Real.exp (r * T) * (retentionProd β n
              * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
                / retentionProd β (i + 1)))
            * Real.exp (-(r * T)) := by rw [hc]; ring
      _ = retentionProd β n
            * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
              / retentionProd β (i + 1)) := by
          rw [mul_assoc, mul_comm (retentionProd β n
              * (S₀ - ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i)))
                / retentionProd β (i + 1))) (Real.exp (-(r * T))), ← mul_assoc, hexp, one_mul]

/-- **The stock floor** (White, eq. (27)): the dividend assumption imposes a floor on the
stock price equal to the ladder-discounted value of the remaining cash dividends. With
nonnegative state prices and nonnegative terminal prices — the reading of a traded stock
under a pricing measure, as produced by `exists_statePrices_of_hasEMM` — the ladder's stock
constraint forces

  `S₀ ≥ ∑_{i < n} α i · e^{−r τ i} / ∏_{j ≤ i} (1 − β j)`. -/
theorem stockFloor_affineDividends
    (s : Finset ι) (q : ι → ℝ) (S : ι → ℝ) (S₀ r : ℝ) (α β : ℕ → ℝ) (τ : ℕ → ℝ) (n : ℕ)
    (hβ : ∀ i ∈ Finset.range n, β i < 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hS : ∀ i ∈ s, 0 ≤ S i)
    (h_stock : statePricePricing s q S / retentionProd β n
        + ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β (i + 1) = S₀) :
    ∑ i ∈ Finset.range n, α i * Real.exp (-(r * (τ i))) / retentionProd β (i + 1) ≤ S₀ := by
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

/-! ### The put-side ex-date strike map -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The European put with strike `K` on the **stock**, written on the market's asset: the
stock's dividend-free twin at the same spot (the stock position with each dividend `D i` paid
at times `0 ≤ t i ≤ T` retained and reinvested at the rate `r`), with the same terminal
deduction `C` as `cumDividendCall`. The payoff is `max (K − (S̃_T − C)) 0`, so it is the
twin's put at the shifted strike `K + C` — the put side of `DiscreteDividends.lean`'s strike
map. -/
noncomputable def cumDividendPut (C K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (((Payoff.obs () T).sub (.const C)).put K)

/-- **The ex-date strike map, put side**: a terminal deduction `C` is equivalent to a strike
increase of `C`. The put on the stock is statically equivalent to the put on the twin at the
shifted strike `K + C`: along every scenario the two payoffs are `max (K − (S̃_T − C)) 0` and
`max (K + C − S̃_T) 0`, and the two strike expressions agree. -/
theorem cumDividendPut_equiv (C K : ℝ) (T : ℝ≥0) :
    cumDividendPut C K T ≈ europeanPut (K + C) T := fun D s ↦ by
  unfold cumDividendPut europeanPut europeanPutPayoff
  rw [Contract.pathPV_pay, Contract.pathPV_pay]
  change D T * Max.max (K - (s () T - C)) 0 = D T * Max.max (K + C - s () T) 0
  rw [show K - (s () T - C) = K + C - s () T from by ring]

/-- **One price for the mapped pair, put side**: statically equivalent contracts have one
price (`Market.price_eq_of_equiv`). -/
theorem price_cumDividendPut (M : Market Unit Ω) (Q : Measure Ω) (C K : ℝ) (T : ℝ≥0) :
    M.price Q (cumDividendPut C K T) = M.price Q (europeanPut (K + C) T) :=
  Market.price_eq_of_equiv M Q (cumDividendPut_equiv C K T)

variable (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) {S₀ m r σ : ℝ}

/-- **The strike map, evaluated, put side**: in the Black–Scholes market with the cum-dividend
wealth as its asset, under the Girsanov pricing measure of `θ = (m − r)/σ`, the put on the
stock is worth the Black–Scholes put formula at the shifted strike `K + C`, by
`price_europeanPut_constGirsanovMeasure`. -/
theorem price_cumDividendPut_eq_bsShiftedStrike
    {K C : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K + C) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) :
    (BlackScholes.market μ hWmeas S₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (cumDividendPut C K T)
      = (K + C) * Real.exp (-(r * T)) * Phi (-(bsd2 S₀ (K + C) r σ T))
        - S₀ * Phi (-(bsd1 S₀ (K + C) r σ T)) := by
  rw [price_cumDividendPut,
    BlackScholes.price_europeanPut_constGirsanovMeasure hW hWmeas hTH hS₀ hK hσ hT, neg_mul]

/-! ### Parity and bounds with discrete dividends -/

omit [IsProbabilityMeasure μ] in
/-- **The dividend schedule's price in the Black–Scholes market**: the `fixedFlows` of the
constant payoffs `D i` at the deterministic dates `t i` is worth
`∑ i D i · e^{−r · t i}` under every probability measure, by `pathPV_fixedFlows` — the
Black–Scholes market's deflator is the discount `e^{−rt}` (`price_market`). -/
theorem price_fixedFlows_blackScholes {Q : Measure Ω} [IsProbabilityMeasure Q]
    (r : ℝ) (t : ℕ → ℝ≥0) (D : ℕ → ℝ) (n : ℕ) :
    (BlackScholes.market μ hWmeas S₀ m r σ).price Q (fixedFlows t D n)
      = ∑ i ∈ Finset.range n, D i * Real.exp (-(r * (t i : ℝ))) := by
  rw [BlackScholes.price_market, value_fixedFlows_deterministic]
  exact Finset.sum_congr rfl fun i _ ↦
    (congrArg (fun e : ℝ ↦ Real.exp e * D i) (neg_mul r ↑(t i))).trans
      (mul_comm (Real.exp (-(r * (t i : ℝ)))) (D i))

omit [IsProbabilityMeasure μ] in
/-- A contract paying a nonnegative payoff at one date has a nonnegative price: the price is
the integral of the deflated payoff, and the Black–Scholes market's deflator is positive. -/
private theorem price_pay_nonneg {Q : Measure Ω}
    (t : ℝ≥0) (f : Payoff Unit) (hf : ∀ s : Scenario Unit, 0 ≤ f.eval s) :
    0 ≤ (BlackScholes.market μ hWmeas S₀ m r σ).price Q (.pay t f) := by
  rw [BlackScholes.price_market, Contract.value_pay]
  exact integral_nonneg fun ω ↦ mul_nonneg (Real.exp_nonneg _) (hf _)

omit [IsProbabilityMeasure μ] in
/-- **The terminal deduction's discount is the schedule's price**: `C · e^{−rT}` equals the
Black–Scholes market's price of the dividend schedule `fixedFlows t D n` — the compounding
of the deduction at `r` undoes the discount exactly (`price_fixedFlows_blackScholes` and
`Real.exp_add`). -/
private theorem cumDeduction_eq_pv {Q : Measure Ω} [IsProbabilityMeasure Q] {C : ℝ}
    {T : ℝ≥0} (t : ℕ → ℝ≥0) (D : ℕ → ℝ) (n : ℕ)
    (hC : C = ∑ i ∈ Finset.range n, D i * Real.exp (r * (T - (t i : ℝ)))) :
    C * Real.exp (-(r * T))
      = (BlackScholes.market μ hWmeas S₀ m r σ).price Q (fixedFlows t D n) := by
  rw [price_fixedFlows_blackScholes hWmeas r t D n]
  have hexp2 : ∀ i : ℕ, Real.exp (r * ((T : ℝ) - (t i : ℝ))) * Real.exp (-(r * T))
      = Real.exp (-(r * (t i : ℝ))) := by
    intro i
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hC, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, hexp2 i]

/-- **Put–call parity with discrete dividends** (Hull, eq. (11.10)): with `D` the price of
the dividend schedule `fixedFlows t D n` — the dividends' present value at the flat rate
`r` — the call and the put on the stock satisfy

  `c + D + K e^{−rT} = p + S₀`.

The proof is `value_europeanCall_sub_put_of_integral` at the shifted strike `K + C` on the
market's asset: `DiscreteDividends.lean`'s strike map prices the call side, this module's
`price_cumDividendPut` the put side, and the deduction's discount `C · e^{−rT}` is exactly
the schedule's price (`hC`). The reading places the ex-dates in `[0, T]`; the statement
carries no date hypothesis. -/
theorem price_cumDividendParity
    {K C : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hσ : σ ≠ 0)
    (t : ℕ → ℝ≥0) (D : ℕ → ℝ) (n : ℕ)
    (hC : C = ∑ i ∈ Finset.range n, D i * Real.exp (r * (T - (t i : ℝ)))) :
    (BlackScholes.market μ hWmeas S₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendCall C K T)
      + (BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (fixedFlows t D n)
      + K * Real.exp (-(r * T))
      = (BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendPut C K T)
        + S₀ := by
  have hQ := BlackScholes.constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  obtain ⟨hint, hmean⟩ := BlackScholes.integrable_integral_discounted_pathAssets hW hWmeas
    (BlackScholes.isPricingMeasure_constGirsanovMeasure hW hWmeas (S_0 := S₀) (m := m)
      (r := r) hσ hTH)
    (BlackScholes.isEquivProbMeasure_constGirsanovMeasure hW hWmeas ((m - r) / σ) H).ac
  have hpar := Contracts.value_europeanCall_sub_put_of_integral
    (K := K + C) (T := T) (S₀ := S₀)
    (D := fun t ↦ Real.exp (-r * t)) (X := BlackScholes.pathAssets S₀ m σ W) hint hmean
  rw [← BlackScholes.price_market μ hWmeas S₀ m r σ
      (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall (K + C) T),
    ← BlackScholes.price_market μ hWmeas S₀ m r σ
      (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanPut (K + C) T)] at hpar
  rw [price_cumDividendCall, price_cumDividendPut]
  rw [neg_mul] at hpar
  have hCI : C * Real.exp (-(r * T))
      = (BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (fixedFlows t D n) :=
    cumDeduction_eq_pv hWmeas t D n hC
  have hKC : (K + C) * Real.exp (-(r * T))
      = K * Real.exp (-(r * T)) + C * Real.exp (-(r * T)) := by ring
  linarith

/-- **The call's lower bound with discrete dividends** (Hull, eq. (11.8)): the call is at
least the parity value with the dividend schedule's price, `c ≥ S₀ − D − K e^{−rT}`, and at
least zero — together `c ≥ max (S₀ − D − K e^{−rT}, 0)`. -/
theorem price_cumDividendCall_ge
    {K C : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hσ : σ ≠ 0)
    (t : ℕ → ℝ≥0) (D : ℕ → ℝ) (n : ℕ)
    (hC : C = ∑ i ∈ Finset.range n, D i * Real.exp (r * (T - (t i : ℝ)))) :
    (BlackScholes.market μ hWmeas S₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendCall C K T)
      ≥ max (S₀ - (BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (fixedFlows t D n)
        - K * Real.exp (-(r * T))) 0 := by
  have hpar := price_cumDividendParity hW hWmeas (K := K) (m := m) (S₀ := S₀) hTH hσ t D n hC
  have : IsProbabilityMeasure (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) :=
    BlackScholes.constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hp : 0 ≤ (BlackScholes.market μ hWmeas S₀ m r σ).price
      (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendPut C K T) :=
    price_pay_nonneg hWmeas T (((Payoff.obs () T).sub (.const C)).put K)
      (fun s ↦ by simp only [Payoff.eval]; exact le_max_right _ _)
  have hc : 0 ≤ (BlackScholes.market μ hWmeas S₀ m r σ).price
      (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendCall C K T) :=
    price_pay_nonneg hWmeas T (((Payoff.obs () T).sub (.const C)).call K)
      (fun s ↦ by simp only [Payoff.eval]; exact le_max_right _ _)
  have hCI : C * Real.exp (-(r * T))
      = (BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (fixedFlows t D n) :=
    cumDeduction_eq_pv hWmeas t D n hC
  have hKC : (K + C) * Real.exp (-(r * T))
      = K * Real.exp (-(r * T)) + C * Real.exp (-(r * T)) := by ring
  exact max_le_iff.2 ⟨by linarith, by linarith⟩

/-- **The put's lower bound with discrete dividends** (Hull, eq. (11.9)): symmetrically,
`p ≥ D + K e^{−rT} − S₀` and `p ≥ 0`. -/
theorem price_cumDividendPut_ge
    {K C : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hσ : σ ≠ 0)
    (t : ℕ → ℝ≥0) (D : ℕ → ℝ) (n : ℕ)
    (hC : C = ∑ i ∈ Finset.range n, D i * Real.exp (r * (T - (t i : ℝ)))) :
    (BlackScholes.market μ hWmeas S₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendPut C K T)
      ≥ max ((BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (fixedFlows t D n)
        + K * Real.exp (-(r * T)) - S₀) 0 := by
  have hpar := price_cumDividendParity hW hWmeas (K := K) (m := m) (S₀ := S₀) hTH hσ t D n hC
  have : IsProbabilityMeasure (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) :=
    BlackScholes.constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hc : 0 ≤ (BlackScholes.market μ hWmeas S₀ m r σ).price
      (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendCall C K T) :=
    price_pay_nonneg hWmeas T (((Payoff.obs () T).sub (.const C)).call K)
      (fun s ↦ by simp only [Payoff.eval]; exact le_max_right _ _)
  have hp : 0 ≤ (BlackScholes.market μ hWmeas S₀ m r σ).price
      (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (cumDividendPut C K T) :=
    price_pay_nonneg hWmeas T (((Payoff.obs () T).sub (.const C)).put K)
      (fun s ↦ by simp only [Payoff.eval]; exact le_max_right _ _)
  have hCI : C * Real.exp (-(r * T))
      = (BlackScholes.market μ hWmeas S₀ m r σ).price
          (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (fixedFlows t D n) :=
    cumDeduction_eq_pv hWmeas t D n hC
  have hKC : (K + C) * Real.exp (-(r * T))
      = K * Real.exp (-(r * T)) + C * Real.exp (-(r * T)) := by ring
  exact max_le_iff.2 ⟨by linarith, by linarith⟩

/-! ### Proportional dividends are a continuous yield for Europeans -/

/-- **Proportional discrete dividends equal a continuous yield for Europeans.** In the
proportional model the price drops by the factor `1 − β i` at each ex-date `i` (the affine
model at `α = 0`), so the terminal price is the no-dividend terminal scaled by the retention
product `a = ∏_{i < n} (1 − β i)`. The European call's expected discounted payoff is then the
continuous-yield formula exactly: with `e^{−qT} = a`,

  `∫ e^{−rT} · (a · S̃_T − K)⁺ = e^{−qT} · V(K, r − q, σ, S₀, T) = bsDivCallFormula K r q σ S₀ T`,

by the payoff identity `(a x − K)⁺ = a · (x − K / a)⁺` at `a > 0` and `bs_call_formula` at
the strike `K / a`; the `d`-terms agree because `log a = −qT`
(`bsCallFormula_scale`, `bsd1`, `bsd2`). The rates read `β i < 1`, which makes `a > 0` —
that is what the divisions need. -/
theorem price_proportionalDivCall_eq_bsDiv
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S₀ K r q σ T : ℝ} {Z : Ω → ℝ} {n : ℕ} (β : ℕ → ℝ)
    (hL : LognormalHyp Q S₀ r σ T Z) (hK : 0 < K) (hβ : ∀ i ∈ Finset.range n, β i < 1)
    (hq : Real.exp (-(q * T)) = ∏ i ∈ Finset.range n, (1 - β i)) :
    ∫ ω, Real.exp (-(r * T))
        * max ((∏ i ∈ Finset.range n, (1 - β i)) * bsTerminal S₀ r σ T (Z ω) - K) 0 ∂Q
      = bsDivCallFormula K r q σ S₀ T := by
  set a := ∏ i ∈ Finset.range n, (1 - β i) with ha_def
  have ha : 0 < a := by
    rw [ha_def]
    exact Finset.prod_pos fun i hi ↦ by have := hβ i hi; linarith
  have hpay : ∀ ω : Ω, max (a * bsTerminal S₀ r σ T (Z ω) - K) 0
      = a * max (bsTerminal S₀ r σ T (Z ω) - K / a) 0 := by
    intro ω
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero,
      show a * (bsTerminal S₀ r σ T (Z ω) - K / a) = a * bsTerminal S₀ r σ T (Z ω) - K from by
        rw [mul_sub, mul_comm a (K / a), div_mul_cancel₀ _ ha.ne']]
  have hpay2 : ∀ ω : Ω, Real.exp (-(r * T))
        * max (a * bsTerminal S₀ r σ T (Z ω) - K) 0
      = a * (Real.exp (-(r * T)) * max (bsTerminal S₀ r σ T (Z ω) - K / a) 0) := by
    intro ω
    rw [hpay ω]
    ring
  rw [integral_congr_ae (ae_of_all _ hpay2), integral_const_mul, ← neg_mul,
    integral_bsCall_payoff_eq_bsCallFormula ⟨hL, div_pos hK ha⟩]
  have hd1 : bsd1 (a * S₀) K r σ T = bsd1 S₀ K (r - q) σ T := by
    rw [bsd1, bsd1, ← hq, Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hL.S_0_pos.ne')
      hK.ne', Real.log_mul (Real.exp_ne_zero _) hL.S_0_pos.ne', Real.log_exp,
      Real.log_div hL.S_0_pos.ne' hK.ne']
    congr 1
    ring
  have hd2 : bsd2 (a * S₀) K r σ T = bsd2 S₀ K (r - q) σ T := by
    rw [bsd2, bsd2, hd1]
  have hexp2 : K * Real.exp (-(r * T))
      = Real.exp (-(q * T)) * (K * Real.exp (-((r - q) * T))) := by
    have h3 : a * Real.exp (-((r - q) * T)) = Real.exp (-(r * T)) := by
      rw [← hq, ← Real.exp_add]
      congr 1
      ring
    rw [hq, mul_comm K (Real.exp (-((r - q) * T))), ← mul_assoc, h3, mul_comm]
  rw [← bsCallFormula_scale (c := a),
    show a * (K / a) = K from by rw [mul_comm, div_mul_cancel₀ _ ha.ne'],
    bsCallFormula, hd1, hd2, ← hq, hexp2, bsDivCallFormula, bsCallFormula]
  ring

/-! ### The escrowed value and the ex-date implied-volatility jump -/

/-- **The escrowed substitution** (Hull, ch. 15, "Dividends"): price the European call as if
the spot were reduced by the dividends' present value `I`, at the same volatility and rate.
Exact for the forward (`escrowedTerminal_forward_eq_dividendAdjusted`); it is a substitution
model for the price, not the discrete-dividend model's value — the piecewise-lognormal model
has no closed form (Healy 2021). The value is meaningful as a price when `S > I`; at `S ≤ I`
the reduced spot leaves the Black–Scholes formula's domain of interpretation. -/
noncomputable def escrowedCallValue (I K r σ : ℝ) (S T : ℝ) : ℝ :=
  bsCallFormula K r σ (S - I) T

/-- **Value continuity across an ex-date.** The escrowed value does not see which side of an
ex-date the dividend `d` stands on: with `d` still to come its present value joins the
deduction `I`; once paid, the spot `S` drops by `d` instead — and the value is the same.
This is the static form of the statement that option values are continuous across the
ex-date while the spot jumps. -/
theorem escrowedCallValue_exDate_eq (d I K r σ T S : ℝ) :
    escrowedCallValue (d + I) K r σ S T = escrowedCallValue I K r σ (S - d) T := by
  rw [escrowedCallValue, escrowedCallValue, show S - (d + I) = (S - d) - I from by ring]

/-- **The call price is strictly monotone in the spot** on `(0, ∞)` for `K, σ, T > 0`: the
delta `∂_S V = Φ(d₁)` is strictly positive (`hasDerivAt_bsCallFormula_S`, `Phi_pos`). -/
private lemma strictMonoOn_bsCallFormula_S {K r σ T : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    StrictMonoOn (fun S ↦ bsCallFormula K r σ S T) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun S hS ↦ (hasDerivAt_bsCallFormula_S hK hσ hS hT).continuousAt.continuousWithinAt)
  intro S hS
  rw [interior_Ioi] at hS
  have h_deriv := hasDerivAt_bsCallFormula_S (r := r) hK hσ hS hT
  rw [h_deriv.deriv]
  exact Phi_pos _

/-- **The implied-volatility jump at an ex-date.** Marking one option value
`V = bsCallFormula K r σ S T` — the value the model gives at the cum-dividend spot `S`, so
`σ` is the implied volatility there — at the post-ex-date spot `S − d`: the value is one
number, but the spot has dropped by the dividend `d`, and the volatility that reproduces the
same value at the reduced spot strictly exceeds `σ`, whenever that value stays below the
reduced spot. That bound is the no-arbitrage range at the reduced spot: above it,
`bsCallFormula` at the reduced spot never reaches the value for any positive volatility, and
no implied volatility exists. The strict inequality is
`strictMonoOn_bsCallFormula_S` plus `exists_impliedVol_gt_of_bsCallFormula_lt`. -/
theorem impliedVol_exDate_gt {K r σ d T S : ℝ} (hK : 0 < K) (hT : 0 < T) (hS : 0 < S)
    (hσ : 0 < σ) (hd : 0 < d) (hSd : 0 < S - d)
    (hV : bsCallFormula K r σ S T < S - d) :
    bsCallFormula K r σ (S - d) T < bsCallFormula K r σ S T ∧
      ∃ σ', σ < σ' ∧ bsCallFormula K r σ' (S - d) T = bsCallFormula K r σ S T ∧
        ∀ σ'' > 0, bsCallFormula K r σ'' (S - d) T = bsCallFormula K r σ S T → σ'' = σ' := by
  refine ⟨strictMonoOn_bsCallFormula_S hK hσ hT (Set.mem_Ioi.2 hSd)
    (Set.mem_Ioi.2 hS) (by linarith), ?_⟩
  obtain ⟨σ', h1, h2, h3⟩ := exists_impliedVol_gt_of_bsCallFormula_lt hK hT hSd hσ
    (strictMonoOn_bsCallFormula_S hK hσ hT (Set.mem_Ioi.2 hSd) (Set.mem_Ioi.2 hS)
      (by linarith)) hV
  exact ⟨σ', h1, h2, h3⟩

end MathFin
