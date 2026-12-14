/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.Forward
public import MathFin.Models.BlackScholes.Market
public import MathFin.Models.Rates.DeterministicMarket
public import MathFin.Pricing.NoArbitrageDerivations

/-!
# Discrete dividends: the adjusted forward, the ex-date strike map, the escrowed model

An asset paying deterministic dividends `D i` at times `t i ≤ T` (a reading condition of the
financial interpretation; no statement carries it as a hypothesis) differs from its
dividend-free twin in three ways the library states exactly.

The **dividend-adjusted forward**: at the state prices of `forward_price_from_no_arbitrage` —
a finite state space `s`, state prices `q`, the bond constraint `∑ q i = DF` — an
asset whose interim dividends have present value `I` carries the stock constraint
`statePricePricing s q S + I = S₀` (the spot pays the terminal value **and** the dividends), and
the fair forward on the terminal value alone is `F = (S₀ − I)/DF`
(`forward_price_dividends_from_no_arbitrage`); at the flat rate `r` this is the closed form
`F = (S₀ − ∑ i D i · e^{−r·t i}) · e^{rT}` (`forward_price_discreteDividends`; Hull, eq. (5.2)).

The **ex-date strike map**: with each dividend reinvested at the rate `r`, the market asset is
the stock's dividend-free twin at the same spot, the stock position with each dividend retained
and reinvested; the stock's terminal price, after the ex-dates of the dividends paid up to `T`
have passed, is the ex-dividend price, the twin's terminal less the dividends' value at `T`,
`C = ∑ i D i · e^{r(T − t i)}`. The call with strike `K` on the stock is therefore the call
with strike `K + C` on the twin (`cumDividendCall`, `cumDividendCall_equiv`): a static
equivalence, hence one price in every market under every measure (`price_cumDividendCall`). In
the Black–Scholes market whose asset is the twin, that price is the Black–Scholes formula at
the shifted strike (`price_cumDividendCall_eq_bsShiftedStrike`).

The **escrowed model** prices the forward exactly: the Black–Scholes lognormal model at the
spot reduced by the dividends' present value — that present value being the deterministic-market
price of the dividend schedule (`price_fixedFlows_expNumeraire`) — has expected terminal price
`(S₀ − PV) · e^{rT}`, the dividend-adjusted forward
(`escrowedTerminal_forward_eq_dividendAdjusted`; Hull, ch. 15, "Dividends"). No closed-form
vanilla price under the discrete-dividend model is claimed: the piecewise-lognormal model, in
which the stock jumps down by the dividend at each ex-date, has none (Healy 2021). That is
future work.

## Main definitions

* `MathFin.cumDividendCall C K T`: the European call with strike `K` on the stock — whose
  terminal price at `T` is the ex-dividend price, the twin's terminal less `C` — as a contract
  on the market's asset (the stock's dividend-free twin): at maturity it pays
  `max (S̃_T − C − K) 0`.

## Main results

* `MathFin.forward_price_dividends_from_no_arbitrage`,
  `MathFin.forward_price_discreteDividends`: the dividend-adjusted forward, abstract and
  closed-form.
* `MathFin.cumDividendCall_equiv`, `MathFin.price_cumDividendCall`,
  `MathFin.price_cumDividendCall_eq_bsShiftedStrike`: the strike map, static and priced.
* `MathFin.price_fixedFlows_expNumeraire`: the dividend schedule's present value as a market
  price.
* `MathFin.escrowedTerminal_forward_eq_dividendAdjusted`: the escrowed model's forward.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 5, eq. (5.2) (known
  income); ch. 15, "Dividends" (slide 31; the escrowed substitution); ch. 21, "Binomial Tree
  for Stock Paying Known Dividends" (slide 16).
* [J. Healy, *The Pricing of Vanilla Options with Cash Dividends as a Classic Vanilla Basket
  Option Problem*][Healy2021CashDividends], abstract (no exact closed-form formula), §2 (the
  piecewise-lognormal model), eq. (3) (the terminal value with the dividends compounded at the
  growth of the asset).

## Tags

discrete dividends, dividend-adjusted forward, escrowed model, ex-dividend, strike map,
cost of carry, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open MathFin.Contracts
open scoped NNReal

variable {ι : Type*} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### The dividend-adjusted forward from no arbitrage -/

/-- **The dividend-adjusted forward** (first-principles derivation). In the state-price setting
of `forward_price_from_no_arbitrage` — a finite state space `s` with state prices
`q`, the bond constraint `∑ q i = DF` — an asset whose interim dividends have present value `I`
carries the stock constraint `statePricePricing s q S + I = S₀`: the spot pays the terminal
value **and** the dividends. The forward on the terminal value alone (the buyer receives `S_T`,
not the dividends) is then `F = (S₀ − I)/DF`.

The proof is `forward_price_from_no_arbitrage` at the spot `S₀ − I`. At `I = 0` it is the
no-dividend forward. The coupon-income instantiation of the same reduction is
`bondForwardPrice_from_no_arbitrage` (the coupon-stripped bond as the spot); this is the
equity-dividend one. -/
theorem forward_price_dividends_from_no_arbitrage
    (s : Finset ι) (q : ι → ℝ) (S : ι → ℝ)
    (DF S₀ I F : ℝ) (hDF : DF ≠ 0)
    (h_bond : ∑ i ∈ s, q i = DF)
    (h_stock : statePricePricing s q S + I = S₀) :
    statePricePricing s q (fun i ↦ S i - F) = 0 ↔ F = (S₀ - I) / DF := by
  have h : statePricePricing s q S = S₀ - I := by linarith
  exact forward_price_from_no_arbitrage s q S DF (S₀ - I) F hDF h_bond h

/-- **The dividend-adjusted forward, closed form** (Hull, eq. (5.2)). For a spot `S₀`,
deterministic dividends `D i` at times `t i ≤ T`, and the flat rate `r`, the present value of
the dividends is `∑ i D i · e^{−r·t i}` and the no-arbitrage forward on the terminal value is
`F = (S₀ − ∑ i D i · e^{−r·t i}) · e^{rT}`. The financial reading places the dividend times at
or before `T`; the statement does not need it as a hypothesis. -/
theorem forward_price_discreteDividends
    (s : Finset ι) (q : ι → ℝ) (S : ι → ℝ) (S₀ r T : ℝ) (D : ℕ → ℝ) (t : ℕ → ℝ) (n : ℕ)
    (h_bond : ∑ i ∈ s, q i = Real.exp (-r * T))
    (h_stock : statePricePricing s q S
        + ∑ i ∈ Finset.range n, D i * Real.exp (-r * (t i : ℝ)) = S₀)
    (F : ℝ) :
    statePricePricing s q (fun i ↦ S i - F) = 0 ↔
      F = (S₀ - ∑ i ∈ Finset.range n, D i * Real.exp (-r * (t i : ℝ))) * Real.exp (r * T) := by
  have hDF : Real.exp (-r * T) ≠ 0 := Real.exp_ne_zero _
  have hE1 : Real.exp (-r * T) * Real.exp (r * T) = 1 := by
    rw [← Real.exp_add, show -r * T + r * T = 0 from by ring, Real.exp_zero]
  have hE2 : Real.exp (r * T) * Real.exp (-r * T) = 1 := by
    rw [mul_comm, hE1]
  rw [forward_price_dividends_from_no_arbitrage s q S _ S₀ _ F hDF h_bond h_stock,
    eq_div_iff hDF]
  constructor
  · intro h
    rw [← h, mul_assoc, hE1, mul_one]
  · intro h
    rw [h, mul_assoc, hE2, mul_one]

/-! ### The ex-date strike map -/

/-- The European call with strike `K` on the **stock**, written on the market's asset: the
stock's dividend-free twin at the same spot, the stock position with each dividend `D i` paid
at `t i ≤ T` retained and reinvested at the rate `r`. The stock's terminal price, after the
ex-dates of the dividends paid up to `T` have passed, is the ex-dividend price: the twin's
observation less `C`, the dividends' value at `T` (`D i` grows at `r` to `D i · e^{r·(T − t i)}`),
so the payoff is `max (S̃_T − C − K) 0`. -/
noncomputable def cumDividendCall (C K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (((Payoff.obs () T).sub (.const C)).call K)

/-- **The ex-date strike map**: the deterministic dividends shift the strike, not the price.
The call on the stock is statically equivalent to the call on the market's asset (the stock's
dividend-free twin) at the shifted strike `K + C`: along every scenario the two payoffs are
`max (S̃_T − C − K) 0` and `max (S̃_T − (K + C)) 0`, and `C` cancels. -/
theorem cumDividendCall_equiv (C K : ℝ) (T : ℝ≥0) :
    cumDividendCall C K T ≈ europeanCall (K + C) T := fun D s ↦ by
  unfold cumDividendCall europeanCall europeanCallPayoff
  rw [Contract.pathPV_pay, Contract.pathPV_pay]
  change D T * Max.max (s () T - C - K) 0 = D T * Max.max (s () T - (K + C)) 0
  rw [show (s () T - C) - K = s () T - (K + C) from by ring]

/-- **One price for the mapped pair**: statically equivalent contracts have one price
(`Market.price_eq_of_equiv`), so in every market, under every measure, the call on the stock is
worth the call with strike `K + C` on the market's asset. -/
theorem price_cumDividendCall (M : Market Unit Ω) (Q : Measure Ω) (C K : ℝ) (T : ℝ≥0) :
    M.price Q (cumDividendCall C K T) = M.price Q (europeanCall (K + C) T) :=
  Market.price_eq_of_equiv M Q (cumDividendCall_equiv C K T)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}
  (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) {S₀ m r σ : ℝ}

/-- **The strike map, evaluated**: in the Black–Scholes market whose asset is the stock's
dividend-free twin (each dividend retained and reinvested at `r`), under the Girsanov pricing
measure of `θ = (m − r)/σ`, the call on the stock — its terminal price at `T` is the ex-dividend
price, the twin's terminal less `C` — is worth the Black–Scholes formula at the shifted strike
`K + C`:

  `S₀ Φ(d₁(S₀, K + C, r, σ, T)) − (K + C) e^{−rT} Φ(d₂(S₀, K + C, r, σ, T))`,

by `price_europeanCall_constGirsanovMeasure`. The shifted strike must be positive for the
formula's hypotheses. -/
theorem price_cumDividendCall_eq_bsShiftedStrike
    {K C : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K + C) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) :
    (BlackScholes.market μ hWmeas S₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (cumDividendCall C K T)
      = S₀ * Phi (bsd1 S₀ (K + C) r σ T)
        - (K + C) * Real.exp (-r * T) * Phi (bsd2 S₀ (K + C) r σ T) := by
  rw [price_cumDividendCall,
    BlackScholes.price_europeanCall_constGirsanovMeasure hW hWmeas hTH hS₀ hK hσ hT]

/-! ### The dividend schedule's present value as a market price -/

/-- **The dividend schedule's present value is its price in the deterministic bond market**:
with the money-market numéraire `N t = e^{r·t}`, the schedule `fixedFlows t D n` — the
`payFlows` of the constant payoffs `D i` — is worth `∑ i D i · e^{−r·t i}` under every
probability measure, by `price_fixedFlows_deterministicMarket`. -/
theorem price_fixedFlows_expNumeraire {P : Measure Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (r : ℝ) (τ : ι → ℝ≥0) (t : ℕ → ℝ≥0) (D : ℕ → ℝ) (n : ℕ) :
    (Rates.deterministicMarket P (fun s ↦ Real.exp (r * s)) (fun _s ↦ Real.exp_pos _) τ).price Q
        (fixedFlows t D n)
      = ∑ i ∈ Finset.range n, D i * Real.exp (-r * (t i : ℝ)) := by
  rw [Rates.price_fixedFlows_deterministicMarket]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hNeg : ∀ x : ℝ, Real.exp (-r * x) = (Real.exp (r * x))⁻¹ := fun x ↦ by
    rw [neg_mul, Real.exp_neg]
  rw [show Real.exp (r * ((0 : ℝ≥0) : ℝ)) = 1 from by
    rw [NNReal.coe_zero, mul_zero, Real.exp_zero], one_div, hNeg]
  ring

/-! ### The escrowed model prices the forward exactly -/

/-- **The escrowed model prices the dividend-adjusted forward exactly.** The escrowed model is
the Black–Scholes lognormal model at the spot reduced by the dividends' present value, with the
same volatility and rate (Hull, ch. 15, "Dividends": substitute the stock price less the present
value of the dividends into Black–Scholes). Its expected terminal price is the spot minus the
**market price of the dividend schedule**, times `e^{rT}` — the dividend-adjusted forward of
`forward_price_discreteDividends`, with the schedule valued by
`price_fixedFlows_expNumeraire`. The identity is exact: the forward is linear in the terminal
value, so reducing the spot by the dividends' present value moves the forward by exactly their
compounded value. No second option price is defined or compared: no closed-form vanilla price
under the discrete-dividend model is claimed here (Healy 2021). -/
theorem escrowedTerminal_forward_eq_dividendAdjusted
    {P Q : Measure Ω} [IsProbabilityMeasure Q] {S₀ r σ T : ℝ} {Z : Ω → ℝ}
    (D : ℕ → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (τ : ι → ℝ≥0)
    (h : LognormalHyp Q
      (S₀ - ∑ i ∈ Finset.range n, D i * Real.exp (-r * (t i : ℝ))) r σ T Z) :
    ∫ ω, bsTerminal (S₀ - ∑ i ∈ Finset.range n, D i * Real.exp (-r * (t i : ℝ))) r σ T (Z ω) ∂Q
      = (S₀ - (Rates.deterministicMarket P (fun s ↦ Real.exp (r * s))
            (fun _s ↦ Real.exp_pos _) τ).price Q
            (fixedFlows t D n)) * Real.exp (r * T) := by
  rw [price_fixedFlows_expNumeraire r τ t D n]
  exact expected_terminal_eq_forward h

end MathFin
