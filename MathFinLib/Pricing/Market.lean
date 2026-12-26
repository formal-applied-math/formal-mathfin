/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Pavel Gusev, Huishu Xue, Yang Ye, axknxla
-/
module

public import MathFinLib.Contracts.Instruments.Options
public import MathFinLib.Pricing.Value
public import MathFinLib.Pricing.EquivMartingaleMeasure
public import MathFinLib.Pricing.StatePrices
public import MathFinLib.Pricing.Numeraire

/-!
# The market and its pricing functional

**A market** is a filtered measurable space with a reference measure `P`, the adapted prices
`S i t` of the traded assets and a strictly positive adapted numéraire `N t`. **A pricing
measure** up to a horizon `T` is a probability measure with the null events of `P` among the
events known at `T` (equivalent to `P` on `𝓕 T`) under which every deflated price `S i t / N t`,
frozen at `T`, is a martingale.

Equivalence is asked on `𝓕 T` only, as in Föllmer–Schied (§5.2) and Delbaen–Schachermayer: a
horizon-`T` market cannot tell measures apart beyond `𝓕 T`, and on an infinite path space the
risk-neutral and the physical laws are typically singular (i.i.d. coin flips with two
up-probabilities, Brownian motions with two drifts) while equivalent on every `𝓕 T`. For a finite
`P` nothing is lost: a pricing measure agrees on `𝓕 T` with one equivalent to `P` everywhere
(`IsPricingMeasure.exists_isEquivProbMeasure`), and a measure equivalent everywhere under which the
frozen deflated assets are martingales is a pricing measure
(`IsPricingMeasure.of_isEquivProbMeasure`). **The price** of a contract under a measure `Q` is its
value (`Contract.value`) with the deflator `N 0 / N t` on the market's assets:

  `price Q c = 𝔼_Q[∑ (N 0 / N tₖ) · cₖ]` over the contract's cash flows `cₖ` at `tₖ`.

This is the trunk the library's pricing devices hang on (docs/specs/2026-11-07-one-trunk-design.md,
§3 I1). It is a price when `Q` is a pricing measure and the deflated cash flows are integrable: the
definition is total, and the theorems that call it a price carry those conditions (docs/design.md
§2).

Two facts make it the price rather than one more integral:

* a traded asset is priced at its price: under a pricing measure, with a deterministic `N 0`, the
  claim that delivers asset `i` at a date `t ≤ T` is worth `𝔼_Q[S i 0]`
  (`IsPricingMeasure.price_pay_obs`);
* a fixed-dated contract's price depends on the market only through the law of what it reads: two
  markets, on two sample spaces, whose assets and deflators at the contract's observations and
  payment dates have one law under their measures give the same price
  (`price_eq_of_map_observation_eq`).
  A parametric price of a fixed-dated contract defined in one concrete model is therefore its
  price in every market with that law.

The price at an intermediate date `t` is the conditional expectation of the deflated cash flows
given `𝓕 t`, re-expressed at `t` (`priceAt`); deflated to `0`, it averages to the price
(`integral_deflator_mul_priceAt`, the tower property). The zero-coupon bond price `P(t, T)` of the
rates models is the price at `t` of one unit paid at `T`
(`Contracts.bondPrice_deflator_eq_priceAt`, in `Models/Rates/Caplet.lean`).

Changing the numéraire changes the measure and not the price: the market with numéraire `N`
in place of `B` prices a payment at `T` under the numéraire measure `Q^N` exactly as the original
market does under `Q` (`price_pay_withNumeraire`, the change-of-numéraire theorem
`changeOfNumeraire` read through the price). When `N / B` is a `Q`-martingale, `Q^N` is a pricing
measure of the new market (`Market.IsPricingMeasure.withNumeraire`).

On a finite sample space the price of a single payment is `statePricePricing` with the state
prices `q ω = (N 0 / N t)(ω) · Q {ω}` (`price_pay_eq_statePricePricing`), non-negative for every
`Q` (`statePrice_nonneg`).

## Main definitions

* `Market`: a filtered measurable space, its reference measure, the traded assets and a numéraire.
* `Market.deflator`: `N 0 / N t`. `Market.deflated`: `S i t / N t`.
* `Market.IsPricingMeasure`: a probability measure equivalent to `P` on `𝓕 T` making every
  deflated asset a martingale up to the horizon `T`.
* `Market.price`: the value of a finite-cashflow claim under a measure, deflated by the numéraire.
  Existing contracts and arbitrary measurable terminal claims use the same interpreter.
* `Market.priceAt`: the price at an intermediate date, a random variable.
* `Market.withNumeraire`: the same market with another numéraire.
* `Market.IsMoneyMarket`: the numéraire is the bank account `e^{rt}`, the hypothesis of the
  `_of_numeraire_exp` results. Unit numéraire is the case `r = 0`; the Black–Scholes,
  clocked-volatility, one-date and revealed markets state it as a named `isMoneyMarket` lemma.

## Main results

* `Market.price_contract`, `Market.price_terminalClaim`: the common price specializes to the
  existing contract value and to the discounted measurable terminal-payoff integral.

* `Market.price_eq_value_of_numeraire`: a deterministic numéraire prices by the deterministic
  deflator `f 0 / f t`; with unit numéraire, the rate-zero case of the `_of_numeraire_exp`
  results below, the call and the put are the plain integrals of their payoffs.
* `Market.price_pay_of_numeraire_exp`: with the money-market numéraire `e^{rt}` a payment at `T`
  is worth the `Q`-integral of its payoff, discounted by `e^{−rT}`;
  `Market.price_pay_obs_of_numeraire_exp`, `Market.price_europeanCall_of_numeraire_exp` and
  `Market.price_europeanPut_of_numeraire_exp` are the asset, the call and the put;
  `Market.price_pay_obs_eq_integral_map` and `Market.price_europeanCall_eq_integral_map` read
  the first two off the `Q`-law of the asset at `T`.
* `Market.IsPricingMeasure.le_price_european`, `Market.IsPricingMeasure.price_european_le`: the
  model-free bounds on the call and the put.
* `Market.stronglyMeasurable_deflator`: the deflator `N 0 / N T` is `𝓕 T`-measurable.
* `Market.IsPricingMeasure.of_isEquivProbMeasure`: a measure equivalent to `P` everywhere that
  makes the deflated assets frozen martingales is a pricing measure.
* `Market.IsPricingMeasure.of_trim_eq`: a measure that agrees with a pricing measure on `𝓕 T` is
  one.
* `Market.IsPricingMeasure.exists_isEquivProbMeasure`: a pricing measure agrees on `𝓕 T` with a
  pricing measure equivalent to `P` everywhere.
* `Market.IsPricingMeasure.mono`: a pricing measure up to `T` prices every earlier horizon;
  `Market.IsPricingMeasure.integrable_deflator_mul_call`: the deflated call payoff is integrable.
* `Market.IsPricingMeasure.congr`: markets with the same reference measure and information whose
  deflated assets agree up to the horizon have the same pricing measures up to it.
* `Market.IsPricingMeasure.price_pay_obs`: a traded asset is priced at its initial price
  (`Market.IsPricingMeasure.price_pay_obs_of_ae_eq` when that price is a known constant);
  `Market.IsPricingMeasure.integrable_deflator_mul_asset`: the deflated asset at `T` is
  `Q`-integrable; `Market.IsPricingMeasure.integrable_asset`: with unit numéraire so is the asset,
  and `Market.IsPricingMeasure.integrable_asset_of_numeraire_exp` with the money-market numéraire.
* `Market.IsPricingMeasure.deflator_mul_asset_ae_eq`: a discounted price that stays on one side of
  its initial value is constant.
* `Market.price_forward_eq_zero_iff`: a forward is worth zero exactly at the ratio of the prices of
  the delivered asset and the zero-coupon bond.
* `Market.IsPricingMeasure.price_pay_obs_pos`: an asset that can be worth something has a positive
  price; `Market.IsPricingMeasure.antitone_price_europeanCall`: under the money-market numéraire
  a call struck lower is worth at least as much.
* `Market.price_eq_of_equiv`: statically equivalent contracts have one price, in every market.
* `Market.priceₗ`: the price as a linear map on the classes of contracts up to static equivalence
  with integrable deflated present value.
* `Market.price_eq_of_map_observation_eq`: law invariance of the price.
* `Market.deflator_mul_priceAt` recovers the conditional value of the deflated cash flows.
* `Market.integral_deflator_mul_priceAt`: the deflated price at `t` averages to the price.
* `Market.IsPricingMeasure.withNumeraire`: if `N / B` is a martingale, the numéraire measure
  prices the market with numéraire `N`.
* `Market.price_pay_withNumeraire_of_le`: a payment known at its date `t ≤ T` has the same price in
  the two markets; `Market.price_pay_withNumeraire` is the payment at `T` of any observations, which
  needs no martingale property.
* `Market.price_pay_eq_statePricePricing`: on a finite sample space the price of a payment is
  state-price pricing, with non-negative state prices (`Market.statePrice_nonneg`).

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 11 and ch. 17, for put–call
  parity
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 5, for the forward read
  out of option prices

## Tags

market, numéraire, deflator, pricing measure, equivalent martingale measure, risk-neutral
pricing, law invariance, state prices, MSC 91G20, MSC 60G44, JEL G12, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib

/-- **A market**: a measurable space with a reference measure `P` and a filtration `𝓕`, the
adapted prices `asset i t` of the traded assets, and a strictly positive adapted numéraire. -/
structure Market (ι Ω : Type*) [mΩ : MeasurableSpace Ω] where
  /-- The reference (physical) measure. -/
  P : Measure Ω
  /-- The information available at each date. -/
  𝓕 : Filtration ℝ≥0 mΩ
  /-- The price of each traded asset at each date. -/
  asset : ι → ℝ≥0 → Ω → ℝ
  /-- The numéraire, in which prices are expressed. -/
  numeraire : ℝ≥0 → Ω → ℝ
  numeraire_pos : ∀ t ω, 0 < numeraire t ω
  asset_adapted : ∀ i, StronglyAdapted 𝓕 (asset i)
  numeraire_adapted : StronglyAdapted 𝓕 numeraire

namespace Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The deflator `N 0 / N t`: a cash flow at `t` is worth `N 0 / N t` times itself at `0`. -/
noncomputable def deflator (M : Market ι Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.numeraire 0 ω / M.numeraire t ω

/-- The price of asset `i` in units of the numéraire, `S i t / N t`. -/
noncomputable def deflated (M : Market ι Ω) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.asset i t ω / M.numeraire t ω

/-- **`Q` prices the market up to `T`**: a probability measure with the null events of `P` among
the events known at `T` (`Q` and `P` restricted to `𝓕 T` are mutually absolutely continuous), under
which every deflated asset, frozen at `T`, is an `𝓕`-martingale. -/
structure IsPricingMeasure (M : Market ι Ω) (T : ℝ≥0) (Q : Measure Ω) : Prop where
  isProb : IsProbabilityMeasure Q
  ac : Q.trim (M.𝓕.le T) ≪ M.P.trim (M.𝓕.le T)
  ac' : M.P.trim (M.𝓕.le T) ≪ Q.trim (M.𝓕.le T)
  martingale (i : ι) : Martingale (fun t ↦ M.deflated i (min t T)) M.𝓕 Q

/-- **The price of a cashflow claim** under `Q`: its value with the deflator `N 0 / N t`
on the market's assets. It is a price when `Q` is a pricing measure (`IsPricingMeasure`) and
the deflated cash flows are `Q`-integrable. Contracts and measurable terminal claims share this
cashflow interpreter.
Under another measure it is an integral with no pricing meaning, and for a non-integrable claim
it is the Bochner integral's junk value `0`. -/
noncomputable def price {C : Type*} [HasCashflows ι C]
    (M : Market ι Ω) (Q : Measure Ω) (c : C) : ℝ :=
  HasCashflows.value Q M.deflator M.asset c

/-- Existing contracts have exactly their original value under the generalized price. -/
theorem price_contract (M : Market ι Ω) (Q : Measure Ω) (c : Contract ι) :
    M.price Q c = c.value Q M.deflator M.asset := rfl

/-- The price of the zero-coupon bond is the mean of the deflator at its maturity. -/
theorem price_zeroCouponBond (M : Market ι Ω) (Q : Measure Ω) (T : ℝ≥0) :
    M.price Q (zeroCouponBond T) = ∫ ω, M.deflator T ω ∂Q := by
  rw [price_contract, Contract.value_pay]
  simp [Payoff.eval]

/-- The price of a measurable terminal claim is its discounted terminal-payoff integral.
As for any price, the financial interpretation requires a pricing measure and integrability. -/
theorem price_terminalClaim (M : Market ι Ω) (Q : Measure Ω) (c : TerminalClaim ι) :
    M.price Q c = ∫ ω, M.deflator c.maturity ω *
      c.payoff (fun i ↦ M.asset i c.maturity ω) ∂Q := by
  simp only [price, HasCashflows.value, HasCashflows.valueOf, TerminalClaim.pathPV_eq, scenarioAt]

theorem deflator_pos (M : Market ι Ω) (t : ℝ≥0) (ω : Ω) : 0 < M.deflator t ω :=
  div_pos (M.numeraire_pos 0 ω) (M.numeraire_pos t ω)

/-- **Statically equivalent contracts have one price**, in every market and under every measure:
the price is a contract value (`Contracts.Contract.value_eq_of_equiv`). Where one side is only an
integral with no pricing meaning, or the junk `0`, so is the other. -/
theorem price_eq_of_equiv (M : Market ι Ω) (Q : Measure Ω) {a b : Contract ι} (h : a ≈ b) :
    M.price Q a = M.price Q b :=
  Contract.value_eq_of_equiv h Q _ _

/-- **The price as a linear map**: on the classes of contracts up to static equivalence whose
deflated present value is `Q`-integrable, the price is `Contract.Static.valueₗ` at the market's
deflator and assets. Where `price` is a price, the parities are identities in the module of
classes and the price respects them. -/
noncomputable def priceₗ (M : Market ι Ω) (Q : Measure Ω) :
    Contract.Static.integrable Q M.deflator M.asset →ₗ[ℝ] ℝ :=
  Contract.Static.valueₗ Q M.deflator M.asset

/-- On the class of a contract, `priceₗ` is `price`. -/
theorem priceₗ_mk (M : Market ι Ω) (Q : Measure Ω) (c : Contract ι)
    (h : Contract.Static.mk c ∈ Contract.Static.integrable Q M.deflator M.asset) :
    M.priceₗ Q ⟨Contract.Static.mk c, h⟩ = M.price Q c := rfl

theorem measurable_asset (M : Market ι Ω) (i : ι) (t : ℝ≥0) : Measurable (M.asset i t) :=
  ((M.asset_adapted i t).mono (M.𝓕.le t)).measurable

theorem measurable_numeraire (M : Market ι Ω) (t : ℝ≥0) : Measurable (M.numeraire t) :=
  ((M.numeraire_adapted t).mono (M.𝓕.le t)).measurable

theorem measurable_deflator (M : Market ι Ω) (t : ℝ≥0) : Measurable (M.deflator t) :=
  (M.measurable_numeraire 0).div (M.measurable_numeraire t)

/-- **A deterministic numéraire gives a deterministic deflator**: if `N t ω = f t` for every date
and state, the deflator is `f 0 / f t`. -/
theorem deflator_of_numeraire {M : Market ι Ω} {f : ℝ≥0 → ℝ}
    (hf : ∀ t ω, M.numeraire t ω = f t) (t : ℝ≥0) (ω : Ω) : M.deflator t ω = f 0 / f t := by
  simp only [deflator, hf]

/-- **The money market at the rate `r`**: the numéraire is the bank account `e^{rt}`. The
Black–Scholes, clocked-volatility, one-date and revealed markets are instances, each stating a
named `isMoneyMarket` lemma; a market with unit numéraire is the case `r = 0`. -/
structure IsMoneyMarket (M : Market ι Ω) (r : ℝ) : Prop where
  /-- The numéraire at date `t` is `e^{rt}`, in every scenario. -/
  numeraire_eq : ∀ (t : ℝ≥0) (ω : Ω), M.numeraire t ω = Real.exp (r * t)

/-- **The money-market deflator**: with the numéraire `e^{rt}` the deflator is the discount
`e^{−rt}`. The Black–Scholes, clocked-volatility and one-date markets are instances. -/
theorem deflator_of_numeraire_exp {M : Market ι Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) (t : ℝ≥0) (ω : Ω) :
    M.deflator t ω = Real.exp (-r * t) := by
  simp only [deflator_of_numeraire hN.numeraire_eq, NNReal.coe_zero, mul_zero, Real.exp_zero,
    one_div, neg_mul, Real.exp_neg]

/-- **A deterministic numéraire prices by a deterministic deflator**: if `N t ω = f t`, the price
of a contract is its value with the deflator `f 0 / f t`. The money-market, Bachelier,
clocked-volatility and one-date markets are instances. -/
theorem price_eq_value_of_numeraire {M : Market ι Ω} {f : ℝ≥0 → ℝ}
    (hf : ∀ t ω, M.numeraire t ω = f t) (Q : Measure Ω) (c : Contract ι) :
    M.price Q c = c.value Q (fun t _ ↦ f 0 / f t) M.asset :=
  congrArg (fun D ↦ c.value Q D M.asset) (funext fun t ↦ funext (deflator_of_numeraire hf t))

/-- **A payment under the money-market numéraire** is worth the `Q`-integral of its payoff,
discounted by `e^{−rT}`, under any measure `Q`. -/
theorem price_pay_of_numeraire_exp {M : Market ι Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) (Q : Measure Ω) (T : ℝ≥0) (a : Payoff ι) :
    M.price Q (.pay T a) = Real.exp (-r * T) * ∫ ω, a.eval (scenarioAt M.asset ω) ∂Q := by
  rw [price_contract, Contract.value_pay, ← integral_const_mul]
  simp only [deflator_of_numeraire_exp hN]

/-- **The asset delivered at `T`, under the money-market numéraire**, is worth the discounted mean
`e^{−rT} 𝔼_Q[S_T]`, under any measure `Q`. -/
theorem price_pay_obs_of_numeraire_exp {M : Market ι Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) (Q : Measure Ω) (i : ι) (T : ℝ≥0) :
    M.price Q (.pay T (.obs i T)) = Real.exp (-r * T) * ∫ ω, M.asset i T ω ∂Q :=
  price_pay_of_numeraire_exp hN Q T (.obs i T)

/-- **The call under the money-market numéraire** is worth `e^{−rT} 𝔼_Q[(S_T − K)⁺]`, under any
measure `Q`. -/
theorem price_europeanCall_of_numeraire_exp {M : Market Unit Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) (Q : Measure Ω) (K : ℝ) (T : ℝ≥0) :
    M.price Q (europeanCall K T) = Real.exp (-r * T) * ∫ ω, max (M.asset () T ω - K) 0 ∂Q :=
  price_pay_of_numeraire_exp hN Q T (europeanCallPayoff K T)

/-- **The put under the money-market numéraire** is worth `e^{−rT} 𝔼_Q[(K − S_T)⁺]`, under any
measure `Q`. -/
theorem price_europeanPut_of_numeraire_exp {M : Market Unit Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) (Q : Measure Ω) (K : ℝ) (T : ℝ≥0) :
    M.price Q (europeanPut K T) = Real.exp (-r * T) * ∫ ω, max (K - M.asset () T ω) 0 ∂Q :=
  price_pay_of_numeraire_exp hN Q T (europeanPutPayoff K T)

/-- **The asset delivered at `T` is priced off its law**: under the money-market numéraire its
price is the discounted mean of the `Q`-law of the asset at `T`. -/
theorem price_pay_obs_eq_integral_map {M : Market ι Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) (Q : Measure Ω) (i : ι) (T : ℝ≥0) :
    M.price Q (.pay T (.obs i T)) = Real.exp (-r * T) * ∫ x, x ∂Q.map (M.asset i T) := by
  rw [price_pay_obs_of_numeraire_exp hN,
    integral_map (M.measurable_asset i T).aemeasurable (f := fun x : ℝ ↦ x)
      measurable_id.aestronglyMeasurable]

/-- **The call is priced off the law of the asset at `T`**: under the money-market numéraire its
price is `e^{−rT} ∫ (x − K)⁺ dρ`, with `ρ` the `Q`-law of the asset at `T`. -/
theorem price_europeanCall_eq_integral_map {M : Market Unit Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) (Q : Measure Ω) (K : ℝ) (T : ℝ≥0) :
    M.price Q (europeanCall K T)
      = Real.exp (-r * T) * ∫ x, max (x - K) 0 ∂Q.map (M.asset () T) := by
  rw [price_europeanCall_of_numeraire_exp hN,
    integral_map (M.measurable_asset () T).aemeasurable (f := fun x : ℝ ↦ max (x - K) 0)
      ((measurable_id'.sub_const K).max measurable_const).aestronglyMeasurable]

/-- Each deflated asset is adapted. -/
theorem stronglyAdapted_deflated (M : Market ι Ω) (i : ι) : StronglyAdapted M.𝓕 (M.deflated i) :=
  fun t ↦
    ((M.asset_adapted i t).measurable.div (M.numeraire_adapted t).measurable).stronglyMeasurable

/-- The deflator `N 0 / N T` is known at `T`. -/
theorem stronglyMeasurable_deflator (M : Market ι Ω) (T : ℝ≥0) :
    StronglyMeasurable[M.𝓕 T] (M.deflator T) :=
  (((M.numeraire_adapted 0).mono (M.𝓕.mono (zero_le (a := T)))).measurable.div
    (M.numeraire_adapted T).measurable).stronglyMeasurable

/-- **A measure equivalent to `P` everywhere is a pricing measure** as soon as every deflated asset,
frozen at `T`, is a martingale under it. -/
theorem IsPricingMeasure.of_isEquivProbMeasure {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : IsEquivProbMeasure M.P Q)
    (hmart : ∀ i, Martingale (fun t ↦ M.deflated i (min t T)) M.𝓕 Q) :
    M.IsPricingMeasure T Q :=
  ⟨hQ.isProb, hQ.ac.trim _, hQ.ac'.trim _, hmart⟩

/-- **A pricing measure equivalent to `P` everywhere** is an equivalent martingale measure for each
deflated asset. -/
theorem IsPricingMeasure.isEMM {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) (hQP : IsEquivProbMeasure M.P Q) (i : ι) :
    IsEMM M.𝓕 M.P (M.deflated i) T Q :=
  ⟨hQP, hQ.martingale i⟩

/-- **A pricing measure is determined by its restriction to `𝓕 T`**: a measure that agrees with a
pricing measure on `𝓕 T` is one. The deflated assets frozen at `T` are `𝓕 T`-measurable, so they
are martingales under both (`martingale_min_of_trim_eq`). -/
theorem IsPricingMeasure.of_trim_eq {M : Market ι Ω} {T : ℝ≥0} {Q Q' : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) (h : Q.trim (M.𝓕.le T) = Q'.trim (M.𝓕.le T)) :
    M.IsPricingMeasure T Q' := by
  have := hQ.isProb
  have hQ' : IsProbabilityMeasure Q' := ⟨by
    rw [← trim_measurableSet_eq (M.𝓕.le T) (@MeasurableSet.univ _ (M.𝓕 T)), ← h,
      trim_measurableSet_eq (M.𝓕.le T) (@MeasurableSet.univ _ (M.𝓕 T)), measure_univ]⟩
  refine ⟨hQ', ?_, ?_, fun i ↦ martingale_min_of_trim_eq h (hQ.martingale i)⟩
  · rw [← h]
    exact hQ.ac
  · rw [← h]
    exact hQ.ac'

/-- A pricing measure up to `T` is a pricing measure up to every earlier horizon. -/
theorem IsPricingMeasure.mono {M : Market ι Ω} {d T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) (hd : d ≤ T) : M.IsPricingMeasure d Q := by
  have := hQ.isProb
  refine ⟨hQ.isProb, ?_, ?_, fun i ↦ ?_⟩
  · simpa only [trim_trim] using hQ.ac.trim (M.𝓕.mono hd)
  · simpa only [trim_trim] using hQ.ac'.trim (M.𝓕.mono hd)
  · have h := martingale_min_of_martingale (hQ.martingale i) d
    simpa only [min_assoc, min_eq_left hd] using h

/-- **Markets that agree up to the horizon have the same pricing measures up to it.** If `M'` has
the reference measure and the information of `M`, and its deflated assets are those of `M` at
every date `t ≤ T`, then a measure that prices `M` up to `T` prices `M'` up to `T`: the definition
reads nothing else of a market. -/
theorem IsPricingMeasure.congr {M M' : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) (hP : M'.P = M.P) (h𝓕 : M'.𝓕 = M.𝓕)
    (hdefl : ∀ i, ∀ t ≤ T, M'.deflated i t = M.deflated i t) : M'.IsPricingMeasure T Q := by
  obtain ⟨P', 𝓕', asset', numeraire', hpos', hasset', hnum'⟩ := M'
  obtain rfl : P' = M.P := hP
  obtain rfl : 𝓕' = M.𝓕 := h𝓕
  refine ⟨hQ.isProb, hQ.ac, hQ.ac', fun i ↦ ?_⟩
  convert hQ.martingale i using 2 with t
  exact hdefl i _ (min_le_right t T)

/-- **A pricing measure agrees on `𝓕 T` with one equivalent to `P` everywhere.** Weight `P` by the
density of `Q` with respect to `P` on `𝓕 T` (`exists_isEquivProbMeasure_trim_eq`); the deflated
assets frozen at `T` are `𝓕 T`-measurable, so they stay martingales under the new measure
(`martingale_min_of_trim_eq`). This is how a pricing measure meets the theorems stated for an
`IsEMM`. -/
theorem IsPricingMeasure.exists_isEquivProbMeasure {M : Market ι Ω} [IsFiniteMeasure M.P]
    {T : ℝ≥0} {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) :
    ∃ Q', IsEquivProbMeasure M.P Q' ∧ M.IsPricingMeasure T Q' ∧
      Q'.trim (M.𝓕.le T) = Q.trim (M.𝓕.le T) := by
  have := hQ.isProb
  obtain ⟨Q', hQ', htrim⟩ := exists_isEquivProbMeasure_trim_eq (M.𝓕.le T) hQ.ac hQ.ac'
  have := hQ'.isProb
  exact ⟨Q', hQ', .of_isEquivProbMeasure hQ' fun i ↦
    martingale_min_of_trim_eq htrim.symm (hQ.martingale i), htrim⟩

/-- **A traded asset is priced at its price.** Under a pricing measure up to `T`, with a
deterministic initial numéraire `N 0 = n₀`, the claim that delivers asset `i` at a date `t ≤ T` is
worth `𝔼_Q[S i 0]`: the deflated asset is a `Q`-martingale, so its mean at `t` is its mean at
`0`. -/
theorem IsPricingMeasure.price_pay_obs {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) {n₀ : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀) (i : ι)
    {t : ℝ≥0} (ht : t ≤ T) :
    M.price Q (.pay t (.obs i t)) = ∫ ω, M.asset i 0 ω ∂Q := by
  have := hQ.isProb
  have hmart : ∫ ω, M.deflated i t ω ∂Q = ∫ ω, M.deflated i 0 ω ∂Q := by
    rw [← integral_condExp (M.𝓕.le 0)]
    refine integral_congr_ae ?_
    have h := (hQ.martingale i).condExp_ae_eq (zero_le (a := t))
    rwa [min_eq_left ht, min_eq_left (zero_le (a := T))] at h
  calc M.price Q (.pay t (.obs i t)) = n₀ * ∫ ω, M.deflated i t ω ∂Q := by
        rw [price_contract, Contract.value_pay, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [deflator, deflated, Payoff.eval, scenarioAt, hN₀]
        ring
    _ = ∫ ω, M.asset i 0 ω ∂Q := by
        rw [hmart, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        have hn₀ : n₀ ≠ 0 := (hN₀ ω ▸ M.numeraire_pos 0 ω).ne'
        simp only [deflated, hN₀]
        field_simp

/-- **An asset with a known initial price is priced at it.** Under a pricing measure up to `T`,
with a deterministic initial numéraire, an asset that is quoted at the constant `x₀` at time `0`,
`Q`-almost surely, is worth `x₀` when delivered at a date `t ≤ T`
(`IsPricingMeasure.price_pay_obs`). -/
theorem IsPricingMeasure.price_pay_obs_of_ae_eq {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) {n₀ : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀) (i : ι) {x₀ : ℝ}
    (h0 : ∀ᵐ ω ∂Q, M.asset i 0 ω = x₀) {t : ℝ≥0} (ht : t ≤ T) :
    M.price Q (.pay t (.obs i t)) = x₀ := by
  have := hQ.isProb
  rw [hQ.price_pay_obs hN₀ i ht, integral_congr_ae h0, integral_const, probReal_univ, one_smul]

/-- **The discounted asset has the mean of its known initial price.** Under a pricing measure up
to `T`, with a deterministic initial numéraire, an asset quoted at the constant `x₀` at time `0`,
`Q`-almost surely, has `𝔼_Q[(N 0 / N t) · S i t] = x₀` at every date `t ≤ T`: the integral is
the price of the asset delivered at `t` (`IsPricingMeasure.price_pay_obs_of_ae_eq`). -/
theorem IsPricingMeasure.integral_deflator_mul_asset_of_ae_eq {M : Market ι Ω} {T : ℝ≥0}
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) {n₀ : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀)
    (i : ι) {x₀ : ℝ} (h0 : ∀ᵐ ω ∂Q, M.asset i 0 ω = x₀) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, M.deflator t ω * M.asset i t ω ∂Q = x₀ := by
  simpa [price_contract, Contract.value_pay, Payoff.eval, scenarioAt] using
    hQ.price_pay_obs_of_ae_eq hN₀ i h0 ht

/-- **A deflated asset is integrable under a pricing measure.** With a deterministic initial
numéraire `N 0 = n₀`, the asset delivered at `T` has `Q`-integrable value `(N 0 / N T) · S i T`
at `0`: it is `n₀` times the deflated asset, a `Q`-martingale. -/
theorem IsPricingMeasure.integrable_deflator_mul_asset {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) {n₀ : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀) (i : ι) :
    Integrable (fun ω ↦ M.deflator T ω * M.asset i T ω) Q := by
  have h := (hQ.martingale i).integrable T
  simp only [min_self] at h
  refine (h.const_mul n₀).congr (.of_forall fun ω ↦ ?_)
  simp only [deflator, deflated, hN₀]
  ring

/-- **A discounted price that stays on one side of its initial value is constant.** Let `Q` be a
pricing measure up to `T`, with a deterministic initial numéraire and an asset quoted at the
constant `x₀` at time `0`, `Q`-almost surely. If the discounted asset at `T` is `Q`-almost surely at
least `x₀`, or `Q`-almost surely at most `x₀`, then it is `x₀` almost surely: its mean is `x₀`. -/
theorem IsPricingMeasure.deflator_mul_asset_ae_eq {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) {n₀ : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀) (i : ι) {x₀ : ℝ}
    (h0 : ∀ᵐ ω ∂Q, M.asset i 0 ω = x₀)
    (h : (∀ᵐ ω ∂Q, x₀ ≤ M.deflator T ω * M.asset i T ω) ∨
      ∀ᵐ ω ∂Q, M.deflator T ω * M.asset i T ω ≤ x₀) :
    ∀ᵐ ω ∂Q, M.deflator T ω * M.asset i T ω = x₀ := by
  have := hQ.isProb
  have hint := hQ.integrable_deflator_mul_asset hN₀ i
  have hmean : ∫ _, x₀ ∂Q = ∫ ω, M.deflator T ω * M.asset i T ω ∂Q := by
    rw [hQ.integral_deflator_mul_asset_of_ae_eq hN₀ i h0 le_rfl, integral_const, probReal_univ,
      one_smul]
  rcases h with h | h
  · filter_upwards [(integral_eq_iff_of_ae_le (integrable_const x₀) hint h).1 hmean] with ω hω
      using hω.symm
  · exact (integral_eq_iff_of_ae_le hint (integrable_const x₀) h).1 hmean.symm

/-- With a deterministic initial numéraire and a nonnegative strike, the deflated call payoff at
`T` is integrable under a pricing measure up to `T`: it is at most the deflated asset. -/
theorem IsPricingMeasure.integrable_deflator_mul_call {M : Market ι Ω} {T : ℝ≥0}
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) {n₀ K : ℝ}
    (hN₀ : ∀ ω, M.numeraire 0 ω = n₀) (hK : 0 ≤ K) (i : ι) :
    Integrable (fun ω ↦ M.deflator T ω * max (M.asset i T ω - K) 0) Q := by
  have hm : Measurable (fun ω ↦ M.deflator T ω * max (M.asset i T ω - K) 0) :=
    (M.measurable_deflator T).mul
      (((M.measurable_asset i T).sub measurable_const).max measurable_const)
  refine (hQ.integrable_deflator_mul_asset hN₀ i).norm.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hp := (M.deflator_pos T ω).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (le_max_right _ _)),
    mul_max_of_nonneg _ _ hp, mul_zero]
  exact max_le ((mul_le_mul_of_nonneg_left (sub_le_self _ hK) hp).trans (le_abs_self _))
    (abs_nonneg _)

/-- With the money-market numéraire `e^{rt}` the asset at `T` is integrable under a pricing
measure up to `T`: its discounted value is a `Q`-martingale. -/
theorem IsPricingMeasure.integrable_asset_of_numeraire_exp {M : Market Unit Ω} {T : ℝ≥0}
    {Q : Measure Ω} {r : ℝ} (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket r) : Integrable (M.asset () T) Q := by
  have h := hQ.integrable_deflator_mul_asset (hN.numeraire_eq 0) ()
  simp only [deflator_of_numeraire_exp hN] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (Real.exp_pos _).ne') _).1 h

/-- With unit numéraire, the money market at the rate `r = 0`, the asset at `T` is integrable
under a pricing measure up to `T`. -/
theorem IsPricingMeasure.integrable_asset {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0) :
    Integrable (M.asset () T) Q :=
  hQ.integrable_asset_of_numeraire_exp (r := 0) hN

/-- **An asset that can be worth something has a positive price.** Under the money-market
numéraire and a pricing measure `Q` up to `T`, if the asset at `T` is nonnegative `Q`-almost
surely and positive with positive `Q`-probability, then the claim that delivers it at `T` is worth
`e^{−rT} 𝔼_Q[S_T] > 0`. -/
theorem IsPricingMeasure.price_pay_obs_pos {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω} {r : ℝ}
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket r)
    (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) (h0 : Q {ω | 0 < M.asset () T ω} ≠ 0) :
    0 < M.price Q (.pay T (.obs () T)) := by
  rw [price_pay_obs_of_numeraire_exp hN]
  exact mul_pos (Real.exp_pos _) ((integral_pos_iff_support_of_nonneg_ae hnn
    (hQ.integrable_asset_of_numeraire_exp hN)).2 ((pos_iff_ne_zero.2 h0).trans_le
      (measure_mono fun ω hω ↦ (ne_of_gt hω : M.asset () T ω ≠ 0))))

/-- **The forward price.** Let the deflator and the deflated asset `i` be integrable at `T` and the
zero-coupon bond have a nonzero price. The forward that delivers asset `i` at `T` against the
payment `F` is worth zero exactly when `F` is the price of the delivered asset divided by the price
of the bond. Both prices are taken under `Q` and may come from any model. -/
theorem price_forward_eq_zero_iff {M : Market ι Ω} {Q : Measure Ω} {T : ℝ≥0} {i : ι}
    (hD : Integrable (M.deflator T) Q)
    (hX : Integrable (fun ω ↦ M.deflator T ω * M.asset i T ω) Q)
    (h : M.price Q (zeroCouponBond T) ≠ 0) (F : ℝ) :
    M.price Q (.pay T (.sub (.obs i T) (.const F))) = 0 ↔
      F = M.price Q (.pay T (.obs i T)) / M.price Q (zeroCouponBond T) := by
  have key : M.price Q (.pay T (.sub (.obs i T) (.const F)))
      = M.price Q (.pay T (.obs i T)) - F * M.price Q (zeroCouponBond T) := by
    simp only [price_contract, Contract.value_pay, Payoff.eval, scenarioAt, mul_sub, mul_one]
    rw [integral_sub hX (hD.mul_const F), integral_mul_const, mul_comm F]
  rw [key, sub_eq_zero, eq_div_iff h, eq_comm]

/-- **A call struck lower is worth at least as much.** Under the money-market numéraire and a
pricing measure up to `T`, the price of the call paid at `T` is nonincreasing in the strike: its
payoff is (`antitone_call_payoff`), and the payoffs are integrable
(`IsPricingMeasure.integrable_asset_of_numeraire_exp`). -/
theorem IsPricingMeasure.antitone_price_europeanCall {M : Market Unit Ω} {T : ℝ≥0}
    {Q : Measure Ω} {r : ℝ} (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket r) :
    Antitone fun K ↦ M.price Q (europeanCall K T) := fun K K' hK ↦ by
  have := hQ.isProb
  have hint (L : ℝ) : Integrable (fun ω ↦ max (M.asset () T ω - L) 0) Q :=
    ((hQ.integrable_asset_of_numeraire_exp hN).sub (integrable_const L)).pos_part
  simp only [price_europeanCall_of_numeraire_exp hN]
  exact mul_le_mul_of_nonneg_left (integral_mono (hint K') (hint K) fun ω ↦
    antitone_call_payoff (M.asset () T ω) hK) (Real.exp_pos _).le

/-- **Model-free lower bounds under a pricing measure.** With a deterministic initial numéraire,
an asset quoted at `x₀` and a deflator integrable at `T`, the call is worth at least
`max (x₀ − K Z) 0` and the put at least `max (K Z − x₀) 0`, where `Z` is the price of the
zero-coupon bond paying at `T`. No law of the asset is assumed. -/
theorem IsPricingMeasure.le_price_european {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) {n₀ x₀ : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀)
    (h0 : ∀ᵐ ω ∂Q, M.asset () 0 ω = x₀) (hD : Integrable (M.deflator T) Q) (K : ℝ) :
    max (x₀ - K * M.price Q (zeroCouponBond T)) 0 ≤ M.price Q (europeanCall K T) ∧
      max (K * M.price Q (zeroCouponBond T) - x₀) 0 ≤ M.price Q (europeanPut K T) := by
  have hX := hQ.integrable_deflator_mul_asset hN₀ ()
  have hm := hQ.integral_deflator_mul_asset_of_ae_eq hN₀ () h0 le_rfl
  have hZ := M.price_zeroCouponBond Q T
  have hpos (ω : Ω) := (M.deflator_pos T ω).le
  have hC : M.price Q (europeanCall K T)
      = ∫ ω, max (M.deflator T ω * M.asset () T ω - M.deflator T ω * K) 0 ∂Q := by
    rw [price_contract, europeanCall, Contract.value_pay]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have e : (europeanCallPayoff K T).eval (scenarioAt M.asset ω)
        = max (M.asset () T ω - K) 0 := by
      simp [europeanCallPayoff, Payoff.eval, scenarioAt]
    simp only [e, mul_max_of_nonneg _ _ (hpos ω), mul_zero, mul_sub]
  have hP : M.price Q (europeanPut K T)
      = ∫ ω, max (M.deflator T ω * K - M.deflator T ω * M.asset () T ω) 0 ∂Q := by
    rw [price_contract, europeanPut, Contract.value_pay]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have e : (europeanPutPayoff K T).eval (scenarioAt M.asset ω)
        = max (K - M.asset () T ω) 0 := by
      simp [europeanPutPayoff, Payoff.eval, scenarioAt]
    simp only [e, mul_max_of_nonneg _ _ (hpos ω), mul_zero, mul_sub]
  have hCi : Integrable
      (fun ω ↦ max (M.deflator T ω * M.asset () T ω - M.deflator T ω * K) 0) Q :=
    (hX.sub (hD.mul_const K)).pos_part
  have hPi : Integrable
      (fun ω ↦ max (M.deflator T ω * K - M.deflator T ω * M.asset () T ω) 0) Q :=
    ((hD.mul_const K).sub hX).pos_part
  have hpar : M.price Q (europeanCall K T) - M.price Q (europeanPut K T)
      = x₀ - K * M.price Q (zeroCouponBond T) := by
    have he (ω : Ω) : max (M.deflator T ω * M.asset () T ω - M.deflator T ω * K) 0
        - max (M.deflator T ω * K - M.deflator T ω * M.asset () T ω) 0
        = M.deflator T ω * M.asset () T ω - M.deflator T ω * K := by
      rw [← neg_sub (M.deflator T ω * M.asset () T ω)]
      exact max_zero_sub_max_neg_zero_eq_self _
    rw [hC, hP, hZ, ← integral_sub hCi hPi]
    simp only [he]
    rw [integral_sub hX (hD.mul_const K), integral_mul_const, hm, mul_comm K]
  have hC0 : 0 ≤ M.price Q (europeanCall K T) := by
    rw [hC]
    exact integral_nonneg fun _ ↦ le_max_right _ _
  have hP0 : 0 ≤ M.price Q (europeanPut K T) := by
    rw [hP]
    exact integral_nonneg fun _ ↦ le_max_right _ _
  exact ⟨max_le (by linarith) hC0, max_le (by linarith) hP0⟩

/-- **Model-free upper bounds under a pricing measure.** For a nonnegative asset and strike, with a
deterministic initial numéraire and an asset quoted at `x₀`, the call is worth at most `x₀` and the
put at most `K Z`, where `Z` is the price of the zero-coupon bond paying at `T`. -/
theorem IsPricingMeasure.price_european_le {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) {n₀ x₀ K : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀)
    (h0 : ∀ᵐ ω ∂Q, M.asset () 0 ω = x₀) (hD : Integrable (M.deflator T) Q)
    (hS : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) (hK : 0 ≤ K) :
    M.price Q (europeanCall K T) ≤ x₀ ∧
      M.price Q (europeanPut K T) ≤ K * M.price Q (zeroCouponBond T) := by
  have hX := hQ.integrable_deflator_mul_asset hN₀ ()
  have hm := hQ.integral_deflator_mul_asset_of_ae_eq hN₀ () h0 le_rfl
  have hZ := M.price_zeroCouponBond Q T
  have hpos (ω : Ω) := (M.deflator_pos T ω).le
  constructor
  · rw [price_contract, europeanCall, Contract.value_pay, ← hm]
    refine integral_mono_of_nonneg (.of_forall fun ω ↦ ?_) hX ?_
    · exact mul_nonneg (hpos ω) (by simp [europeanCallPayoff, Payoff.eval, scenarioAt])
    · filter_upwards [hS] with ω hω
      refine mul_le_mul_of_nonneg_left ?_ (hpos ω)
      simp [europeanCallPayoff, Payoff.eval, scenarioAt, hω, hK]
  · rw [price_contract, europeanPut, Contract.value_pay, hZ, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun ω ↦ ?_) (hD.const_mul K) ?_
    · exact mul_nonneg (hpos ω) (by simp [europeanPutPayoff, Payoff.eval, scenarioAt])
    · filter_upwards [hS] with ω hω
      rw [mul_comm K]
      refine mul_le_mul_of_nonneg_left ?_ (hpos ω)
      simp [europeanPutPayoff, Payoff.eval, scenarioAt, hω, hK]

/-- **Law invariance of the price.** A fixed-dated contract has the same price in two markets, on
two sample spaces, if what it reads has one law: the assets at its observations and the deflator at
its payment dates, under `Q` and under `Q'`. -/
theorem price_eq_of_map_observation_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    (M : Market ι Ω) (M' : Market ι Ω') {Q : Measure Ω} {Q' : Measure Ω'} (c : Contract ι)
    (hc : c.FixedDated)
    (h : Q.map (c.observation M.deflator M.asset) = Q'.map (c.observation M'.deflator M'.asset)) :
    M.price Q c = M'.price Q' c :=
  c.value_eq_of_map_observation_eq hc M.measurable_deflator M.measurable_asset
    M'.measurable_deflator M'.measurable_asset h

/-! ### The price at an intermediate date -/

/-- **The price of a contract at date `t`**, a random variable: the conditional expectation given
`𝓕 t` of the contract's cash flows deflated to `0`, divided by the deflator `N 0 / N t` to express
it at `t`. It is a price under the conditions that make `price` one (a pricing measure and
integrable deflated cash flows); the definition is total. -/
noncomputable def priceAt (M : Market ι Ω) (Q : Measure Ω) (t : ℝ≥0) (c : Contract ι) : Ω → ℝ :=
  fun ω ↦ Q[fun ω' ↦ c.pathPV (fun s ↦ M.deflator s ω') (scenarioAt M.asset ω') | M.𝓕 t] ω
    / M.deflator t ω

/-- A conditional contract price is observable at the pricing date. -/
lemma measurable_priceAt (M : Market ι Ω) (Q : Measure Ω) (t : ℝ≥0) (c : Contract ι) :
    Measurable[M.𝓕 t] (M.priceAt Q t c) :=
  stronglyMeasurable_condExp.measurable.div (M.stronglyMeasurable_deflator t).measurable

/-- Deflating a date-`t` contract value recovers the conditional expectation
of its deflated cash flows, pointwise for the chosen version. -/
theorem deflator_mul_priceAt (M : Market ι Ω) (Q : Measure Ω) (t : ℝ≥0)
    (c : Contract ι) (ω : Ω) :
    M.deflator t ω * M.priceAt Q t c ω =
      Q[fun ω' ↦ c.pathPV (fun s ↦ M.deflator s ω') (scenarioAt M.asset ω') | M.𝓕 t] ω := by
  rw [priceAt]
  field_simp [(M.deflator_pos t ω).ne']

/-- **The deflated price at `t` averages to the price**:
`𝔼_Q[(N 0 / N t) · price_t c] = price c`, by the tower property (`integral_condExp`). -/
theorem integral_deflator_mul_priceAt (M : Market ι Ω) (Q : Measure Ω) [IsFiniteMeasure Q]
    (t : ℝ≥0) (c : Contract ι) :
    ∫ ω, M.deflator t ω * M.priceAt Q t c ω ∂Q = M.price Q c := by
  simp_rw [M.deflator_mul_priceAt]
  exact integral_condExp (M.𝓕.le t)

/-! ### Change of numéraire -/

/-- The market `M` with its numéraire replaced by a strictly positive adapted process `N`. -/
def withNumeraire (M : Market ι Ω) (N : ℝ≥0 → Ω → ℝ) (hN : ∀ t ω, 0 < N t ω)
    (hNa : StronglyAdapted M.𝓕 N) : Market ι Ω :=
  { M with numeraire := N, numeraire_pos := hN, numeraire_adapted := hNa }

/-- **A traded asset as numéraire**: the market in which the asset `i₀`, of strictly positive
price, is the numéraire, and the old numéraire is traded in its place. -/
def exchangeNumeraire [DecidableEq ι] (M : Market ι Ω) (i₀ : ι) (h₀ : ∀ t ω, 0 < M.asset i₀ t ω) :
    Market ι Ω :=
  { M.withNumeraire (M.asset i₀) h₀ (M.asset_adapted i₀) with
    asset := Function.update M.asset i₀ M.numeraire
    asset_adapted := fun i ↦ by
      rcases eq_or_ne i i₀ with h | h
      · rw [h, Function.update_self]
        exact M.numeraire_adapted
      · rw [Function.update_of_ne h]
        exact M.asset_adapted i }

/-- **The price is invariant under the change of numéraire.** Replace the numéraire `B` of `M` by
a strictly positive adapted `N`, with deterministic initial values `B 0 = b₀` and `N 0 = n₀`. The
new market prices a payment at `T` under the numéraire measure `Q^N`, of density
`(N_T b₀)/(n₀ B_T)` with respect to `Q`, as `M` prices it under `Q`: this is `changeOfNumeraire`,
`n₀ 𝔼^{Q^N}[X / N_T] = b₀ 𝔼^Q[X / B_T]`, and it needs no integrability. -/
theorem price_pay_withNumeraire [Nonempty Ω] (M : Market ι Ω) (Q : Measure Ω)
    {N : ℝ≥0 → Ω → ℝ} (hN : ∀ t ω, 0 < N t ω) (hNa : StronglyAdapted M.𝓕 N) {b₀ n₀ : ℝ}
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hN₀ : ∀ ω, N 0 ω = n₀) (T : ℝ≥0) (a : Payoff ι) :
    (M.withNumeraire N hN hNa).price (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) (.pay T a)
      = M.price Q (.pay T a) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hb₀ : 0 < b₀ := hB₀ ω₀ ▸ M.numeraire_pos 0 ω₀
  have hn₀ : 0 < n₀ := hN₀ ω₀ ▸ hN 0 ω₀
  calc (M.withNumeraire N hN hNa).price (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) (.pay T a)
      = n₀ * ∫ ω, a.eval (scenarioAt M.asset ω) / N T ω
          ∂(numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) := by
        rw [price_contract, Contract.value_pay, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [deflator, withNumeraire, hN₀]
        ring
    _ = b₀ * ∫ ω, a.eval (scenarioAt M.asset ω) / M.numeraire T ω ∂Q :=
        changeOfNumeraire _ ((hNa T).mono (M.𝓕.le T)).measurable (M.measurable_numeraire T)
          (hN T) (M.numeraire_pos T) hb₀.le hn₀
    _ = M.price Q (.pay T a) := by
        rw [price_contract, Contract.value_pay, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [deflator, hB₀]
        ring

/-! ### Change of numéraire by a martingale: the new market's pricing measure

A positive adapted `N` whose ratio `N / B` to the numéraire `B` of `M` is a `Q`-martingale up to
`T`, such as a traded asset under a pricing measure, is a numéraire of the same market: the
measure `Q^N` of density `(N T · b₀) / (n₀ · B T)` prices the market with numéraire `N`, and a
payment at a date `t ≤ T` that is known at `t` has the same price in the two. -/

section Numeraire

variable {M : Market ι Ω} {T t : ℝ≥0} {Q : Measure Ω} {N : ℝ≥0 → Ω → ℝ} {b₀ n₀ : ℝ}

/-- **The density process of the numéraire measure** `(N t · b₀) / (n₀ · B t)`, frozen at `T`, is
a `Q`-martingale when `N / B` is one. -/
theorem martingale_numeraireDensity
    (hmart : Martingale (fun t ω ↦ N (min t T) ω / M.numeraire (min t T) ω) M.𝓕 Q) (b₀ n₀ : ℝ) :
    Martingale (fun t ω ↦ N (min t T) ω * b₀ / (n₀ * M.numeraire (min t T) ω)) M.𝓕 Q := by
  convert hmart.smul (b₀ / n₀) using 1
  funext t ω
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable [IsFiniteMeasure Q] (hN : ∀ t ω, 0 < N t ω) (hNa : StronglyAdapted M.𝓕 N)
  (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hN₀ : ∀ ω, N 0 ω = n₀)
  (hmart : Martingale (fun t ω ↦ N (min t T) ω / M.numeraire (min t T) ω) M.𝓕 Q)
include hN hB₀ hN₀ hmart

/-- On the information at `t ≤ T` the numéraire measures of the dates `t` and `T` agree. -/
theorem trim_numeraireMeasure (ht : t ≤ T) :
    (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀).trim (M.𝓕.le t) =
      (numeraireMeasure Q (M.numeraire t) (N t) b₀ n₀).trim (M.𝓕.le t) := by
  have hpos (s : ℝ≥0) (ω : Ω) : 0 ≤ N s ω * b₀ / (n₀ * M.numeraire s ω) :=
    div_nonneg (mul_nonneg (hN s ω).le (hB₀ ω ▸ M.numeraire_pos 0 ω).le)
      (mul_nonneg (hN₀ ω ▸ hN 0 ω).le (M.numeraire_pos s ω).le)
  have h := trim_withDensity_ofReal_of_martingale (martingale_numeraireDensity hmart b₀ n₀) ht
    (fun ω ↦ hpos _ ω) (fun ω ↦ hpos _ ω)
  simp only [min_self, min_eq_left ht] at h
  exact h

include hNa

/-- **A deflated quantity known at `t` is integrable in the two markets at once.** -/
theorem integrable_deflator_mul_withNumeraire_iff (ht : t ≤ T) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[M.𝓕 t] Y) :
    Integrable (fun ω ↦ (M.withNumeraire N hN hNa).deflator t ω * Y ω)
        (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀)
      ↔ Integrable (fun ω ↦ M.deflator t ω * Y ω) Q := by
  have htrim := trim_numeraireMeasure hN hB₀ hN₀ hmart ht
  have hf : StronglyMeasurable[M.𝓕 t]
      fun ω ↦ (M.withNumeraire N hN hNa).deflator t ω * Y ω :=
    ((M.withNumeraire N hN hNa).stronglyMeasurable_deflator t).mul hY
  have hZ : Measurable (numeraireDensity (M.numeraire t) (N t) b₀ n₀) :=
    ((((hNa t).mono (M.𝓕.le t)).measurable.mul_const _).div
      ((M.measurable_numeraire t).const_mul _)).ennreal_ofReal
  refine Iff.trans (b := Integrable (fun ω ↦ (M.withNumeraire N hN hNa).deflator t ω * Y ω)
    (numeraireMeasure Q (M.numeraire t) (N t) b₀ n₀))
    ⟨fun h ↦ integrable_of_integrable_trim (M.𝓕.le t) (htrim ▸ h.trim (M.𝓕.le t) hf),
      fun h ↦ integrable_of_integrable_trim (M.𝓕.le t) (htrim.symm ▸ h.trim (M.𝓕.le t) hf)⟩ ?_
  rw [numeraireMeasure, integrable_withDensity_iff hZ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun ω ↦ ?_)
  have hb : 0 < b₀ := hB₀ ω ▸ M.numeraire_pos 0 ω
  have hn : 0 < n₀ := hN₀ ω ▸ hN 0 ω
  have hBt := M.numeraire_pos t ω
  have hNt := hN t ω
  simp only [deflator, withNumeraire, numeraireDensity, hB₀, hN₀]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- **A deflated quantity known at `t` has the same mean in the two markets**, integrable or not. -/
theorem integral_deflator_mul_withNumeraire (ht : t ≤ T) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[M.𝓕 t] Y) :
    ∫ ω, (M.withNumeraire N hN hNa).deflator t ω * Y ω
        ∂(numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀)
      = ∫ ω, M.deflator t ω * Y ω ∂Q := by
  have hf : StronglyMeasurable[M.𝓕 t]
      fun ω ↦ (M.withNumeraire N hN hNa).deflator t ω * Y ω :=
    ((M.withNumeraire N hN hNa).stronglyMeasurable_deflator t).mul hY
  have hZ : Measurable (numeraireDensity (M.numeraire t) (N t) b₀ n₀) :=
    ((((hNa t).mono (M.𝓕.le t)).measurable.mul_const _).div
      ((M.measurable_numeraire t).const_mul _)).ennreal_ofReal
  rw [hf.integral_eq_of_trim_eq (trim_numeraireMeasure hN hB₀ hN₀ hmart ht), numeraireMeasure,
    integral_withDensity_eq_integral_toReal_smul hZ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hb : 0 < b₀ := hB₀ ω ▸ M.numeraire_pos 0 ω
  have hn : 0 < n₀ := hN₀ ω ▸ hN 0 ω
  have hBt := M.numeraire_pos t ω
  have hNt := hN t ω
  simp only [deflator, withNumeraire, numeraireDensity, hB₀, hN₀, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- **A payment known at its date `t ≤ T` has one price in the two markets**: no integrability is
needed, and a payment that reads an observation later than `t` is not covered (at `t = T` it is, by
`price_pay_withNumeraire`). -/
theorem price_pay_withNumeraire_of_le (ht : t ≤ T) (a : Payoff ι)
    (ha : ∀ p ∈ a.obsList, p.2 ≤ t) :
    (M.withNumeraire N hN hNa).price (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) (.pay t a)
      = M.price Q (.pay t a) := by
  rw [price_contract, price_contract, Contract.value_pay, Contract.value_pay]
  exact integral_deflator_mul_withNumeraire hN hNa hB₀ hN₀ hmart ht
    (a.measurable_eval_of_obsList_le M.asset (fun i s ↦ (M.asset_adapted i s).measurable)
      ha).stronglyMeasurable

end Numeraire

/-- **Numéraire invariance of the pricing measure.** If `Q` prices `M` up to `T`, `N` is positive
and adapted with deterministic initial value, and `N / B` is a `Q`-martingale up to `T`, then the
numéraire measure of density `(N T · b₀) / (n₀ · B T)` prices the market with numéraire `N`
up to `T`. -/
theorem IsPricingMeasure.withNumeraire {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) {N : ℝ≥0 → Ω → ℝ} (hN : ∀ t ω, 0 < N t ω)
    (hNa : StronglyAdapted M.𝓕 N) {b₀ n₀ : ℝ} (hB₀ : ∀ ω, M.numeraire 0 ω = b₀)
    (hN₀ : ∀ ω, N 0 ω = n₀)
    (hmart : Martingale (fun t ω ↦ N (min t T) ω / M.numeraire (min t T) ω) M.𝓕 Q) :
    (M.withNumeraire N hN hNa).IsPricingMeasure T
      (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) := by
  have := hQ.isProb
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hb : 0 < b₀ := hB₀ ω₀ ▸ M.numeraire_pos 0 ω₀
  have hn : 0 < n₀ := hN₀ ω₀ ▸ hN 0 ω₀
  have hint : Integrable (fun ω ↦ N T ω / M.numeraire T ω) Q := by
    simpa only [min_self] using hmart.integrable T
  have hmean : ∫ ω, N T ω / M.numeraire T ω ∂Q = n₀ / b₀ := by
    have h := hmart.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    simpa only [min_self, min_eq_left (zero_le (a := T)), hN₀, hB₀, setIntegral_univ,
      Measure.restrict_univ, integral_const, probReal_univ, one_smul] using h.symm
  have hequiv := numeraireMeasure_isEquivProbMeasure (Q := Q) (BT := M.numeraire T) (NT := N T)
    (hN T) (M.numeraire_pos T) hb hn hint hmean
  have := hequiv.isProb
  refine ⟨hequiv.isProb, (hequiv.ac.trim _).trans hQ.ac, hQ.ac'.trans (hequiv.ac'.trim _),
    fun i ↦ ?_⟩
  have hZT : Measurable fun ω ↦ N (min T T) ω * b₀ / (n₀ * M.numeraire (min T T) ω) := by
    simp only [min_self]
    exact (((hNa T).mono (M.𝓕.le T)).measurable.mul_const _).div
      ((M.measurable_numeraire T).const_mul _)
  have hZ0 : ∀ ω, 0 ≤ N (min T T) ω * b₀ / (n₀ * M.numeraire (min T T) ω) := fun ω ↦
    div_nonneg (mul_nonneg (hN _ ω).le hb.le) (mul_nonneg hn.le (M.numeraire_pos _ ω).le)
  have hZD : ∀ u ≤ T, (fun ω ↦ N (min u T) ω * b₀ / (n₀ * M.numeraire (min u T) ω)
      * (M.asset i u ω / N u ω)) =ᵐ[Q] fun ω ↦ b₀ / n₀ * M.deflated i (min u T) ω := by
    intro u hu
    refine .of_forall fun ω ↦ ?_
    have := (hN u ω).ne'
    have := (M.numeraire_pos u ω).ne'
    simp only [min_eq_left hu, deflated]
    field_simp
  have hmix : ∀ u ≤ T, Integrable (fun ω ↦ M.asset i u ω / N u ω
      * (N (min T T) ω * b₀ / (n₀ * M.numeraire (min T T) ω))) Q := by
    intro u hu
    have hY : StronglyMeasurable[M.𝓕 u] fun ω ↦ M.asset i u ω / n₀ :=
      ((M.asset_adapted i u).measurable.div_const _).stronglyMeasurable
    have hM : Integrable (fun ω ↦ M.deflator u ω * (M.asset i u ω / n₀)) Q := by
      have h := ((hQ.martingale i).integrable u).const_mul (b₀ / n₀)
      simp only [min_eq_left hu] at h
      refine h.congr (.of_forall fun ω ↦ ?_)
      simp only [deflator, deflated, hB₀]
      ring
    have hD : Integrable (fun ω ↦ M.asset i u ω / N u ω)
        (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) := by
      refine ((integrable_deflator_mul_withNumeraire_iff hN hNa hB₀ hN₀ hmart hu hY).2
        hM).congr (.of_forall fun ω ↦ ?_)
      have := (hN u ω).ne'
      simp only [deflator, Market.withNumeraire, hN₀]
      field_simp
    have hd : Measurable fun ω ↦ ENNReal.ofReal (N T ω * b₀ / (n₀ * M.numeraire T ω)) :=
      ((((hNa T).mono (M.𝓕.le T)).measurable.mul_const _).div
        ((M.measurable_numeraire T).const_mul _)).ennreal_ofReal
    refine ((integrable_withDensity_iff hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1
      hD).congr (.of_forall fun ω ↦ ?_)
    have := (hN T ω).le
    have := (M.numeraire_pos T ω).le
    simp only [min_self]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have h := martingale_min_withDensity_of_ae_martingale (P := Q)
    (Z := fun t ω ↦ N (min t T) ω * b₀ / (n₀ * M.numeraire (min t T) ω))
    (D := fun u ω ↦ M.asset i u ω / N u ω)
    (M := fun t ω ↦ b₀ / n₀ * M.deflated i (min t T) ω) T hZT hZ0
    (fun u ↦ ((M.asset_adapted i u).measurable.div (hNa u).measurable).stronglyMeasurable)
    (martingale_numeraireDensity hmart b₀ n₀) ((hQ.martingale i).smul (b₀ / n₀)) hZD hmix
  simp only [min_self] at h
  exact h

/-! ### Finite sample spaces: state prices -/

/-- The state price of `ω` for a payment at `t`: the deflator at `t` times the `Q`-mass of `ω`. -/
noncomputable def statePrice (M : Market ι Ω) (Q : Measure Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.deflator t ω * Q.real {ω}

theorem statePrice_nonneg (M : Market ι Ω) (Q : Measure Ω) (t : ℝ≥0) (ω : Ω) :
    0 ≤ M.statePrice Q t ω :=
  mul_nonneg (M.deflator_pos t ω).le measureReal_nonneg

/-- **On a finite sample space, the price of a payment is state-price pricing**: the payment at
`t` of a payoff `a` is worth `∑ ω, q ω · a(ω)` with the state prices `q ω = (N 0 / N t)(ω) Q {ω}`,
for every finite measure `Q`. -/
theorem price_pay_eq_statePricePricing [Fintype Ω] [MeasurableSingletonClass Ω]
    (M : Market ι Ω) (Q : Measure Ω) [IsFiniteMeasure Q] (t : ℝ≥0) (a : Payoff ι) :
    M.price Q (.pay t a)
      = statePricePricing Finset.univ (M.statePrice Q t) fun ω ↦ a.eval (scenarioAt M.asset ω) := by
  rw [price_contract, Contract.value_pay, integral_fintype Integrable.of_finite, statePricePricing]
  exact Finset.sum_congr rfl fun ω _ ↦ by simp only [statePrice, smul_eq_mul]; ring

end Market

end MathFinLib
