/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.BondPrice
public import MathFinLib.Models.Rates.DeterministicCurve
public import MathFinLib.Models.Rates.Immunization
public import MathFinLib.Models.Rates.ConvexityImmunization
public import MathFinLib.Models.Rates.ConvexitySensitivity
public import MathFinLib.Models.Rates.MacaulayModified
public import MathFinLib.Models.Rates.KeyRateDuration

/-!
# The deterministic-rates bond market

The simplest term-structure model as a `Market`: a deterministic bank account `N`
(`N t = e^{rt}` for a flat rate) as numéraire, and zero-coupon bonds `P(t, τᵢ) = N t / N τᵢ` as
the traded assets (`deterministicMarket`). After its maturity a bond is worth what its proceeds
earn in the bank account, so the formula holds at every date and the bond is a self-financing
position. Nothing is random, so every probability measure is a pricing measure
(`isPricingMeasure_deterministicMarket`): the deflated bond `P(t, τᵢ) / N t = 1 / N τᵢ` is
constant.

In any market with a deterministic numéraire a schedule of fixed cash flows is worth its flows
discounted by `N 0 / N` (`price_fixedFlows_deterministicMarket`), and the price of a unit payment
at `τᵢ` is the bond's price (`price_pay_deterministicMarket`). The first-order immunization and
the key-rate durations of `Models/Rates/` differentiate such a flat-rate value, and the value
of a zero-coupon portfolio is the price of its schedule when the numéraire is `e^{rt}`, and the
price of a coupon bond at an annually compounded yield `y` is the price of its schedule when the
numéraire is `(1 + y)^⌊t⌋` (`bondPortfolioValue_eq_price`).

The library's canonical bond price is `Contracts.bondPrice` (`P(t, T) = 𝔼_Q[D T ∣ 𝓕 t] / D t`,
`Pricing/BondPrice.lean`), and three deterministic bond formulas are tied to it. The flat-rate bond
`zcbPrice r t T` is `P(t, T)` at the curve `D s = e^{−rs}` (`bondPrice_exp_eq_zcbPrice`), and
it is the
market's price at `t` of one unit paid at `T` whenever the numéraire is `e^{rt}`
(`priceAt_pay_eq_zcbPrice`). The key-rate price is `∑ cᵢ P(0, tᵢ)` with one curve per cash flow,
and the
coupon bond at an annually compounded yield is its flat case
(`bondPriceKeyRate_eq_sum_bondPrice`, `bondPriceDisc_eq_sum_bondPrice`).

The stochastic short-rate models (`Models/Rates/ShortRate.lean`) price the same schedules through
their zero curve; that their bonds are martingales after deflation by the bank account is not
proved here.

## Main definitions

* `MathFinLib.Rates.deterministicMarket`: the market of a deterministic numéraire with zero-coupon
  bonds of given maturities.
* `MathFinLib.Rates.keyRateNumeraire`: the deterministic numéraire of a key-rate curve, built from
  its nodes (`keyRateNode`), with `keyRateNumeraire_tenor` and `keyRateNumeraire_zero` evaluating
  it.

## Main results

* `MathFinLib.Rates.isPricingMeasure_deterministicMarket`: every probability measure prices the
  deterministic bond market, at every horizon.
* `MathFinLib.Rates.price_pay_deterministicMarket`: the price of a unit payment at `τᵢ` is the
  bond's market price `N 0 / N τᵢ`.
* `MathFinLib.Rates.price_fixedFlows_deterministicMarket`: a schedule of fixed cash flows is worth
  its flows discounted by the numéraire.
* `MathFinLib.Rates.bondPortfolioValue_eq_price_exp`, `bondPriceDisc_eq_price`: the flat-rate
  value of
  a zero-coupon portfolio (numéraire `e^{rt}`) and the annually compounded price of a coupon bond
  (numéraire `(1 + y)^⌊t⌋`) are market prices.
* `MathFinLib.Rates.bondPortfolioValue_eq_price`: the two in one conjunction.
* `MathFinLib.Rates.bondPrice_exp_eq_zcbPrice`, `MathFinLib.Rates.priceAt_pay_eq_zcbPrice`: at the
  discount curve
  `e^{−rs}` the bond price `P(t, T)` is `zcbPrice r t T`, and so is the market price at `t` of
  one unit
  paid at `T` when the numéraire is `e^{rt}`.
* `MathFinLib.Rates.bondPriceKeyRate_eq_sum_bondPrice`,
  `MathFinLib.Rates.bondPriceDisc_eq_sum_bondPrice`:
  the key-rate price is `∑ cᵢ P(0, tᵢ)`, each cash flow at its own curve `(1 + kᵢ)^{−⌊u⌋}`, and the
  coupon bond at a yield is the flat case.
* `MathFinLib.Rates.bondPriceKeyRate_eq_price_deterministicMarket`: for distinct tenors the key-rate
  price is the price of the schedule in the deterministic bond market of one discount curve.
* `MathFinLib.Rates.TenorGrid.price_eq_price_deterministicMarket`: the same for the price on a tenor
  grid, whose key-rate durations sum to the effective duration
  (`TenorGrid.sum_keyRateDuration_eq_effectiveDuration`).
* `MathFinLib.Rates.price_surplus_eq`: in a family of markets with numéraires `e^{rt}`, the
  difference of the market prices of two zero-coupon schedules is, as a function of the rate, the
  difference of their flat-rate values.
* `MathFinLib.Rates.price_immunization_first_order`, `MathFinLib.Rates.price_surplus_isLocalMin`:
  first-order immunization and Redington's local minimum, stated for the market prices of the
  asset and liability schedules in those markets.
* `MathFinLib.Rates.exists_yieldFamily`: a family of markets with numéraires `(1 + y)^⌊t⌋` for the
  yields `y > -1`.
* `MathFinLib.Rates.sum_deriv_keyRate_eq_deriv_price`: the key-rate partials of a coupon bond sum to
  the derivative in `y` of the market price of its cash flows, in such a family.
* `MathFinLib.Rates.hasDerivAt_price_yield`, `MathFinLib.Rates.hasDerivAt_deriv_price_yield`: in
  the same markets the market price of the cash flows has derivative `−ModNum(y)` (duration) and
  second derivative `ConvNum(y)` (convexity) in the yield, through
  `price_family_eventuallyEq_bondPriceDisc`.
* `MathFinLib.Rates.hasDerivAt_price_yield_macaulay`: the same derivative is
  `−(D_mac/(1+y))·P`, with Macaulay's duration `D_mac`.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  Section 1.5
* [Fabozzi, *Fixed Income Mathematics*][FabozziFIM], Ch 5
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 4
* [Redington (1952)][Redington1952]

## Tags

term structure, zero-coupon bond, bank account, pricing measure, deterministic interest rates,
bond immunization, MSC 91G30, JEL E43, JEL G12
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal Topology

namespace MathFinLib.Rates

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **The deterministic-rates bond market**: the physical measure `P`, the trivial filtration,
the deterministic numéraire `N` (the bank account), and for each `i` the zero-coupon bond of
maturity `τ i`, worth `N t / N (τ i)` at `t`. -/
noncomputable def deterministicMarket (P : Measure Ω) (N : ℝ≥0 → ℝ) (hN : ∀ t, 0 < N t)
    (τ : ι → ℝ≥0) : Market ι Ω where
  P := P
  𝓕 := Filtration.const ℝ≥0 ⊥ bot_le
  asset i t _ := N t / N (τ i)
  numeraire t _ := N t
  numeraire_pos t _ := hN t
  asset_adapted _ _ := stronglyMeasurable_const
  numeraire_adapted _ := stronglyMeasurable_const

/-- **Every probability measure prices the deterministic bond market.** The deflated bond
`(N t / N τᵢ) / N t = 1 / N τᵢ` is constant in time and in the outcome, hence a martingale. -/
theorem isPricingMeasure_deterministicMarket (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ≥0 → ℝ) (hN : ∀ t, 0 < N t) (τ : ι → ℝ≥0) (T : ℝ≥0) :
    (deterministicMarket P N hN τ).IsPricingMeasure T P :=
  ⟨inferInstance, Measure.AbsolutelyContinuous.refl _, Measure.AbsolutelyContinuous.refl _,
    fun i ↦ by
      have h : (fun t (ω : Ω) ↦ (deterministicMarket P N hN τ).deflated i (min t T) ω)
          = fun _ _ ↦ 1 / N (τ i) := by
        funext t ω
        have := (hN (min t T)).ne'
        simp only [Market.deflated, deterministicMarket]
        field_simp
      rw [h]
      exact martingale_const _ _ _⟩

/-- **The price of a unit payment at `τᵢ` is the bond's price.** In the deterministic bond market
the unit payment at `τ i` is worth the bond's price `N 0 / N (τ i)` today, under any probability
measure. -/
theorem price_pay_deterministicMarket (P : Measure Ω) (N : ℝ≥0 → ℝ) (hN : ∀ t, 0 < N t)
    (τ : ι → ℝ≥0) (Q : Measure Ω) [IsProbabilityMeasure Q] (i : ι) (ω : Ω) :
    (deterministicMarket P N hN τ).price Q (.pay (τ i) (.const 1))
      = (deterministicMarket P N hN τ).asset i 0 ω := by
  rw [Market.price_contract, Contract.value_pay]
  simp [Payoff.eval, Market.deflator, deterministicMarket]

/-- **A schedule of fixed cash flows is worth its flows discounted by the numéraire**: in the
deterministic bond market, `∑ cᵢ N 0 / N (tᵢ)`, under any probability measure. -/
theorem price_fixedFlows_deterministicMarket (P : Measure Ω) (N : ℝ≥0 → ℝ)
    (hN : ∀ t, 0 < N t) (τ : ι → ℝ≥0) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (deterministicMarket P N hN τ).price Q (fixedFlows t c n)
      = ∑ i ∈ Finset.range n, N 0 / N (t i) * c i :=
  value_fixedFlows_deterministic (fun s ↦ N 0 / N s) _ t c n

/-- **The flat-rate value of a bond portfolio is a market price.** In any market with the money
market `e^{rt}` as numéraire, under any probability measure `Q`, the portfolio of zero-coupon
bonds of face `w i` and maturity `T i ≥ 0` (`bondPortfolioValue` at time `0`) is the price of the
schedule `fixedFlows`. -/
theorem bondPortfolioValue_eq_price_exp (Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ)
    (w T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i) (M : Market ι Ω) (r : ℝ)
    (hM : M.IsMoneyMarket r) :
    MathFinLib.bondPortfolioValue (Finset.range n) w T 0 r =
      M.price Q (fixedFlows (fun i ↦ (T i).toNNReal) w n) := by
  have hD : M.deflator = fun (s : ℝ≥0) _ ↦ Real.exp (-(r * s)) := by
    funext s ω
    simp only [Market.deflator_of_numeraire_exp hM, neg_mul]
  rw [Market.price_contract, hD, value_fixedFlows_deterministic, MathFinLib.bondPortfolioValue]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.coe_toNNReal _ (hT i), sub_zero]
  ring

/-- **The annually compounded price of a coupon bond is a market price.** In any market with the
numéraire `(1 + y)^⌊t⌋`, under any probability measure `Q`, the coupon bond at the annually
compounded yield `y` (`bondPriceDisc`) is the price of its cash flows. -/
theorem bondPriceDisc_eq_price (Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ)
    (w : ℕ → ℝ) (M : Market ι Ω) (y : ℝ) (t : ℕ → ℕ)
    (hM : ∀ s ω, M.numeraire s ω = (1 + y) ^ ⌊s⌋₊) :
    MathFinLib.bondPriceDisc (Finset.range n) t w y =
      M.price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) w n) := by
  have hD : M.deflator = fun (s : ℝ≥0) _ ↦ ((1 + y) ^ ⌊s⌋₊)⁻¹ := by
    funext s ω
    simp only [Market.deflator_of_numeraire hM, Nat.floor_zero, pow_zero, one_div]
  rw [Market.price_contract, hD, value_fixedFlows_deterministic, MathFinLib.bondPriceDisc_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.floor_natCast]
  ring

/-- **The flat-rate value of a bond portfolio and the discrete price of a coupon bond are market
prices** (`bondPortfolioValue_eq_price_exp`, `bondPriceDisc_eq_price`): the two facts in one
statement, one per numéraire, `e^{rt}` and `(1 + y)^⌊t⌋`. -/
theorem bondPortfolioValue_eq_price (Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ)
    (w T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i) :
    (∀ (M : Market ι Ω) (r : ℝ), M.IsMoneyMarket r →
      MathFinLib.bondPortfolioValue (Finset.range n) w T 0 r =
        M.price Q (fixedFlows (fun i ↦ (T i).toNNReal) w n)) ∧
    (∀ (M : Market ι Ω) (y : ℝ) (t : ℕ → ℕ),
      (∀ s ω, M.numeraire s ω = (1 + y) ^ ⌊s⌋₊) →
      MathFinLib.bondPriceDisc (Finset.range n) t w y =
        M.price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) w n)) :=
  ⟨fun M r hM ↦ bondPortfolioValue_eq_price_exp Q n w T hT M r hM,
    fun M y t hM ↦ bondPriceDisc_eq_price Q n w M y t hM⟩

/-! ### The deterministic bond formulas and the bond price

`zcbPrice` is the bond price `Contracts.bondPrice` at the curve `e^{−rs}`; `bondPriceKeyRate` and
`bondPriceDisc` are sums of cash flows times it (`bondPrice_deterministic`). -/

/-- **Under a constant short rate the bond price is `zcbPrice`**: at the money-market discount
factor
`D s = e^{−rs}`, under any finite measure and any information, the price at `t` of one unit paid
at `T` is `zcbPrice r t T = e^{−r(T−t)}`, on either side of maturity. -/
theorem bondPrice_exp_eq_zcbPrice (Q : Measure Ω) [IsFiniteMeasure Q] (𝓕 : Filtration ℝ≥0 mΩ)
    (r : ℝ) (t T : ℝ≥0) :
    bondPrice Q 𝓕 (fun s _ ↦ Real.exp (-(r * s))) t T = fun _ ↦ MathFinLib.zcbPrice r t T := by
  rw [bondPrice_deterministic]
  funext ω
  rw [MathFinLib.zcbPrice_eq_formula, constantRateFactor, ← Real.exp_sub]
  congr 1
  ring

/-- **`zcbPrice` is the market price of the zero-coupon bond**: in any market whose numéraire is
the
money market `e^{rt}`, under any finite measure, the price at `t` of one unit paid at `T` is
`zcbPrice r t T` (`Market.priceAt_pay_one_of_numeraire`). -/
theorem priceAt_pay_eq_zcbPrice (M : Market ι Ω) (Q : Measure Ω) [IsFiniteMeasure Q] {r : ℝ}
    (hN : M.IsMoneyMarket r) (t T : ℝ≥0) :
    M.priceAt Q t (zeroCouponBond T) = fun _ ↦ MathFinLib.zcbPrice r t T := by
  rw [Market.priceAt_pay_one_of_numeraire (f := fun s ↦ Real.exp (r * s)) hN.numeraire_eq]
  funext ω
  rw [MathFinLib.zcbPrice_eq_formula, constantRateFactor, ← Real.exp_sub]
  congr 1
  ring

/-- **The key-rate price is a sum of bond prices, one curve per cash flow**: the key-rate price
`bondPriceKeyRate` of the cash flows `c i` at the integer dates `t i` is `∑ c i · P(0, t i)`, where
`P` is the bond price at the cash flow's own curve `D u = (1 + k i)^{−⌊u⌋}`, under any finite
measure and any information. The identity holds for every `k`; the curve is a discount curve, so
that `P(0, t i)` is a bond price, when `k i > −1`. -/
theorem bondPriceKeyRate_eq_sum_bondPrice {κ : Type*} (Q : Measure Ω) [IsFiniteMeasure Q]
    (𝓕 : Filtration ℝ≥0 mΩ) (s : Finset κ) (t : κ → ℕ) (c k : κ → ℝ) (ω : Ω) :
    MathFinLib.bondPriceKeyRate s t c k =
      ∑ i ∈ s, c i * bondPrice Q 𝓕 (fun u _ ↦ ((1 + k i) ^ ⌊u⌋₊)⁻¹) 0 (t i) ω := by
  simp [bondPrice_deterministic, MathFinLib.bondPriceKeyRate_eq_sum, div_eq_mul_inv]

/-- The index of the key-rate node at the tenor `u` among the first `n` cash flows
`t 0, …, t (n-1)`:
the cash flow `i < n` with `t i = u`, when there is one (`keyRateNode_spec`; junk otherwise). -/
noncomputable def keyRateNode (n : ℕ) (t : ℕ → ℕ) (u : ℝ≥0) : ℕ :=
  Function.invFunOn (fun i ↦ ((t i : ℕ) : ℝ≥0)) (Finset.range n) u

theorem keyRateNode_spec {n : ℕ} {t : ℕ → ℕ} {u : ℝ≥0} (h : ∃ i < n, ((t i : ℕ) : ℝ≥0) = u) :
    keyRateNode n t u < n ∧ ((t (keyRateNode n t u) : ℕ) : ℝ≥0) = u := by
  obtain ⟨i, hi, hiu⟩ := h
  have h := Function.invFunOn_pos (f := fun i ↦ ((t i : ℕ) : ℝ≥0))
    (s := ((Finset.range n : Finset ℕ) : Set ℕ)) (b := u)
    ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), hiu⟩
  exact ⟨Finset.mem_range.1 (Finset.mem_coe.1 h.1), h.2⟩

open scoped Classical in
/-- **The deterministic numéraire of a key-rate curve**, built from its nodes: at the tenor `t i`
of the node `i < n` it is `(1 + k i)^{t i}`, the growth of one unit at the node's own rate, and
`1` at every other date. -/
noncomputable def keyRateNumeraire (n : ℕ) (t : ℕ → ℕ) (k : ℕ → ℝ) (u : ℝ≥0) : ℝ :=
  if ∃ i < n, ((t i : ℕ) : ℝ≥0) = u then (1 + k (keyRateNode n t u)) ^ t (keyRateNode n t u)
  else 1

/-- At a tenor that is not a node the key-rate numéraire is `1`. -/
theorem keyRateNumeraire_of_not_node {n : ℕ} {t : ℕ → ℕ} (k : ℕ → ℝ) {u : ℝ≥0}
    (h : ¬∃ i < n, ((t i : ℕ) : ℝ≥0) = u) : keyRateNumeraire n t k u = 1 :=
  ite_eq_right h

/-- At the tenor of a node, for distinct tenors, the key-rate numéraire is the growth of one unit at
the node's rate: `(1 + k i)^{t i}`. -/
theorem keyRateNumeraire_tenor {n : ℕ} {t : ℕ → ℕ} (k : ℕ → ℝ) (hinj : Set.InjOn t (Finset.range n))
    {i : ℕ} (hi : i < n) : keyRateNumeraire n t k ((t i : ℕ) : ℝ≥0) = (1 + k i) ^ t i := by
  have h : ∃ j < n, ((t j : ℕ) : ℝ≥0) = ((t i : ℕ) : ℝ≥0) := ⟨i, hi, rfl⟩
  have hn : keyRateNode n t ((t i : ℕ) : ℝ≥0) = i :=
    hinj (by simpa using (keyRateNode_spec h).1) (by simpa using hi)
      (Nat.cast_injective (keyRateNode_spec h).2)
  rw [keyRateNumeraire, ite_eq_left h, hn]

/-- The key-rate numéraire is positive when every node rate has `1 + k i > 0`. -/
theorem keyRateNumeraire_pos {n : ℕ} {t : ℕ → ℕ} {k : ℕ → ℝ} (hk : ∀ i < n, 0 < 1 + k i)
    (u : ℝ≥0) : 0 < keyRateNumeraire n t k u := by
  by_cases h : ∃ i < n, ((t i : ℕ) : ℝ≥0) = u
  · rw [keyRateNumeraire, ite_eq_left h]
    exact pow_pos (hk _ (keyRateNode_spec h).1) _
  · rw [keyRateNumeraire_of_not_node k h]
    exact one_pos

/-- The key-rate numéraire starts at `1`. -/
theorem keyRateNumeraire_zero (n : ℕ) (t : ℕ → ℕ) (k : ℕ → ℝ) : keyRateNumeraire n t k 0 = 1 := by
  by_cases h : ∃ i < n, ((t i : ℕ) : ℝ≥0) = 0
  · rw [keyRateNumeraire, ite_eq_left h, Nat.cast_eq_zero.1 (keyRateNode_spec h).2, pow_zero]
  · exact keyRateNumeraire_of_not_node k h

/-- **The key-rate price is a market price on one discount curve.** If the tenors `t i`, `i < n`,
are distinct (`Set.InjOn t`) and each node rate has `1 + k i > 0`, there is a single deterministic
numéraire `N` with `N 0 = 1` and `N (t i) = (1 + k i)^{t i}` (`keyRateNumeraire`), and the key-rate
price `bondPriceKeyRate` of the cash flows `c i` is the price of their schedule in the
deterministic bond market of `N`, under any probability measure. Distinct tenors are what let one
curve carry every node: a repeated tenor with two different rates has no single discount factor. -/
theorem bondPriceKeyRate_eq_price_deterministicMarket (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (τ : ι → ℝ≥0) (n : ℕ) (t : ℕ → ℕ) (c k : ℕ → ℝ) (hk : ∀ i < n, 0 < 1 + k i)
    (hinj : Set.InjOn t (Finset.range n)) :
    ∃ (N : ℝ≥0 → ℝ) (hN : ∀ s, 0 < N s), N 0 = 1 ∧
      MathFinLib.bondPriceKeyRate (Finset.range n) t c k =
        (deterministicMarket P N hN τ).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n) := by
  refine ⟨keyRateNumeraire n t k, keyRateNumeraire_pos hk, keyRateNumeraire_zero n t k, ?_⟩
  rw [price_fixedFlows_deterministicMarket, MathFinLib.bondPriceKeyRate_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [keyRateNumeraire_zero, keyRateNumeraire_tenor k hinj (Finset.mem_range.1 hi)]
  ring

/-- **The grid price is a market price on one discount curve.** For a tenor grid `G`, node rates
`k` and distinct cash-flow tenors with `1 + r > 0` at the interpolated rates, the price
`G.price` of the cash flows is their price in the deterministic bond market of one numéraire `N`
(`bondPriceKeyRate_eq_price_deterministicMarket`), under any probability measure. -/
theorem TenorGrid.price_eq_price_deterministicMarket {κ : Type*} [Fintype κ] (G : TenorGrid κ)
    (P Q : Measure Ω) [IsProbabilityMeasure Q] (τ : ι → ℝ≥0) (n : ℕ) (t : ℕ → ℕ) (c : ℕ → ℝ)
    (k : κ → ℝ) (hk : ∀ i < n, 0 < 1 + G.rate k (t i)) (hinj : Set.InjOn t (Finset.range n)) :
    ∃ (N : ℝ≥0 → ℝ) (hN : ∀ s, 0 < N s), N 0 = 1 ∧
      G.price (Finset.range n) t c k =
        (deterministicMarket P N hN τ).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n) :=
  bondPriceKeyRate_eq_price_deterministicMarket P Q τ n t c (fun i ↦ G.rate k (t i)) hk hinj

/-- **A coupon bond is a sum of its zero-coupon bond prices**: at the annually compounded yield
`y`, the price `bondPriceDisc` of the cash flows `c i` at the integer dates `t i` is
`∑ c i · P(0, t i)` at the curve `D u = (1 + y)^{−⌊u⌋}`, the key-rate identity at the flat curve
(`bondPriceKeyRate_const`). It holds for every `y`; the curve is a discount curve, so that
`P(0, t i)` is a bond price, when `y > −1`. -/
theorem bondPriceDisc_eq_sum_bondPrice {κ : Type*} (Q : Measure Ω) [IsFiniteMeasure Q]
    (𝓕 : Filtration ℝ≥0 mΩ) (s : Finset κ) (t : κ → ℕ) (c : κ → ℝ) (y : ℝ) (ω : Ω) :
    MathFinLib.bondPriceDisc s t c y =
      ∑ i ∈ s, c i * bondPrice Q 𝓕 (fun u _ ↦ ((1 + y) ^ ⌊u⌋₊)⁻¹) 0 (t i) ω :=
  bondPriceKeyRate_eq_sum_bondPrice Q 𝓕 s t c (fun _ ↦ y) ω

/-- **The price surplus is the flat-rate surplus.** In markets `M r` with the money market `e^{rt}`
as numéraire, under any probability measure `Q`, the difference of the market prices of two
zero-coupon schedules (faces `wA`, `wL`, maturities `TA`, `TL ≥ 0`) is, as a function of the rate,
the difference of the portfolios' flat-rate values (`bondPortfolioValue_eq_price_exp`). -/
theorem price_surplus_eq (Q : Measure Ω) [IsProbabilityMeasure Q] (n m : ℕ)
    (wA TA wL TL : ℕ → ℝ) (hTA : ∀ i, 0 ≤ TA i) (hTL : ∀ i, 0 ≤ TL i)
    (M : ℝ → Market ι Ω) (hM : ∀ r, (M r).IsMoneyMarket r) :
    (fun r' ↦ (M r').price Q (fixedFlows (fun i ↦ (TA i).toNNReal) wA n) -
        (M r').price Q (fixedFlows (fun i ↦ (TL i).toNNReal) wL m)) =
      fun r' ↦ MathFinLib.bondPortfolioValue (Finset.range n) wA TA 0 r' -
        MathFinLib.bondPortfolioValue (Finset.range m) wL TL 0 r' :=
  funext fun r' ↦ by
    rw [bondPortfolioValue_eq_price_exp Q n wA TA hTA (M r') r' (hM r'),
      bondPortfolioValue_eq_price_exp Q m wL TL hTL (M r') r' (hM r')]

/-- **First-order immunization, for market prices.** Let `M r` be markets with the money market
`e^{rt}` as numéraire, and let two zero-coupon portfolios (faces `wA`, `wL`, maturities `TA`,
`TL ≥ 0`) have equal duration-weighted values at the rate `r`. Then the derivative in `r` of the
difference of the market prices of their cash-flow schedules is zero at `r`
(`bondPortfolio_immunization_first_order`, through `price_surplus_eq`). -/
theorem price_immunization_first_order (Q : Measure Ω) [IsProbabilityMeasure Q] (n m : ℕ)
    (wA TA wL TL : ℕ → ℝ) (hTA : ∀ i, 0 ≤ TA i) (hTL : ∀ i, 0 ≤ TL i)
    (M : ℝ → Market ι Ω) (hM : ∀ r, (M r).IsMoneyMarket r) (r : ℝ)
    (h_match : MathFinLib.bondPortfolioDur (Finset.range n) wA TA 0 r =
      MathFinLib.bondPortfolioDur (Finset.range m) wL TL 0 r) :
    HasDerivAt (fun r' ↦ (M r').price Q (fixedFlows (fun i ↦ (TA i).toNNReal) wA n) -
        (M r').price Q (fixedFlows (fun i ↦ (TL i).toNNReal) wL m)) 0 r := by
  rw [price_surplus_eq Q n m wA TA wL TL hTA hTL M hM]
  exact MathFinLib.bondPortfolio_immunization_first_order _ _ _ _ _ _ 0 r h_match

/-- **Redington's immunization, for market prices.** Let `M r` be markets with the money market
`e^{rt}` as numéraire, and let two zero-coupon portfolios (faces `wA`, `wL`, maturities `TA`,
`TL ≥ 0`) have equal duration-weighted values at the rate `r`, the asset's convexity-weighted value
strictly above the liability's. Then the difference of the market prices of their cash-flow
schedules has a local minimum at `r` (`bondPortfolio_surplus_isLocalMin`, through
`price_surplus_eq`). -/
theorem price_surplus_isLocalMin (Q : Measure Ω) [IsProbabilityMeasure Q] (n m : ℕ)
    (wA TA wL TL : ℕ → ℝ) (hTA : ∀ i, 0 ≤ TA i) (hTL : ∀ i, 0 ≤ TL i)
    (M : ℝ → Market ι Ω) (hM : ∀ r, (M r).IsMoneyMarket r) (r : ℝ)
    (h_match : MathFinLib.bondPortfolioDur (Finset.range n) wA TA 0 r =
      MathFinLib.bondPortfolioDur (Finset.range m) wL TL 0 r)
    (h_conv : MathFinLib.bondPortfolioConv (Finset.range m) wL TL 0 r <
      MathFinLib.bondPortfolioConv (Finset.range n) wA TA 0 r) :
    IsLocalMin (fun r' ↦ (M r').price Q (fixedFlows (fun i ↦ (TA i).toNNReal) wA n) -
        (M r').price Q (fixedFlows (fun i ↦ (TL i).toNNReal) wL m)) r := by
  rw [price_surplus_eq Q n m wA TA wL TL hTA hTL M hM]
  exact MathFinLib.bondPortfolio_surplus_isLocalMin _ _ _ _ _ _ 0 r h_match h_conv

/-- **The price of a coupon bond's cash flows is the formula `bondPriceDisc`, as a function of the
yield.** Let `M y` be markets whose numéraire is `(1 + y)^⌊t⌋` for the yields `y > -1`
(`exists_yieldFamily` gives such a family). Near every such yield the market price of the schedule
of cash flows `c i` at the integer dates `t i` is `bondPriceDisc` of the yield
(`bondPriceDisc_eq_price`). The duration and convexity identities of the formula
(`hasDerivAt_bondPriceDisc`, `hasDerivAt_bondPriceDisc_secondDeriv`) are then identities of the
market price. -/
theorem price_family_eventuallyEq_bondPriceDisc (Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ)
    (t : ℕ → ℕ) (c : ℕ → ℝ) (M : ℝ → Market ι Ω)
    (hM : ∀ y, 0 < 1 + y → ∀ s ω, (M y).numeraire s ω = (1 + y) ^ ⌊s⌋₊) {y : ℝ} (hy : 0 < 1 + y) :
    (fun y' ↦ (M y').price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n)) =ᶠ[𝓝 y]
      MathFinLib.bondPriceDisc (Finset.range n) t c := by
  filter_upwards [continuousAt_const.eventually_lt
    (show ContinuousAt (fun y' : ℝ ↦ 1 + y') y by fun_prop) hy] with y' hy'
  exact ((bondPortfolioValue_eq_price Q n c (fun _ ↦ 0) fun _ ↦ le_rfl).2 (M y') y' t
    (hM y' hy')).symm

/-- There are markets with the numéraire `(1 + y)^⌊t⌋` at every yield `y > -1`: the deterministic
bond markets with these bank accounts. -/
theorem exists_yieldFamily (P : Measure Ω) (τ : ι → ℝ≥0) :
    ∃ M : ℝ → Market ι Ω, ∀ y, 0 < 1 + y → ∀ s ω, (M y).numeraire s ω = (1 + y) ^ ⌊s⌋₊ := by
  have h (y : ℝ) : ∃ M : Market ι Ω, 0 < 1 + y → ∀ s ω, M.numeraire s ω = (1 + y) ^ ⌊s⌋₊ := by
    by_cases hy : 0 < 1 + y
    · exact ⟨deterministicMarket P (fun s ↦ (1 + y) ^ ⌊s⌋₊) (fun _ ↦ pow_pos hy _) τ,
        fun _ _ _ ↦ rfl⟩
    · exact ⟨deterministicMarket P (fun _ ↦ 1) (fun _ ↦ one_pos) τ, fun h ↦ absurd h hy⟩
  choose M hM using h
  exact ⟨M, hM⟩

/-- **Key-rate durations, for market prices.** Let `M y` be markets whose numéraire is
`(1 + y)^⌊t⌋` for the yields `y > -1`. At a flat curve `y > -1`, the key-rate partial derivatives of
the coupon bond with cash flows `c` at the integer dates `t` sum to the derivative in `y` of the
market price of its cash-flow schedule
(`sum_deriv_keyRate_eq_deriv_bondPriceDisc`, through `price_family_eventuallyEq_bondPriceDisc`). -/
theorem sum_deriv_keyRate_eq_deriv_price (Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ)
    (t : ℕ → ℕ) (c : ℕ → ℝ) (M : ℝ → Market ι Ω)
    (hM : ∀ y, 0 < 1 + y → ∀ s ω, (M y).numeraire s ω = (1 + y) ^ ⌊s⌋₊) {y : ℝ} (hy : 0 < 1 + y) :
    ∑ j ∈ Finset.range n, deriv (fun x ↦ MathFinLib.bondPriceKeyRate (Finset.range n) t c
        (Function.update (fun _ ↦ y) j x)) y =
      deriv (fun y' ↦ (M y').price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n)) y := by
  rw [(price_family_eventuallyEq_bondPriceDisc Q n t c M hM hy).deriv_eq]
  exact MathFinLib.sum_deriv_keyRate_eq_deriv_bondPriceDisc _ t c hy.ne'

/-- **Duration, for market prices.** Let `M y` be markets whose numéraire is `(1 + y)^⌊t⌋` for the
yields `y > -1`. At such a yield the market price of the cash flows `c i` at the integer dates `t i`
has derivative `−ModNum(y) = −∑ tᵢ cᵢ / (1 + y)^{tᵢ + 1}` in the yield, so that the modified
duration `ModNum / P` is the percentage sensitivity of the price (`hasDerivAt_bondPriceDisc`,
through `price_family_eventuallyEq_bondPriceDisc`). -/
theorem hasDerivAt_price_yield (Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ)
    (t : ℕ → ℕ) (c : ℕ → ℝ) (M : ℝ → Market ι Ω)
    (hM : ∀ y, 0 < 1 + y → ∀ s ω, (M y).numeraire s ω = (1 + y) ^ ⌊s⌋₊) {y : ℝ} (hy : 0 < 1 + y) :
    HasDerivAt (fun y' ↦ (M y').price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n))
      (-MathFinLib.modifiedNumerator (Finset.range n) t c y) y :=
  (MathFinLib.hasDerivAt_bondPriceDisc _ t c hy.ne').congr_of_eventuallyEq
    (price_family_eventuallyEq_bondPriceDisc Q n t c M hM hy)

/-- Macaulay's duration as the price sensitivity to the yield: `-dP/dy = D_mac/(1+y) · P`. -/
theorem hasDerivAt_price_yield_macaulay {ι Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (n : ℕ) (t : ℕ → ℕ) (c : ℕ → ℝ) {y : ℝ} (M : ℝ → Market ι Ω)
    (hM : ∀ y, 0 < 1 + y → ∀ s ω, (M y).numeraire s ω = (1 + y) ^ ⌊s⌋₊) (hy : 0 < 1 + y)
    (hP : (M y).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n) ≠ 0) :
    HasDerivAt (fun y' ↦ (M y').price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n))
      (-(macaulayNumerator (Finset.range n) t c y
          / (M y).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n) / (1 + y)
          * (M y).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n))) y := by
  have h := hasDerivAt_price_yield Q n t c M hM hy
  rw [modifiedNumerator_eq_macaulayNumerator_div _ _ _ _ hy.ne'] at h
  have e (N P : ℝ) (hP : P ≠ 0) : N / P / (1 + y) * P = N / (1 + y) := by
    rw [div_right_comm, div_mul_cancel₀ _ hP]
  rw [e _ _ hP]
  exact h

/-- **Convexity, for market prices.** In the same markets, at a yield `y > -1`, the derivative in
the yield of the market price's derivative is `ConvNum(y) = ∑ tᵢ (tᵢ + 1) cᵢ / (1 + y)^{tᵢ + 2}`:
the second derivative of the price, so that the convexity `ConvNum / P` is its percentage second
derivative (`hasDerivAt_bondPriceDisc_secondDeriv`, through
`price_family_eventuallyEq_bondPriceDisc`). -/
theorem hasDerivAt_deriv_price_yield (Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ)
    (t : ℕ → ℕ) (c : ℕ → ℝ) (M : ℝ → Market ι Ω)
    (hM : ∀ y, 0 < 1 + y → ∀ s ω, (M y).numeraire s ω = (1 + y) ^ ⌊s⌋₊) {y : ℝ} (hy : 0 < 1 + y) :
    HasDerivAt
      (deriv fun y' ↦ (M y').price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n))
      (MathFinLib.convexityNumerator (Finset.range n) t c y) y :=
  (MathFinLib.hasDerivAt_bondPriceDisc_secondDeriv _ t c hy.ne').congr_of_eventuallyEq
    (price_family_eventuallyEq_bondPriceDisc Q n t c M hM hy).deriv

end MathFinLib.Rates
