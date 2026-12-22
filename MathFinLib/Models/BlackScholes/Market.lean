/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye, Pavel Gusev
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesPhysical
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Pricing.FTAP.MarketFTAP
public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.StockPriceModel
public import MathFinLib.Probability.Brownian.BrownianMartingale

/-!
# The Black–Scholes market

The Black–Scholes model as a `Market` (`BlackScholes.market`): a pre-Brownian motion `W` (a
Brownian motion without the path-continuity requirement) under the physical measure `μ`, the
information it generates (`natFiltration`), one traded asset
`S_t = S₀ exp((m − σ²/2)t + σ W_t)` with physical drift `m`, and the money market `e^{rt}` as
numéraire. The deflated asset is `S₀ exp((m − r − σ²/2)t + σ W_t)` (`deflated_market`).

The Girsanov measure `Q` of the constant market price of risk `θ = (m − r)/σ`
(`constGirsanovMeasure`, `Models/BlackScholes/BlackScholesPhysical.lean`) is a pricing measure at
every horizon `T` up to the Girsanov horizon `H` (`isPricingMeasure_constGirsanovMeasure`). It is
equivalent to `μ`, its density being a positive exponential. Under it the drift-corrected process
`B^θ` is a Brownian motion for the filtration of `W`, and on `[0, H]` the deflated asset is almost
surely `S₀ exp(σ B^θ_t − σ²t/2)`, the Wald exponential martingale of `B^θ`
(`IsFilteredPreBrownian.waldExponential_isMartingale`).

The price of a contract in this market is its value with the discount `e^{−rt}` on the physical
asset (`price_market`); under `Q` the European call is worth the Black–Scholes formula
(`price_europeanCall_constGirsanovMeasure`). Among the pricing measures it is the only one, on
`𝓕 T`, with a density square-integrable under it, and every pricing measure with a bounded density
against `μ` is of that kind: `Models/BlackScholes/PricingMeasureUnique.lean` proves such a measure
agrees with `Q` on `𝓕 T` and prices the call alike. A pricing measure with an arbitrary density is
not covered; that is the general uniqueness half of the completeness argument of
`Pricing/MarketCompleteness.lean`, which needs the gains of a strategy to be fair under every
pricing measure.

The Black–Scholes market has no arbitrage on any grid of dates inside the Girsanov horizon
(`noArbitrage_market`): a pricing measure rules out arbitrage
(`Market.IsPricingMeasure.noArbitrage`).

## Main definitions

* `MathFinLib.Contracts.BlackScholes.market`: the Black–Scholes market of a pre-Brownian motion `W`,
  with spot `S₀`, physical drift `m`, rate `r` and volatility `σ`.

## Main results

* `MathFinLib.Contracts.BlackScholes.deflator_market`, `deflated_market`: the deflator is `e^{−rt}`
  and the deflated asset `S₀ exp((m − r − σ²/2)t + σ W_t)`.
* `MathFinLib.Contracts.BlackScholes.isEquivProbMeasure_constGirsanovMeasure`: the Girsanov measure
  of a constant price of risk is equivalent to `μ`.
* `MathFinLib.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure`: for `σ ≠ 0` the
  Girsanov measure of `θ = (m − r)/σ` at a horizon `H` is a pricing measure at every `T ≤ H`.
* `MathFinLib.Contracts.BlackScholes.integrable_integral_discounted_pathAssets`: under a pricing
  measure `Q ≪ μ` the discounted asset is integrable with mean `S₀`.
* `MathFinLib.Contracts.BlackScholes.noArbitrage_market`: for `σ ≠ 0` the market has no arbitrage on
  any grid of dates up to the horizon `H`.
* `MathFinLib.Contracts.BlackScholes.price_market`: a contract's price is its value with the
  discount
  `e^{−rt}` on the physical asset.
* `MathFinLib.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure`: under that pricing
  measure the European call is worth `S₀ Φ(d₁) − K e^{−rT} Φ(d₂)`.
* `MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallFormula`: the same price, as
`bsCallFormula`, the
  function whose derivatives are the Greeks.
* `MathFinLib.Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure`: under the same
  pricing measure the European put is worth `K e^{−rT} Φ(−d₂) − S₀ Φ(−d₁)`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.2
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.8
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*, 2nd ed.][Haug2007], cited by the
  corpus entries that pair this market's call price with its higher-order Greeks; the Greeks
  themselves are in `HigherGreeks`, not here

## Tags

Black–Scholes market, pricing measure, Girsanov theorem, market price of risk, risk-neutral
valuation, European call, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathFinLib ItoIntegralL2 ItoIntegralProcessContinuousModification

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}

/-- **The Black–Scholes market** of a pre-Brownian motion `W` under the physical measure `μ`: the
information generated by `W`, the asset `S₀ exp((m − σ²/2)t + σ W_t)` and the money market
`e^{rt}` as numéraire. -/
noncomputable def market (μ : Measure Ω) (hWmeas : ∀ t, Measurable (W t)) (S_0 m r σ : ℝ) :
    Market Unit Ω where
  P := μ
  𝓕 := natFiltration hWmeas
  asset := pathAssets S_0 m σ W
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ t := ((((stronglyAdapted_natFiltration hWmeas t).measurable.const_mul
    σ).const_add ((m - σ ^ 2 / 2) * (t : ℝ))).exp.const_mul S_0).stronglyMeasurable
  numeraire_adapted _ := stronglyMeasurable_const

section Market

variable (μ : Measure Ω) (hWmeas : ∀ t, Measurable (W t)) (S_0 m r σ : ℝ)

/-- The deflator of the Black–Scholes market is the discount `e^{−rt}`. -/
theorem deflator_market (t : ℝ≥0) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).deflator t ω = Real.exp (-r * t) :=
  Market.deflator_of_numeraire_exp ⟨fun _ _ ↦ rfl⟩ t ω

/-- The deflated asset of the Black–Scholes market is `S₀ exp((m − r − σ²/2)t + σ W_t)`. -/
theorem deflated_market (t : ℝ≥0) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).deflated () t ω
      = S_0 * Real.exp ((m - r - σ ^ 2 / 2) * t + σ * W t ω) := by
  simp only [Market.deflated, market, pathAssets]
  rw [mul_div_assoc S_0, ← Real.exp_sub]
  congr 2
  ring

/-- **The price of a contract in the Black–Scholes market** is its value with the discount
`e^{−rt}` on the physical asset, under any measure. -/
theorem price_market (Q : Measure Ω) (c : Contract Unit) :
    (market μ hWmeas S_0 m r σ).price Q c
      = c.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S_0 m σ W) :=
  congrArg (fun D ↦ c.value Q D (pathAssets S_0 m σ W))
    (funext fun t ↦ funext (deflator_market μ hWmeas S_0 m r σ t))

end Market

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
  (hWmeas : ∀ t, Measurable (W t)) {S_0 m r σ : ℝ}

/-- **The Girsanov measure of a constant market price of risk is equivalent to the physical
measure**: its density `Z_H` is a positive exponential (`contDoleansExp_pos`). -/
theorem isEquivProbMeasure_constGirsanovMeasure (θ : ℝ) (H : ℝ≥0) :
    IsEquivProbMeasure μ (constGirsanovMeasure hW hWmeas θ H) := by
  obtain ⟨V, hV⟩ := exists_approxSeq (μ := μ) hWmeas H (isStronglyPredictable_const hWmeas θ)
    (fun _ _ ↦ le_rfl)
  exact isEquivProbMeasure_withDensity_of_isProbabilityMeasure μ
    (memLp_ZTpred_one hW hWmeas H (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl) V
      hV).aestronglyMeasurable.aemeasurable
    (.of_forall fun _ ↦ contDoleansExp_pos _ _ _ _)
    (constGirsanovMeasure_isProbabilityMeasure hW hWmeas θ H)

/-- **The Girsanov measure is a pricing measure of the Black–Scholes market.** For `σ ≠ 0` the
Girsanov measure `Q` of the market price of risk `θ = (m − r)/σ` at a horizon `H` prices the market
at every horizon `T ≤ H`: mutually absolutely continuous with `μ` on the information up to `T`
(it is even equivalent to `μ` on the whole space, `isEquivProbMeasure_constGirsanovMeasure`), and
before `H` the deflated asset is almost surely
`S₀ exp(σ B^θ_t − σ²t/2)` (`pathAssets_physical_ae_eq`), a martingale since `B^θ` is a Brownian
motion for the filtration under `Q` (`isFilteredPreBrownian_constBtheta`,
`IsFilteredPreBrownian.waldExponential_isMartingale`). -/
theorem isPricingMeasure_constGirsanovMeasure (hσ : σ ≠ 0) {T H : ℝ≥0} (hTH : T ≤ H) :
    (market μ hWmeas S_0 m r σ).IsPricingMeasure T
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have := isFilteredPreBrownian_constBtheta hW hWmeas ((m - r) / σ) H
  refine .of_isEquivProbMeasure (isEquivProbMeasure_constGirsanovMeasure hW hWmeas _ H)
    fun _ ↦ Martingale.congr_ae (martingale_min_of_martingale
      ((IsFilteredPreBrownian.waldExponential_isMartingale
        (X := constBtheta (μ := μ) hWmeas ((m - r) / σ) H) (𝓕 := natFiltration hWmeas)
        (P := constGirsanovMeasure hW hWmeas ((m - r) / σ) H) σ).smul S_0) T)
      (fun t ↦ ((market μ hWmeas S_0 m r σ).stronglyAdapted_deflated () (min t T)).mono
        ((market μ hWmeas S_0 m r σ).𝓕.mono (min_le_left t T))) fun t ↦ ?_
  filter_upwards [pathAssets_physical_ae_eq hW hWmeas (S_0 := S_0) (m := m) (r := r) hσ H
    ((min_le_right t T).trans hTH)] with ω hω
  simp only [Pi.smul_apply, smul_eq_mul, Market.deflated, market]
  rw [hω]
  simp only [pathAssets]
  rw [mul_div_assoc S_0, ← Real.exp_sub]
  congr 2
  ring

/-- Under the Girsanov pricing measure with nonzero volatility and positive maturity
within its horizon, the market's call price is the canonical Black–Scholes value. -/
theorem price_europeanCall_eq_bsCallPrice {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hσ : σ ≠ 0) (hT : 0 < (T : ℝ)) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanCall K T)
      = bsCallPrice K r σ S_0 T := by
  rw [price_market, ← value_europeanCall_physical_eq_bsCallPrice hW hWmeas (m := m) hTH hσ hT]
  simp only [Contract.value_eq_integral]
  refine integral_congr_ae (.of_forall fun ω ↦ (europeanCall K T).pathPV_congr
    (by simp [europeanCall, Contract.FixedDated]) (fun t ht ↦ ?_) fun _ _ ↦ rfl)
  obtain rfl : t = T := by simpa [europeanCall, Contract.dates] using ht
  rfl

/-- The canonical call price in the Black–Scholes market evaluates to the closed form
`S₀ Φ(d₁) − K e^{−rT} Φ(d₂)` for positive spot, strike, volatility and maturity. -/
theorem price_europeanCall_constGirsanovMeasure {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanCall K T)
      = S_0 * Phi (bsd1 S_0 K r σ T) - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T) := by
  rw [price_europeanCall_eq_bsCallPrice hW hWmeas hTH hσ.ne' hT,
    bsCallPrice_eq_formula hS₀ hK hσ hT, bsCallFormula, neg_mul]

/-- The market's call price under the Girsanov measure equals `bsCallFormula`
for positive spot, strike, volatility and maturity. -/
theorem price_europeanCall_eq_bsCallFormula {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanCall K T) = bsCallFormula K r σ S_0 T := by
  rw [price_europeanCall_eq_bsCallPrice hW hWmeas hTH hσ.ne' hT,
    bsCallPrice_eq_formula hS₀ hK hσ hT]

omit [IsProbabilityMeasure μ] in
include hW in
/-- **The Black–Scholes asset starts at `S₀`**, almost surely under every measure `Q ≪ μ`:
`W₀ = 0` `μ`-almost surely. -/
theorem ae_asset_zero_eq {Q : Measure Ω} (hQμ : Q ≪ μ) :
    ∀ᵐ ω ∂Q, (market μ hWmeas S_0 m r σ).asset () 0 ω = S_0 :=
  hQμ.ae_le (hW.eval_zero_ae_eq_zero.mono fun ω h ↦ by simp [market, pathAssets, h])

omit [IsProbabilityMeasure μ] in
include hW in
/-- **A pricing measure gives the discounted asset the mean `S₀`.** Under a pricing measure `Q ≪ μ`
of the Black–Scholes market up to `T` the discounted asset `e^{−rT} S_T` is integrable with mean
`S₀`: the asset is priced at its initial price (`Market.IsPricingMeasure.price_pay_obs_of_ae_eq`),
which is `S₀` `Q`-almost surely (`ae_asset_zero_eq`). It is the one fact about `Q` that put–call
parity needs (`price_europeanPut_constGirsanovMeasure`), so it prices the put under every pricing
measure `Q ≪ μ`, for instance those of `price_europeanCall_of_isPricingMeasure_withDensity`. -/
theorem integrable_integral_discounted_pathAssets {Q : Measure Ω} {T : ℝ≥0}
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) (hQμ : Q ≪ μ) :
    Integrable (fun ω ↦ Real.exp (-r * T) * pathAssets S_0 m σ W () T ω) Q ∧
      ∫ ω, Real.exp (-r * T) * pathAssets S_0 m σ W () T ω ∂Q = S_0 := by
  have hdef (ω : Ω) : (market μ hWmeas S_0 m r σ).deflated () T ω
      = Real.exp (-r * T) * pathAssets S_0 m σ W () T ω := by
    simp [Market.deflated, market, Real.exp_neg, div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · have h := (hQ.martingale ()).integrable T
    rw [min_self] at h
    exact h.congr (.of_forall hdef)
  · have h := hQ.price_pay_obs_of_ae_eq (n₀ := 1) (fun ω ↦ by simp [market]) ()
      (ae_asset_zero_eq hW hWmeas hQμ) (le_refl T)
    rw [price_market, Contract.value_pay] at h
    simpa only [Payoff.eval, scenarioAt, market] using h

/-- The market's put under the Girsanov measure has its canonical Black–Scholes value.
Put–call parity applies in both models, where the discounted stock has mean `S₀`. -/
theorem price_europeanPut_eq_bsPutPrice {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hσ : σ ≠ 0) (hT : 0 < (T : ℝ)) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPut K T) = bsPutPrice K r σ S_0 T := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  obtain ⟨hint, hmean⟩ := integrable_integral_discounted_pathAssets hW hWmeas
    (isPricingMeasure_constGirsanovMeasure hW hWmeas (S_0 := S_0) (m := m) (r := r) hσ hTH)
    (isEquivProbMeasure_constGirsanovMeasure hW hWmeas ((m - r) / σ) H).ac
  have hcall := price_europeanCall_eq_bsCallPrice hW hWmeas (K := K)
    (S_0 := S_0) (m := m) (r := r) hTH hσ hT
  have hpar := value_europeanCall_sub_put_of_integral (K := K) (T := T)
    (D := fun t ↦ Real.exp (-r * t)) hint hmean
  have hcanonical := bsCallPrice_sub_bsPutPrice K r σ S_0 T
  rw [Real.toNNReal_coe] at hcanonical
  rw [price_market] at hcall ⊢
  linear_combination hcall - hpar + hcanonical

/-- At positive spot, strike, volatility and maturity, the Black–Scholes market's put price
under the Girsanov measure evaluates to the closed form. -/
theorem price_europeanPut_constGirsanovMeasure {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPut K T)
      = K * Real.exp (-r * T) * Phi (-bsd2 S_0 K r σ T) - S_0 * Phi (-bsd1 S_0 K r σ T) := by
  rw [price_europeanPut_eq_bsPutPrice hW hWmeas hTH hσ.ne' hT,
    bsPutPrice_eq_formula hS₀ hK hσ hT, bsPutFormula, neg_mul]

include hW in
/-- **The Black–Scholes market has no arbitrage on any grid inside the Girsanov horizon.** For
`σ ≠ 0` and dates `t 0 ≤ ⋯ ≤ t N ≤ H`, no bounded predictable strategy trading the deflated asset at
those dates is an arbitrage: the Girsanov measure is a pricing measure
(`isPricingMeasure_constGirsanovMeasure`), and a pricing measure rules out arbitrage
(`Market.IsPricingMeasure.noArbitrage`). -/
theorem noArbitrage_market (hσ : σ ≠ 0) {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ} {H : ℝ≥0}
    (hH : t N ≤ H) : (market μ hWmeas S_0 m r σ).NoArbitrage ht N :=
  haveI : IsFiniteMeasure (market μ hWmeas S_0 m r σ).P := inferInstanceAs (IsFiniteMeasure μ)
  (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ (le_refl H)).noArbitrage ht hH

include hW in
/-- **The Black–Scholes market is a stock-price model at its own physical measure** when the
drift equals the rate. With the physical drift `m = r`, the discounted asset
`S₀ exp(−σ²t/2 + σW_t)` is `S₀` times Wald's exponential martingale of `W`
(`IsFilteredPreBrownian.waldExponential_isMartingale`), so `μ` prices the market up to every
horizon; the asset starts at `S₀` almost surely (`ae_asset_zero_eq`) and is nonnegative; and a
call of positive maturity is worth something at every strike, since the terminal price exceeds
the strike on the Gaussian draws above the forward-log-moneyness threshold
(`gaussianReal_Ioi_eq_ofReal_Phi`), a set of positive measure. This is the model's
risk-neutral reading: the market prices by its own law of motion. -/
theorem isStockPriceModel_market (hS₀ : 0 < S_0) (hσ : 0 < σ) :
    (market μ hWmeas S_0 r r σ).IsStockPriceModel μ r S_0 := by
  have hwald : ∀ t : ℝ≥0, (market μ hWmeas S_0 r r σ).deflated () t
      = fun ω ↦ S_0 * Real.exp (σ * W t ω - σ ^ 2 * (t : ℝ) / 2) := by
    intro t
    funext ω
    have hexp : (r - r - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω
        = σ * W t ω - σ ^ 2 * (t : ℝ) / 2 := by ring
    rw [deflated_market μ hWmeas S_0 r r σ t ω, hexp]
  have hfilt := hW.isFilteredPreBrownian_natFiltration hWmeas
  have hpm : ∀ T : ℝ≥0, (market μ hWmeas S_0 r r σ).IsPricingMeasure T μ := by
    intro T
    refine .of_isEquivProbMeasure ⟨inferInstance, .rfl, .rfl⟩ fun i ↦
      Martingale.congr_ae
        (martingale_min_of_martingale ((hfilt.waldExponential_isMartingale σ).smul S_0) T)
        (fun t ↦ ((market μ hWmeas S_0 r r σ).stronglyAdapted_deflated i (min t T)).mono
          ((market μ hWmeas S_0 r r σ).𝓕.mono (min_le_left t T)))
        fun t ↦ .of_eq (hwald (min t T)).symm
  have hnn : ∀ (t : ℝ≥0) (ω : Ω), 0 ≤ (market μ hWmeas S_0 r r σ).asset () t ω := fun t ω ↦ by
    simp only [market, pathAssets]
    exact mul_nonneg hS₀.le (Real.exp_nonneg _)
  have hcall : ∀ (t : ℝ≥0) (K : ℝ), 0 < t →
      0 < (market μ hWmeas S_0 r r σ).price μ (europeanCall K t) := by
    intro t K ht
    rw [price_market, europeanCall, Contract.value_pay]
    simp only [europeanCallPayoff, Payoff.call, Payoff.eval, scenarioAt]
    set g : Ω → ℝ := fun ω ↦ Real.exp (-r * (t : ℝ)) *
      max (pathAssets S_0 r σ W () t ω - K) 0 with hg
    by_contra hpos
    have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hwint : Integrable (fun ω ↦ Real.exp (σ * W t ω)) μ :=
      (hW.hasLaw_eval t).integrable_fun_comp (integrable_exp_mul_gaussianReal σ)
    have hpa : Integrable (fun ω ↦ pathAssets S_0 r σ W () t ω) μ := by
      have h2 : (fun ω ↦ pathAssets S_0 r σ W () t ω)
          = fun ω ↦ S_0 * Real.exp (r * (t : ℝ) - σ ^ 2 * (t : ℝ) / 2)
              * Real.exp (σ * W t ω) := by
        funext ω
        simp only [pathAssets, Real.exp_add, mul_assoc]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      rw [h2]
      exact hwint.const_mul (S_0 * Real.exp (r * (t : ℝ) - σ ^ 2 * (t : ℝ) / 2))
    have hgi : Integrable g μ := by
      rw [hg]
      exact (hpa.sub (integrable_const K)).pos_part.const_mul (Real.exp (-r * (t : ℝ)))
    have hzero : ∫ ω, g ω ∂μ = 0 := le_antisymm (le_of_not_gt hpos) (integral_nonneg hg0)
    have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).1 hzero
    have hnull : μ {ω : Ω | ¬(g ω = 0)} = 0 := ae_iff.1 hae
    set w : ℝ :=
      max ((Real.log (max K 0 / S_0) - (r - σ ^ 2 / 2) * (t : ℝ)) / σ) 0 with hwd
    have hsub : (W t) ⁻¹' (Set.Ioi w) ⊆ {ω : Ω | ¬(g ω = 0)} := by
      intro ω hω
      have h1 : w < W t ω := Set.mem_Ioi.1 (Set.mem_preimage.1 hω)
      have hKlt : K < pathAssets S_0 r σ W () t ω := by
        by_cases hK : K ≤ 0
        · simp only [pathAssets]
          exact lt_of_le_of_lt hK (mul_pos hS₀ (Real.exp_pos _))
        · have hK0 : 0 < K := not_le.1 hK
          rw [hwd, max_eq_left (le_of_lt hK0)] at h1
          have h1' : (Real.log (K / S_0) - (r - σ ^ 2 / 2) * (t : ℝ)) / σ < W t ω :=
            lt_of_le_of_lt (le_max_left _ _) h1
          rw [div_lt_iff₀ hσ] at h1'
          have hlog : Real.log (K / S_0) < (r - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω := by
            linarith
          have h2 : K / S_0 < Real.exp ((r - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) := by
            rw [← Real.exp_log (div_pos hK0 hS₀)]
            exact Real.exp_lt_exp.2 hlog
          simp only [pathAssets]
          rw [← div_lt_iff₀' hS₀]
          exact h2
      have hpay : 0 < pathAssets S_0 r σ W () t ω - K := sub_pos.2 hKlt
      simp only [hg, Ne]
      intro hcon
      rw [max_eq_left (le_of_lt hpay)] at hcon
      exact mul_ne_zero (Real.exp_ne_zero _) (ne_of_gt hpay) hcon
    have hIoi0 : μ.map (W t) (Set.Ioi w) = 0 := by
      rw [Measure.map_apply (hWmeas t) measurableSet_Ioi]
      exact le_antisymm (le_trans (measure_mono hsub) hnull.le) zero_le
    rw [(hW.hasLaw_eval t).map_eq, gaussianReal_Ioi_eq_ofReal_Phi (by simpa using ht.ne') 0 w,
      ENNReal.ofReal_eq_zero] at hIoi0
    exact absurd hIoi0 (not_le.2 (Phi_pos ((0 - w) / Real.sqrt t)))
  have hmm : (market μ hWmeas S_0 r r σ).IsMoneyMarket r := ⟨fun _ _ ↦ rfl⟩
  refine ⟨hmm, hpm, ae_asset_zero_eq hW hWmeas (S_0 := S_0) (m := r) (r := r) (σ := σ) .rfl,
    hnn, hcall⟩

end MathFinLib.Contracts.BlackScholes
