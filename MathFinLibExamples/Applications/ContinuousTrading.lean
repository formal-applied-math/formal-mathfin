/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Financing a call hedge and a scheduled stock trade

The driver is BrownianMotion's canonical continuous Brownian motion on path space. The
illustrative stock starts at 100, the bank rate is 5%, and volatility is 20%. The call is struck
at 100 and matures at one year. Under the pricing law the stock drift is 5%. The separately
specified physical model uses an 8% drift.

The premium of the call funds a self-financing portfolio of stock and bank account that is worth
the call up to and including the expiry, and is never negative. Closing two calls at any date has
an expected discounted cost equal to their initial price. At expiry, any square-integrable stock
holding that covers the doubled claim at the doubled premium equals twice the delta almost
everywhere for the stock bracket measure.

The physical stock example finances one share at time zero and marks it to market in bank
units at one year. The holding includes the endpoint of the trading interval.
Trading is frictionless.

## Main results

* `fundedCallHedge`, `callHedge_mark`, `callHedge_discounted_liquidation`,
  `twoCalls_closeout_cost`, and `twoCalls_stockHolding`
* `discountedStock_expected_sale`, `longStock_expected_wealth`, and `financedStockTrade`

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

Black–Scholes model, delta hedging, self-financing strategy, martingale transform, MSC 91G20,
JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
  MathFinLib.ContinuousMarket MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralAgainstMartingale

open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily isBrownianFamily_natFiltration)
open scoped NNReal InnerProductSpace

namespace MathFinLib.Examples.ContinuousTrading

local notation "hBrownian" => isBrownianReal_brownian.toIsPreBrownianReal

/-- The one-stock market under the pricing law. -/
noncomputable def pricingMarket : Market Unit (ℝ≥0 → ℝ) :=
  market gaussianLimit measurable_brownian 100 0.05 0.05 0.2

/-- The same stock parameters under the physical Brownian law with drift 8%. -/
noncomputable def physicalMarket : Market Unit (ℝ≥0 → ℝ) :=
  market gaussianLimit measurable_brownian 100 0.08 0.05 0.2

/-- The Brownian motion that drives the stock, with the null events added to its information. -/
theorem driver : IsBrownianFamily (fun _ : Unit ↦ brownian)
    (ItoLocalMartingale.nullAugmentation (natFiltration measurable_brownian) gaussianLimit)
    gaussianLimit :=
  (isBrownianFamily_natFiltration hBrownian measurable_brownian).nullAugmentation

/-- The shares of the hedge: the delta of the call along the stock. -/
noncomputable def callShares : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  hedgeDelta 100 0.05 0.2 (1 : ℝ≥0) (pathAssets 100 0.05 0.2 brownian ())

/-- The bank units of the hedge: the rest of the call price. -/
noncomputable def callUnits : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  hedgeBankUnits 100 0.05 0.2 (1 : ℝ≥0) (pathAssets 100 0.05 0.2 brownian ())

private theorem call_initialPrice :
    pricingMarket.price gaussianLimit (europeanCall 100 1)
      = bsCallPrice 100 0.05 0.2 100 (1 : ℝ≥0) :=
  (price_market gaussianLimit measurable_brownian 100 0.05 0.05 0.2 gaussianLimit
    (europeanCall 100 1)).trans (value_europeanCall_pathAssets hBrownian (by norm_num))

private theorem portfolioValue_callHedge (t : ℝ≥0) (ω : ℝ≥0 → ℝ) :
    portfolioValue pricingMarket (fun _ ↦ callShares) callUnits t ω
      = bsCallPrice 100 0.05 0.2 (pathAssets 100 0.05 0.2 brownian () t ω) ((1 : ℝ≥0) - t) :=
  portfolioValue_hedge (μ := gaussianLimit) measurable_brownian 100 100 0.05 0.05 0.2 1 t ω

/-- **The initial premium funds the call hedge.** The portfolio is self-financing up to and
including the expiry and its discounted wealth is never negative. -/
theorem fundedCallHedge :
    IsSelfFinancing pricingMarket driver 1 (fun _ ↦ callShares) callUnits ∧
      Admissible pricingMarket 1 (fun _ ↦ callShares) callUnits ∧
      ∀ᵐ ω ∂gaussianLimit, portfolioValue pricingMarket (fun _ ↦ callShares) callUnits 0 ω =
        pricingMarket.price gaussianLimit (europeanCall 100 1) := by
  refine ⟨europeanCall_isSelfFinancing (driver.filtered ())
      continuous_brownian le_sup_right one_pos (by norm_num) (by norm_num) (by norm_num) 0.05 0.05,
    europeanCall_admissible measurable_brownian 100 100 0.05 0.05 0.2 1, ?_⟩
  filter_upwards [isBrownianReal_brownian.eval_zero_ae_eq_zero] with ω hω
  have h0 : pathAssets 100 0.05 0.2 brownian () 0 ω = 100 := by simp [pathAssets, hω]
  rw [portfolioValue_callHedge, h0, call_initialPrice, NNReal.coe_zero, sub_zero]

/-- At every date before the expiry, every pricing measure quotes the marked stock-and-bank
portfolio for the call. -/
theorem callHedge_mark {Q : Measure (ℝ≥0 → ℝ)} (hQ : pricingMarket.IsPricingMeasure 1 Q)
    {t : ℝ≥0} (ht : t < 1) :
    pricingMarket.priceAt Q t (europeanCall 100 1) =ᵐ[Q]
      portfolioValue pricingMarket (fun _ ↦ callShares) callUnits t := by
  have h := priceAt_europeanCall_of_isPricingMeasure (S_0 := 100) (m := 0.05) (r := 0.05)
    (K := 100) (σ := 0.2) hBrownian measurable_brownian continuous_brownian
    (by norm_num) (by norm_num) (by norm_num) ht hQ
  refine h.trans (ae_of_all _ fun ω ↦ ?_)
  have hS : 0 < pathAssets 100 0.05 0.2 brownian () t ω :=
    mul_pos (by norm_num) (Real.exp_pos _)
  rw [portfolioValue_callHedge, bsCallPrice_eq_formula hS (by norm_num) (by norm_num)
    (sub_pos.2 (NNReal.coe_lt_coe.2 ht)), ← NNReal.coe_sub ht.le]
  rfl

/-- Liquidating the portfolio at a date up to the expiry recovers the original call premium plus
the accumulated discounted delta gains `∫₀ᵗ Δ σ S̃ dB`. -/
theorem callHedge_discounted_liquidation {t : ℝ≥0} (ht : t ≤ 1) :
    (fun ω ↦ portfolioValue pricingMarket (fun _ ↦ callShares) callUnits t ω
        / pricingMarket.numeraire t ω) =ᵐ[gaussianLimit]
      fun ω ↦ pricingMarket.price gaussianLimit (europeanCall 100 1)
        + itoProcessCLM ((hBrownian).isFilteredPreBrownian measurable_brownian) 1 t
          (deltaHedgeLp hBrownian
            measurable_brownian continuous_brownian 1 100 0.05 0.2 100) ω := by
  filter_upwards [discounted_bsCallPrice_ae_eq (T := 1) (S_0 := 100) (K := 100) (r := 0.05)
    (σ := 0.2) hBrownian measurable_brownian continuous_brownian (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht] with ω h
  change _ / Real.exp (0.05 * t) = _
  rw [portfolioValue_callHedge, div_eq_inv_mul, ← Real.exp_neg, ← neg_mul, call_initialPrice]
  exact h

/-- At any date up to the expiry, the expected discounted amount needed to close two written calls
is twice the original premium. The gain in the continuous delta hedge is centered under
the pricing law. -/
theorem twoCalls_closeout_cost {t : ℝ≥0} (ht : t ≤ 1) :
    (∫ ω, 2 * (portfolioValue pricingMarket (fun _ ↦ callShares) callUnits t ω
        / pricingMarket.numeraire t ω) ∂gaussianLimit)
      = 2 * pricingMarket.price gaussianLimit (europeanCall 100 1) := by
  let I := itoProcessCLM ((hBrownian).isFilteredPreBrownian measurable_brownian) 1 t
    (deltaHedgeLp hBrownian measurable_brownian continuous_brownian 1 100 0.05 0.2 100)
  let c := pricingMarket.price gaussianLimit (europeanCall 100 1)
  rw [integral_const_mul, integral_congr_ae (callHedge_discounted_liquidation ht)]
  change 2 * (∫ ω, c + I ω ∂gaussianLimit) = 2 * c
  have hmean : ∫ ω, I ω ∂gaussianLimit = 0 :=
    FilteredIto.CommonProcessGeneral.integral_itoProcessCLM _ 1 t _
  rw [integral_add (integrable_const _) ((Lp.memLp I).integrable one_le_two),
    integral_const, hmean]
  simp

/-- At the price of two calls, replication forces a stock holding to be twice the delta
almost everywhere for the discounted stock's bracket measure. -/
theorem twoCalls_stockHolding :
    let v := stockVol hBrownian measurable_brownian continuous_brownian 1 100 0.2
    let β := bracketMeasure 1 v
    ∀ η : Lp ℝ 2 β,
      (fun ω ↦ 2 * (europeanCall 100 1).pathPV (fun u ↦ Real.exp (-0.05 * u))
          (scenarioAt (pathAssets 100 0.05 0.2 brownian) ω)) =ᵐ[gaussianLimit]
        (fun ω ↦ 2 * pricingMarket.price gaussianLimit (europeanCall 100 1)
          + itoIntegralAgainstCLM ((hBrownian).isFilteredPreBrownian measurable_brownian) 1 v η ω) →
      ⇑η =ᵐ[β] fun z ↦ 2 * callShares z.1 z.2 := by
  intro v β η hη
  obtain ⟨δ, ⟨hgain, hdelta⟩, _⟩ := europeanCall_hedge_in_stock_eq_delta
    (T := 1) (S_0 := 100) (K := 100) (r := 0.05) (σ := 0.2)
    hBrownian measurable_brownian continuous_brownian
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let I := itoIntegralAgainstCLM ((hBrownian).isFilteredPreBrownian measurable_brownian) 1 v
  have hI : I η = I ((2 : ℝ) • δ) := by
    rw [map_smul]
    refine Lp.ext ?_
    filter_upwards [hη, hgain, Lp.coeFn_smul (2 : ℝ) (I δ)] with ω h1 h2 h3
    rw [call_initialPrice] at h1
    rw [h3, Pi.smul_apply, smul_eq_mul]
    change 2 * _ = 2 * bsCallPrice 100 0.05 0.2 100 (1 : ℝ≥0) + I η ω at h1
    change _ = bsCallPrice 100 0.05 0.2 100 (1 : ℝ≥0) + I δ ω at h2
    linarith
  have hz : I (η - (2 : ℝ) • δ) = 0 := by rw [map_sub, hI, sub_self]
  have hn := norm_itoIntegralAgainstCLM
    (hB := (hBrownian).isFilteredPreBrownian measurable_brownian) 1 v (η - (2 : ℝ) • δ)
  change ‖I (η - (2 : ℝ) • δ)‖ = _ at hn
  rw [hz, norm_zero] at hn
  rw [sub_eq_zero.mp (norm_eq_zero.mp hn.symm)]
  filter_upwards [Lp.coeFn_smul (2 : ℝ) δ, hdelta] with z h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  rfl

/-- **A sale of the stock at any date has expected proceeds of 100 in time-zero bank units**, under
the pricing law: the discounted stock is 100 plus an Itô integral, which has mean zero. -/
theorem discountedStock_expected_sale (t : ℝ≥0) :
    (∫ ω, pricingMarket.deflated () t ω ∂gaussianLimit) = 100 := by
  let I := itoProcessCLM ((hBrownian).isFilteredPreBrownian measurable_brownian) t t
    (stockVol hBrownian measurable_brownian continuous_brownian t 100 0.2)
  have hmark : pricingMarket.deflated () t =ᵐ[gaussianLimit] fun ω ↦ 100 + I ω := by
    refine .trans (ae_of_all _ fun ω ↦ ?_) (pricePath_stockVol_ae_eq hBrownian measurable_brownian
      continuous_brownian t 100 0.2 le_rfl).symm
    have h := deflated_market gaussianLimit measurable_brownian 100 0.05 0.05 0.2 t ω
    rw [sub_self] at h
    exact h
  have hmean : ∫ ω, I ω ∂gaussianLimit = 0 :=
    FilteredIto.CommonProcessGeneral.integral_itoProcessCLM _ t t _
  rw [integral_congr_ae hmark, integral_add (integrable_const _)
    ((Lp.memLp I).integrable one_le_two), integral_const, hmean]
  simp

/-- **The premium of the physical stock.** Holding one share is self-financing and never worth less
than zero. In the physical market its expected discounted wealth grows at the 3% excess drift: it is
`100 e^{0.03 t}`, against 100 under the pricing law. -/
theorem longStock_expected_wealth :
    IsSelfFinancing physicalMarket driver 1 (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      Admissible physicalMarket 1 (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      ∀ t, ∫ ω, portfolioValue physicalMarket (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) t ω
        / physicalMarket.numeraire t ω ∂gaussianLimit = 100 * Real.exp (0.03 * t) := by
  obtain ⟨h1, h2, -⟩ := longStock_isSelfFinancing (driver.filtered ())
    continuous_brownian 1 (S_0 := 100) (by norm_num) 0.08 0.05 0.2
  refine ⟨h1, h2, fun t ↦ ?_⟩
  -- the physical stock is the stock of the pricing market times the growth of the premium
  have h (ω : ℝ≥0 → ℝ) : portfolioValue physicalMarket (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) t ω
      / physicalMarket.numeraire t ω = Real.exp (0.03 * t) * pricingMarket.deflated () t ω := by
    rw [portfolioValue, Fintype.sum_unique, zero_mul, zero_add, one_mul]
    refine (deflated_market gaussianLimit measurable_brownian 100 0.08 0.05 0.2 t ω).trans ?_
    rw [show pricingMarket.deflated () t ω = _ from
      deflated_market gaussianLimit measurable_brownian 100 0.05 0.05 0.2 t ω, mul_left_comm,
      ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, discountedStock_expected_sale, mul_comm]

/-- The grid trade holds one share from zero to one year. -/
noncomputable def scheduledShare : SimpleStrategy physicalMarket.𝓕 ℝ where
  N := 1
  time i := (i.val : ℝ≥0)
  mono := fun _ _ hij ↦ Nat.cast_le.mpr hij
  hold _ _ := 1
  meas _ := stronglyMeasurable_const
  bdd := ⟨1, fun _ _ ↦ by simp⟩

/-- A one-year stock purchase financed at the physical market's bank account is
self-financing. At one year its marked-to-market value in bank units equals the discounted
stock price less the original spot. -/
theorem financedStockTrade :
    IsSelfFinancing physicalMarket driver 1 (fun _ ↦ scheduledShare.shares)
        (scheduledShare.bankUnits 0) ∧
      ∀ᵐ ω ∂gaussianLimit,
        portfolioValue physicalMarket (fun _ ↦ scheduledShare.shares) (scheduledShare.bankUnits 0)
          1 ω / physicalMarket.numeraire 1 ω = physicalMarket.deflated () 1 ω - 100 := by
  have hT : scheduledShare.time (Fin.last scheduledShare.N) ≤ 1 := by
    change ((1 : ℕ) : ℝ≥0) ≤ 1
    norm_num
  refine ⟨scheduledShare.isSelfFinancing (hB := driver) Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl (fun _ ↦ continuous_brownian) (fun _ ↦ le_sup_left)
    (hasItoDifferential_pathAssets (driver.filtered ()) continuous_brownian 1 100 0.08 0.2)
    (HasItoDifferential.exp_mul driver (fun _ ↦ continuous_brownian) 1 0.05) 0, ?_⟩
  filter_upwards [isBrownianReal_brownian.eval_zero_ae_eq_zero] with ω hω
  rw [scheduledShare.terminalValue_eq_martingaleTransform hT,
    ← scheduledShare.gains_eq_martingaleTransform]
  have hS : physicalMarket.deflated () 0 ω = 100 := by
    simp [physicalMarket, Market.deflated, market, pathAssets, hω]
  rw [zero_add]
  change (∑ i : Fin 1, ⟪(1 : ℝ), physicalMarket.deflated () i.succ.val ω
    - physicalMarket.deflated () i.castSucc.val ω⟫_ℝ) = _
  rw [Fin.sum_univ_one, Real.inner_apply]
  change 1 * (physicalMarket.deflated () (((1 : ℕ) : ℝ≥0)) ω
    - physicalMarket.deflated () (((0 : ℕ) : ℝ≥0)) ω) = _
  simp [hS]

end MathFinLib.Examples.ContinuousTrading
