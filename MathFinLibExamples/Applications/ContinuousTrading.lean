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

The call trader can establish a self-financing, nonnegative stock-and-bank portfolio through
six months. Closing two calls then has an expected discounted cost equal to their initial price.
At expiry, any square-integrable stock holding that covers the doubled claim at the doubled
premium equals twice the delta almost everywhere for the stock bracket measure. The six-month
portfolio theorem uses the pre-maturity formula. The terminal theorem uses replication in the
discounted stock.

The physical stock example finances one share at time zero and marks it to market in bank
units at one year. The holding includes the endpoint of the trading interval.
Trading is frictionless.

## Main results

* `fundedCallHedge`, `callHedge_sixMonth_mark`, `twoCalls_closeout_cost`, and
  `twoCalls_stockHolding`
* `discountedStock_expected_sale`, `physicalStock_positive_cumulative_drift`, and
  `financedStockTrade`

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

Black–Scholes model, delta hedging, self-financing strategy, martingale transform, MSC 91G20,
JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
  MathFinLib.ContinuousMarket MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralLocalised
  MathFinLib.ItoIntegralAgainstMartingale MathFinLib.ItoIntegralProcessGeneral
  MathFinLib.ItoIntegralCLM
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal InnerProductSpace

namespace MathFinLib.Examples.ContinuousTrading

local notation "hBrownian" => isBrownianReal_brownian.toIsPreBrownianReal

/-- The one-stock market under the pricing law. -/
noncomputable def pricingMarket : Market Unit (ℝ≥0 → ℝ) :=
  market gaussianLimit measurable_brownian 100 0.05 0.05 0.2

/-- The same stock parameters under the physical Brownian law with drift 8%. -/
noncomputable def physicalMarket : Market Unit (ℝ≥0 → ℝ) :=
  market gaussianLimit measurable_brownian 100 0.08 0.05 0.2

local instance : IsProbabilityMeasure pricingMarket.P :=
  inferInstanceAs (IsProbabilityMeasure gaussianLimit)

local instance : IsProbabilityMeasure physicalMarket.P :=
  inferInstanceAs (IsProbabilityMeasure gaussianLimit)

/-- The six-month trading dynamics in the pricing market. -/
noncomputable def pricingDynamics : ItoMarket pricingMarket brownian (1 / 2) :=
  itoMarket hBrownian measurable_brownian continuous_brownian (1 / 2) 100 0.05 0.05 0.2

/-- The one-year trading dynamics under the physical law. -/
noncomputable def physicalDynamics : ItoMarket physicalMarket brownian 1 :=
  itoMarket hBrownian measurable_brownian continuous_brownian 1 100 0.08 0.05 0.2

private theorem call_initialPrice :
    pricingMarket.price gaussianLimit (europeanCall 100 1) = bsCallPrice 100 0.05 0.2 100 1 :=
  (price_market gaussianLimit measurable_brownian 100 0.05 0.05 0.2 gaussianLimit
    (europeanCall 100 1)).trans (value_europeanCall_pathAssets hBrownian (by norm_num))

/-- The initial premium funds the call hedge. The portfolio is self-financing and
has nonnegative discounted wealth throughout the first six months. -/
theorem fundedCallHedge :
    let Δ := hedgeDelta 100 0.05 0.2 100 1 brownian
    let ψ := hedgeBankUnits 100 0.05 0.2 100 1 brownian
    IsSelfFinancing pricingDynamics Δ ψ ∧
      Admissible pricingMarket (1 / 2) Δ ψ ∧
      ∀ᵐ ω ∂gaussianLimit, portfolioValue pricingMarket Δ ψ 0 ω =
        pricingMarket.price gaussianLimit (europeanCall 100 1) := by
  refine ⟨europeanCall_isSelfFinancing (T := 1) (T' := 1 / 2) (S_0 := 100) (K := 100)
      (r := 0.05) (σ := 0.2) hBrownian measurable_brownian continuous_brownian
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    europeanCall_hedge_admissible (μ := gaussianLimit) (T := 1) (T' := 1 / 2) (S_0 := 100)
      (K := 100) (r := 0.05) (σ := 0.2) measurable_brownian
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  filter_upwards [isBrownianReal_brownian.eval_zero_ae_eq_zero] with ω hω
  calc
    portfolioValue pricingMarket (hedgeDelta 100 0.05 0.2 100 1 brownian)
        (hedgeBankUnits 100 0.05 0.2 100 1 brownian) 0 ω
        = hedgeValue 100 0.05 0.2 100 1 brownian 0 ω :=
      portfolioValue_hedgeDelta_hedgeBankUnits measurable_brownian 100 0.05 0.2 100 1 0 ω
    _ = bsCallFormula 100 0.05 0.2 100 1 := by simp [hedgeValue, pathAssets, hω]
    _ = bsCallPrice 100 0.05 0.2 100 1 :=
      (bsCallPrice_eq_formula (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
    _ = _ := call_initialPrice.symm

/-- At six months every pricing measure quotes the marked stock-and-bank portfolio for
the call. -/
theorem callHedge_sixMonth_mark {Q : Measure (ℝ≥0 → ℝ)} (hQ : pricingMarket.IsPricingMeasure 1 Q) :
    pricingMarket.priceAt Q (1 / 2) (europeanCall 100 1) =ᵐ[Q]
      portfolioValue pricingMarket (hedgeDelta 100 0.05 0.2 100 1 brownian)
        (hedgeBankUnits 100 0.05 0.2 100 1 brownian) (1 / 2) := by
  have ht : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have h := priceAt_europeanCall_of_isPricingMeasure (S_0 := 100) (m := 0.05) (r := 0.05)
    (K := 100) (σ := 0.2) hBrownian measurable_brownian continuous_brownian
    (by norm_num) (by norm_num) (by norm_num) ht hQ
  refine h.trans (ae_of_all _ fun ω ↦ ?_)
  rw [show pricingMarket = market gaussianLimit measurable_brownian 100 0.05 0.05 0.2 from rfl,
    portfolioValue_hedgeDelta_hedgeBankUnits]
  simp only [market, hedgeValue, NNReal.coe_sub ht.le, NNReal.coe_one]

/-- Liquidating the actual portfolio after six months recovers the original call premium
plus the accumulated discounted delta gains. -/
theorem callHedge_sixMonth_discounted_liquidation :
    (fun ω ↦ portfolioValue pricingMarket (hedgeDelta 100 0.05 0.2 100 1 brownian)
      (hedgeBankUnits 100 0.05 0.2 100 1 brownian) (1 / 2) ω
        / pricingMarket.numeraire (1 / 2) ω) =ᵐ[gaussianLimit]
      fun ω ↦ pricingMarket.price gaussianLimit (europeanCall 100 1)
        + predItoIntegral (μ := gaussianLimit) (1 / 2) measurable_brownian
          (deltaHedgeIntegrand_isStronglyPredictable measurable_brownian continuous_brownian
            100 0.05 0.2 100 1) (1 / 2) ω := by
  have ht : ((1 / 2 : ℝ≥0) : ℝ) < 1 := by norm_num
  have hrep := bs_delta_hedge_replication (K := 100) (r := 0.05) (σ := 0.2) (S₀ := 100)
    (T := 1) hBrownian measurable_brownian continuous_brownian (by norm_num) (by norm_num)
    (by norm_num) (1 / 2) ht
  filter_upwards [hrep] with ω hω
  have hV := portfolioValue_hedgeDelta_hedgeBankUnits (μ := gaussianLimit)
    measurable_brownian 100 0.05 0.2 100 1 (1 / 2) ω
  change portfolioValue pricingMarket _ _ (1 / 2) ω
    / Real.exp (0.05 * (1 / 2 : ℝ≥0)) = _
  rw [show portfolioValue pricingMarket _ _ (1 / 2) ω = _ from hV, div_eq_mul_inv,
    ← Real.exp_neg, mul_comm, call_initialPrice,
    bsCallPrice_eq_formula (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact hω (1 / 2) ⟨zero_le, le_rfl⟩

private noncomputable def halfYearDeltaKernel :
    Lp ℝ 2 (trimMeasureT (μ := gaussianLimit) (1 / 2) (natFiltration measurable_brownian)) :=
  deltaHedgeLp hBrownian measurable_brownian continuous_brownian (1 / 2) 100 0.05 0.2 100 1

private theorem halfYearDeltaGain_ae :
    (fun ω ↦ predItoIntegral (μ := gaussianLimit) (1 / 2) measurable_brownian
        (deltaHedgeIntegrand_isStronglyPredictable measurable_brownian continuous_brownian
          100 0.05 0.2 100 1) (1 / 2) ω) =ᵐ[gaussianLimit]
      ⇑(itoIntegralCLM hBrownian (1 / 2) measurable_brownian halfYearDeltaKernel) := by
  rw [← itoProcessCLM_terminal_eq hBrownian (1 / 2) measurable_brownian halfYearDeltaKernel]
  exact ae_predItoIntegral_eq_itoProcessCLM hBrownian (1 / 2)
    measurable_brownian continuous_brownian
    (deltaHedgeIntegrand_isStronglyPredictable measurable_brownian continuous_brownian
      100 0.05 0.2 100 1)
    (ae_of_all _ (continuousOn_deltaHedgeIntegrand (r := 0.05) continuous_brownian (K := 100)
      (σ := 0.2) (S_0 := 100) (by norm_num) (by norm_num) (by norm_num)
      (T := 1) (T' := 1 / 2) (by norm_num)))
    halfYearDeltaKernel (deltaHedgeLp_ae_eq hBrownian measurable_brownian continuous_brownian
      (1 / 2) 100 0.05 0.2 100 1) le_rfl

/-- At six months, the expected discounted amount needed to close two written calls is
twice the original premium. The gain in the continuous delta hedge is centered under
the pricing law. -/
theorem twoCalls_closeout_cost :
    (∫ ω, 2 * (portfolioValue pricingMarket (hedgeDelta 100 0.05 0.2 100 1 brownian)
      (hedgeBankUnits 100 0.05 0.2 100 1 brownian) (1 / 2) ω
        / pricingMarket.numeraire (1 / 2) ω) ∂gaussianLimit)
      = 2 * pricingMarket.price gaussianLimit (europeanCall 100 1) := by
  let I := itoIntegralCLM hBrownian (1 / 2) measurable_brownian halfYearDeltaKernel
  let c := pricingMarket.price gaussianLimit (europeanCall 100 1)
  have hclose := callHedge_sixMonth_discounted_liquidation.trans
    (halfYearDeltaGain_ae.mono fun ω hω ↦ congrArg (fun x ↦ c + x) hω)
  rw [integral_const_mul, integral_congr_ae hclose]
  change 2 * (∫ ω, c + I ω ∂gaussianLimit) = 2 * c
  have hmean : ∫ ω, I ω ∂gaussianLimit = 0 :=
    integral_itoIntegralCLM hBrownian (1 / 2) measurable_brownian halfYearDeltaKernel
  rw [integral_add (integrable_const _) ((Lp.memLp I).integrable (by norm_num)),
    integral_const, hmean]
  simp

/-- At the price of two calls, replication forces a stock holding to be twice the delta
almost everywhere for the discounted stock's bracket measure. -/
theorem twoCalls_stockHolding :
    let v := stockVol hBrownian measurable_brownian continuous_brownian 1 100 0.2
    let β := bracketMeasure 1 measurable_brownian v
    ∀ η : Lp ℝ 2 β,
      (fun ω ↦ 2 * (europeanCall 100 1).pathPV (fun u ↦ Real.exp (-0.05 * u))
          (scenarioAt (pathAssets 100 0.05 0.2 brownian) ω)) =ᵐ[gaussianLimit]
        (fun ω ↦ 2 * pricingMarket.price gaussianLimit (europeanCall 100 1)
          + itoIntegralAgainstCLM hBrownian 1 measurable_brownian v η ω) →
      ⇑η =ᵐ[β] fun z ↦ 2 * hedgeDelta 100 0.05 0.2 100 1 brownian z.1 z.2 := by
  intro v β η hη
  obtain ⟨δ, ⟨hgain, hdelta⟩, _⟩ := europeanCall_hedge_in_stock_eq_delta
    (T := 1) (S_0 := 100) (K := 100) (r := 0.05) (σ := 0.2)
    hBrownian measurable_brownian continuous_brownian
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let I := itoIntegralAgainstCLM hBrownian 1 measurable_brownian v
  have hI : I η = I ((2 : ℝ) • δ) := by
    rw [map_smul]
    refine Lp.ext ?_
    filter_upwards [hη, hgain, Lp.coeFn_smul (2 : ℝ) (I δ)] with ω h1 h2 h3
    rw [call_initialPrice] at h1
    rw [h3, Pi.smul_apply, smul_eq_mul]
    change 2 * _ = 2 * bsCallPrice 100 0.05 0.2 100 1 + I η ω at h1
    change _ = bsCallPrice 100 0.05 0.2 100 1 + I δ ω at h2
    linarith
  have hz : I (η - (2 : ℝ) • δ) = 0 := by rw [map_sub, hI, sub_self]
  have hn := norm_itoIntegralAgainstCLM (hB := hBrownian) 1 measurable_brownian v (η - (2 : ℝ) • δ)
  change ‖I (η - (2 : ℝ) • δ)‖ = _ at hn
  rw [hz, norm_zero] at hn
  rw [sub_eq_zero.mp (norm_eq_zero.mp hn.symm)]
  filter_upwards [Lp.coeFn_smul (2 : ℝ) δ, hdelta] with z h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, NNReal.coe_one]

/-- A sale of the stock at one year has expected proceeds of 100 in time-zero bank units.
The discounted-stock integral from the product rule has zero mean. -/
theorem discountedStock_expected_sale :
    (∫ ω, pricingMarket.deflated () 1 ω ∂gaussianLimit) = 100 := by
  let v := stockVol hBrownian measurable_brownian continuous_brownian 1 100 0.2
  let I := itoIntegralCLM hBrownian 1 measurable_brownian v
  have hpred := isStronglyPredictable_discountedDiffusion measurable_brownian continuous_brownian
    100 0.05 0.05 0.2
  have he : Continuous fun s : ℝ≥0 ↦ Real.exp (-0.05 * s) := by fun_prop
  have hv : v =ᵐ[trimMeasureT (μ := gaussianLimit) 1 (natFiltration measurable_brownian)]
      Function.uncurry (fun (s : ℝ≥0) ω ↦
        Real.exp (-0.05 * s) * (0.2 * pathAssets 100 0.05 0.2 brownian () s ω)) := by
    refine (stockVol_ae_eq hBrownian measurable_brownian continuous_brownian 1 100 0.2).mono ?_
    intro z hz
    change v z = Real.exp (-0.05 * z.1) * (0.2 * pathAssets 100 0.05 0.2 brownian () z.1 z.2)
    rw [mul_left_comm, exp_neg_mul_pathAssets]
    exact hz
  have hI := ae_predItoIntegral_eq_itoProcessCLM hBrownian 1 measurable_brownian continuous_brownian
    hpred (ae_of_all _ fun ω ↦ he.continuousOn.mul
      (continuousOn_diffusion_pathAssets continuous_brownian 100 0.05 0.2 1 ω))
    v hv le_rfl
  have hmark : pricingMarket.deflated () 1 =ᵐ[gaussianLimit] fun ω ↦ 100 + I ω := by
    filter_upwards [discounted_pathAssets_solves_sde hBrownian measurable_brownian
      continuous_brownian 1 100 0.05 0.2, hI] with ω hs hi
    have hs' := hs 1 ⟨zero_le, le_rfl⟩
    rw [hi, itoProcessCLM_terminal_eq] at hs'
    dsimp only [pricingMarket, Market.deflated, market]
    rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg, ← neg_mul]
    exact hs'
  rw [integral_congr_ae hmark, integral_add (integrable_const _)
    ((Lp.memLp I).integrable (by norm_num)), integral_const,
    show ∫ ω, I ω ∂gaussianLimit = 0 from
      integral_itoIntegralCLM hBrownian 1 measurable_brownian v]
  simp

/-- In the physical market the 3% excess drift makes a positive contribution to the
one-year discounted wealth of a long-stock strategy. -/
theorem physicalStock_positive_cumulative_drift :
    ∀ᵐ ω ∂gaussianLimit,
      100 + predItoIntegral (μ := gaussianLimit) 1 measurable_brownian
        (isStronglyPredictable_discountedDiffusion measurable_brownian continuous_brownian
          100 0.08 0.05 0.2) 1 ω < physicalMarket.deflated () 1 ω := by
  obtain ⟨_, _, hstock⟩ := physical_longStock_selfFinancing hBrownian measurable_brownian
    continuous_brownian 1 (S_0 := 100) (by norm_num) 0.08 0.05 0.2
  filter_upwards [hstock] with ω hω
  let f (s : ℝ≥0) : ℝ := (0.08 - 0.05) * physicalMarket.deflated () s ω
  have hc : Continuous f := by
    have hS := continuous_pathAssets continuous_brownian 100 0.08 0.2 ω
    have hN : Continuous fun s : ℝ≥0 ↦ Real.exp (0.05 * s) := by fun_prop
    exact continuous_const.mul (hS.div hN fun _ ↦ (Real.exp_pos _).ne')
  have hf (s : ℝ≥0) : 0 < f s := by
    dsimp [f, physicalMarket, Market.deflated, market, pathAssets]
    positivity
  have hpos : 0 < ∫ s in Ioc 0 1, f s ∂timeMeasure := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s ↦ (hf s).le)
      ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)).2 ?_
    rw [show Function.support f = univ from eq_univ_of_forall fun s ↦ (hf s).ne',
      univ_inter, timeMeasure_Ioc]
    norm_num
  have h := hω 1 le_rfl
  change physicalMarket.deflated () 1 ω = 100 + (∫ s in Ioc 0 1, f s ∂timeMeasure) + _ at h
  linarith only [h, hpos]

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
    IsSelfFinancing physicalDynamics scheduledShare.shares (scheduledShare.bankUnits 0) ∧
      ∀ᵐ ω ∂gaussianLimit,
        portfolioValue physicalMarket scheduledShare.shares (scheduledShare.bankUnits 0) 1 ω
          / physicalMarket.numeraire 1 ω = physicalMarket.deflated () 1 ω - 100 := by
  have hT : scheduledShare.time (Fin.last scheduledShare.N) ≤ 1 := by
    change ((1 : ℕ) : ℝ≥0) ≤ 1
    norm_num
  refine ⟨scheduledShare.isSelfFinancing physicalDynamics hT 0, ?_⟩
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
