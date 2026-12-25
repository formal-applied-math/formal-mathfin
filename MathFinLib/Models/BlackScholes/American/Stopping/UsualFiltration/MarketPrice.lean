/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.GeometricBrownianMotion
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.UsualBrownianValue
public import MathFinLib.Pricing.AmericanPrice
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# The no-arbitrage market for the canonical American dividend put

The traded stock reinvests dividends. The exercise payoff takes the ex-dividend spot by
multiplying that total-return asset by `exp (-q * t)`. The completed Wiener measure prices
the market, and the market's American price equals the usual-filtration stopping value.

## Main definitions

* `brownianUsualTotalReturnMarket`: the reinvested stock and money account on the usual filtration.
* `TotalReturnMarket.instPathMeasurableSpace`: the completed Wiener σ-algebra on paths.
* `dividendPutExercisePayoff`: the put payoff on the ex-dividend spot.
* `brownianUsualMarketExerciseBoundary`: the exercise threshold of the market price.

## Main results

* `isMoneyMarket_brownianUsualTotalReturnMarket`: the market is the money market at the rate `r`.
* `brownianUsualAmericanPut_market`: pricing-measure validity and identification of the price.
* `brownianUsualMarketExerciseBoundary_eq`: the market and stopping boundaries agree.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998], §2.5

## Tags

American put, total return, dividends, Black–Scholes, pricing measure, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal

noncomputable section

namespace TotalReturnMarket

/-- The completed Wiener σ-algebra on the coordinate path space. -/
scoped instance instPathMeasurableSpace : MeasurableSpace (ℝ≥0 → ℝ) :=
  completedMeasurableSpace gaussianLimit

end TotalReturnMarket

open scoped TotalReturnMarket

local notation "Wiener" => @completedMeasure (ℝ≥0 → ℝ) MeasurableSpace.pi gaussianLimit

/-- The reinvested stock has risk-neutral drift `r` and the money account is `exp (r * t)`. -/
noncomputable def brownianUsualTotalReturnMarket (S r σ : ℝ) :
    Market Unit (ℝ≥0 → ℝ) where
  P := Wiener
  𝓕 := brownianUsualFiltration
  asset _ t ω := gbmValue S r σ t (brownian t ω)
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ t := by
    have h := (brownian_usual_filtered.stronglyAdapted t).measurable
    simpa [gbmValue, add_comm] using
      ((((h.const_mul σ).const_add ((r - σ ^ 2 / 2) * (t : ℝ))).exp.const_mul S).stronglyMeasurable)
  numeraire_adapted _ := stronglyMeasurable_const

/-- The reinvested-stock market is the money market at the rate `r`: the numéraire is the bank
account `e^{rt}`. -/
theorem isMoneyMarket_brownianUsualTotalReturnMarket (S r σ : ℝ) :
    (brownianUsualTotalReturnMarket S r σ).IsMoneyMarket r :=
  ⟨fun _ _ ↦ rfl⟩

/-- Exercise against the ex-dividend spot obtained from the reinvested stock at date `t`. -/
noncomputable def dividendPutExercisePayoff (K q : ℝ) (t : ℝ≥0) : Payoff Unit :=
  (Payoff.mul (.const (Real.exp (-q * t))) (.obs () t)).put K

/-- The usual Brownian stopping value is the American price under the market's pricing measure. -/
theorem brownianUsualAmericanPut_market (K r q σ S : ℝ) (T : ℝ≥0) :
    let M := brownianUsualTotalReturnMarket S r σ
    M.IsPricingMeasure T M.P ∧
      M.americanPrice M.P (dividendPutExercisePayoff K q) T =
        brownianUsualAmericanPut K r q σ S T := by
  let M := brownianUsualTotalReturnMarket S r σ
  change M.IsPricingMeasure T M.P ∧ _
  constructor
  · apply Market.IsPricingMeasure.of_isEquivProbMeasure
        (show IsEquivProbMeasure Wiener Wiener from ⟨inferInstance, .rfl, .rfl⟩)
    intro i
    have h := martingale_min_of_martingale
      ((brownian_usual_filtered.waldExponential_isMartingale σ).smul S) T
    apply h.congr_ae
      (fun t ↦ (M.stronglyAdapted_deflated i (min t T)).mono (M.𝓕.mono (min_le_left t T)))
    intro t
    filter_upwards with ω
    simp only [Pi.smul_apply, smul_eq_mul, Market.deflated, M, brownianUsualTotalReturnMarket,
      gbmValue]
    rw [mul_div_assoc S, ← Real.exp_sub]
    congr 2
    ring
  · change M.americanPrice M.P (dividendPutExercisePayoff K q) T = _
    rw [Market.americanPrice_eq_stoppingValue, brownianUsualAmericanPut, americanPutValue]
    apply stoppingValue_congr
    intro t _ ω
    have hdef : M.deflator t ω = Real.exp (-r * t) :=
      Market.deflator_of_numeraire_exp (isMoneyMarket_brownianUsualTotalReturnMarket S r σ) t ω
    have hspot : Real.exp (-q * t) * gbmValue S r σ t (brownian t ω) =
        gbmValue S (r - q) σ t (brownian t ω) := by
      simp only [gbmValue]
      rw [mul_left_comm (Real.exp _) S, ← Real.exp_add]
      congr 2
      ring
    rw [Market.exerciseValue, hdef]
    simp only [dividendPutExercisePayoff, Payoff.put, Payoff.eval, scenarioAt, putRewardAt,
      putReward, M, brownianUsualTotalReturnMarket, hspot]

/-- The in-the-money contact boundary of the dividend put in the total-return market. -/
noncomputable def brownianUsualMarketExerciseBoundary (K r q σ : ℝ) (T : ℝ≥0) : ℝ :=
  sSup {S | 0 ≤ S ∧ S ≤ K ∧
    (brownianUsualTotalReturnMarket S r σ).americanPrice
      (brownianUsualTotalReturnMarket S r σ).P (dividendPutExercisePayoff K q) T = K - S}

/-- The contact sets of the usual-filtration market price and stopping value agree. -/
theorem brownianUsualMarketExerciseBoundary_eq (K r q σ : ℝ) (T : ℝ≥0) :
    brownianUsualMarketExerciseBoundary K r q σ T = brownianUsualExerciseBoundary K r q σ T := by
  unfold brownianUsualMarketExerciseBoundary brownianUsualExerciseBoundary exerciseThreshold
    exerciseSet
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq]
  rw [(brownianUsualAmericanPut_market K r q σ S T).2]
  rfl

end
end MathFinLib.BlackScholes.AmericanPut.Stopping
