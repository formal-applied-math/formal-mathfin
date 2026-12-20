/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DynamicValue
public import MathFinLib.Risk.ExposureMeasures
public import MathFinLib.Risk.CollateralizedExposureBrownian

/-!
# Exposure of a finite book of dated cashflow contracts

The signed mark of a netting set is the sum of the clean ex-dividend values of its trades.
Each trade is a claim with `HasCashflows` semantics and can have signed payments. The date
convention is after settlement of any payments due on the valuation date. The exposure is the
positive part of the **sum** of the marks. The existing expected exposure and potential future
exposure take a separate scenario law, which can be the pricing law or a risk measurement law.

## Main definitions

* `Market.netExDividendValue`: the clean signed mark of a finite set of trades under `Q`.

## Main results

* `Market.deflator_mul_netExDividendValue_ae_eq_condExp`: the deflated mark is the
  conditional value of the aggregate remaining payments.
* `Market.integrable_deflator_mul_netExDividendValue`: integrable remaining cashflows
  give integrable deflated marks.
* `Market.expectedExposure_netExDividendValue_le`: netting gives the expected exposure
  inequality for actual trades.
* `Market.potentialFutureExposure_netExDividendValue_sub_const`: the PFE of a book
  after a fixed collateral offset.
* `Market.integrable_deflator_mul_collateralizedExposure`: integrability of the
  discounted exposure after collateral based on an earlier mark.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  Theorem 2.4.8.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24, on close-out netting
  and collateral.

## Tags

contract valuation, netting, expected exposure, potential future exposure, collateral,
ex-dividend price, MSC 91G40, JEL G32
-/

@[expose] public section

namespace MathFinLib.Market

open Contracts MeasureTheory Set
open scoped NNReal

variable {ι Ω C κ : Type*} {mΩ : MeasurableSpace Ω} [HasCashflows ι C]
  {M : Market ι Ω} {Q ν : Measure Ω}

/-- Signed ex-dividend mark of a finite book at a common date under one valuation law. -/
noncomputable def netExDividendValue (M : Market ι Ω) (Q : Measure Ω)
    (book : Finset κ) (trade : κ → C) (t : ℝ≥0) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ book, M.exDividendPriceAt Q t (trade i) ω

/-- The mark of a book is measurable in the information at the valuation date. -/
theorem stronglyMeasurable_netExDividendValue (book : Finset κ) (trade : κ → C) (t : ℝ≥0) :
    StronglyMeasurable[M.𝓕 t] (M.netExDividendValue Q book trade t) := by
  have h : M.netExDividendValue Q book trade t =
      ∑ i ∈ book, M.exDividendPriceAt Q t (trade i) := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [h]
  exact Finset.stronglyMeasurable_sum _ fun _ _ ↦ stronglyMeasurable_exDividendPriceAt t

/-- The deflated net mark equals the conditional expectation of the aggregate deflated
payments strictly after the date. -/
theorem deflator_mul_netExDividendValue_ae_eq_condExp (book : Finset κ) (trade : κ → C)
    (t : ℝ≥0) (hint : ∀ i ∈ book, Integrable (M.remainingPV t (trade i)) Q) :
    (fun ω ↦ M.deflator t ω * M.netExDividendValue Q book trade t ω) =ᵐ[Q]
      Q[∑ i ∈ book, M.remainingPV t (trade i) | M.𝓕 t] := by
  filter_upwards [condExp_finsetSum hint (M.𝓕 t)] with ω hω
  rw [hω, Finset.sum_apply, netExDividendValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    congrFun (deflator_mul_exDividendPriceAt (M := M) (Q := Q) (c := trade i) t) ω

/-- Integrable deflated remaining payments imply an integrable **deflated** book value,
even with a stochastic numéraire. -/
theorem integrable_deflator_mul_netExDividendValue (book : Finset κ) (trade : κ → C)
    (t : ℝ≥0) (hint : ∀ i ∈ book, Integrable (M.remainingPV t (trade i)) Q) :
    Integrable (fun ω ↦ M.deflator t ω * M.netExDividendValue Q book trade t ω) Q :=
  integrable_condExp.congr (deflator_mul_netExDividendValue_ae_eq_condExp book trade t hint).symm

/-- Once all payments have settled, every trade and hence the net mark is zero. -/
theorem netExDividendValue_eq_zero_of_dates_le (book : Finset κ) (trade : κ → C)
    (t : ℝ≥0)
    (ht : ∀ i ∈ book, ∀ ω, ∀ p ∈ HasCashflows.cashflows (trade i) (scenarioAt M.asset ω), p.1 ≤ t) :
    M.netExDividendValue Q book trade t = 0 := by
  funext ω
  exact Finset.sum_eq_zero fun i hi ↦ congrFun (exDividendPriceAt_eq_zero_of_dates_le (M := M)
    (Q := Q) (c := trade i) t (ht i hi)) ω

/-- Expected exposure after netting is bounded by the sum of the individual expected
exposures. The undiscounted marks must be integrable under the exposure law `ν`. -/
theorem expectedExposure_netExDividendValue_le (book : Finset κ) (trade : κ → C)
    (t : ℝ≥0) (hint : ∀ i ∈ book, Integrable (M.exDividendPriceAt Q t (trade i)) ν) :
    CVA.expectedExposure (fun s ↦ M.netExDividendValue Q book trade s.toNNReal) ν t ≤
      ∑ i ∈ book, CVA.expectedExposure
        (fun s ↦ M.exDividendPriceAt Q s.toNNReal (trade i)) ν t := by
  simpa only [CVA.expectedExposure, Real.toNNReal_coe, netExDividendValue] using
    CVA.integral_posPart_finsetSum_le book hint

/-- PFE after a fixed collateral offset is the positive part of the book's mark quantile
less the collateral. The quantile is taken under the scenario law `ν`. -/
theorem potentialFutureExposure_netExDividendValue_sub_const [IsProbabilityMeasure ν]
    (book : Finset κ) (trade : κ → C) (t : ℝ≥0) (margin : ℝ) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    CVA.potentialFutureExposure
      (fun s ω ↦ M.netExDividendValue Q book trade s.toNNReal ω - margin) ν t α =
      max (valueAtRisk (M.netExDividendValue Q book trade t) ν α - margin) 0 := by
  have hm : Measurable (M.netExDividendValue Q book trade t) :=
    ((M.stronglyMeasurable_netExDividendValue (Q := Q) book trade t).mono (M.𝓕.le t)).measurable
  rw [CVA.potentialFutureExposure_eq_max (by simpa using (hm.sub_const margin).aemeasurable) hα,
    Real.toNNReal_coe]
  rw [sub_eq_add_neg]
  congr 1
  simpa only [sub_eq_add_neg] using valueAtRisk_add_const hm.aemeasurable hα (-margin)

/-- The deflated positive residual of the book is integrable when the deflated collateral
and remaining payments are integrable. Here `margin` is signed collateral in date-`t` units. -/
theorem integrable_deflator_mul_positiveResidual (book : Finset κ) (trade : κ → C) (t : ℝ≥0)
    {margin : Ω → ℝ} (hint : ∀ i ∈ book, Integrable (M.remainingPV t (trade i)) Q)
    (hm : Integrable (fun ω ↦ M.deflator t ω * margin ω) Q) :
    Integrable (fun ω ↦
      M.deflator t ω * max (M.netExDividendValue Q book trade t ω - margin ω) 0) Q := by
  have h := (M.integrable_deflator_mul_netExDividendValue book trade t hint).sub hm
  refine h.pos_part.congr (ae_of_all _ fun ω ↦ ?_)
  change max (M.deflator t ω * M.netExDividendValue Q book trade t ω -
    M.deflator t ω * margin ω) 0 =
      M.deflator t ω * max (M.netExDividendValue Q book trade t ω - margin ω) 0
  rw [← mul_sub, mul_max_of_nonneg _ _ (M.deflator_pos t ω).le, mul_zero]

/-- A collateral call based on the earlier mark is known at the close-out date. For
dates earlier than the lag, truncated subtraction sets the collateral date to zero. -/
theorem stronglyMeasurable_lagged_netExDividendValue (book : Finset κ) (trade : κ → C) (Δ t : ℝ≥0) :
    StronglyMeasurable[M.𝓕 t] (M.netExDividendValue Q book trade (t - Δ)) :=
  (M.stronglyMeasurable_netExDividendValue book trade (t - Δ)).mono (M.𝓕.mono tsub_le_self)

/-- Lagged collateral uses the earlier signed mark, deflated at the close-out date.
Its integrability is explicit because the deflator at the earlier date can differ. -/
theorem integrable_deflator_mul_collateralizedExposure (book : Finset κ) (trade : κ → C)
    (Δ t : ℝ≥0) (hint : ∀ i ∈ book, Integrable (M.remainingPV t (trade i)) Q)
    (hm : Integrable (fun ω ↦ M.deflator t ω * M.netExDividendValue Q book trade (t - Δ) ω) Q) :
    Integrable (fun ω ↦ M.deflator t ω *
      CVA.collateralizedExposure (M.netExDividendValue Q book trade) Δ t ω) Q :=
  M.integrable_deflator_mul_positiveResidual book trade t hint hm

end MathFinLib.Market
