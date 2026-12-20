/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# CVA and CDS prices in a two-state book

An asset starts at 5 and reveals its value, 8 or 2 with equal probability, on date 1. The
market has zero interest and the asset stays at its revealed value. The fair-coin measure
prices the market through date 2. The book receives the asset value on date 2, pays a fixed 4
on date 2 and receives a coupon of 10 on date 1. Close-out on date 1 follows settlement of
that coupon, giving a mark of 4 or −2. The date-1 expected exposure is 2 and its 95% PFE is 4.

A counterparty defaults on date 1 in one state and survives beyond date 1 in the other, with
recovery one half. The same marginal default distribution gives the same one-period CDS par
spread in both couplings. The time-zero CVA through date 1 is 1 when default coincides with
the positive mark and 0 when default coincides with the negative mark. With an independent
default draw the same book has a CVA of 1/2. With two default clocks, collateral
of 2 held in the high state and 1 posted in the low state, the first-to-default adjustment is
−1/4, consisting of a CVA charge of 1/2 and an own-default benefit of 1/4.

The revealed market, the cashflow constructors, the PFE rule and the CDS leg balance come
from the public library. The two states, cashflows, collateral and default couplings are
illustrative specifications. The adjustment uses the clean mark and full offset of collateral
at close-out, with an inclusive date-1 horizon and zero interest and funding costs.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §§9.1, 24.7 and 25.2 for
  adjustments, derivative credit risk and CDS valuation.
* [A. Pallavicini, D. Perini and D. Brigo, *Funding Valuation Adjustment: a consistent framework
  including CVA, DVA, collateral, netting rules and re-hypothecation*][PallaviciniPeriniBrigo2011],
  §3.3, equations (4)–(5), for discounting at default and the signs of the first-default losses.
  Equation (4) uses a strict pre-maturity cutoff, and (5) covers a broader close-out framework.
-/

@[expose] public section

open MathFinLib MathFinLib.Contracts MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Examples.CounterpartyRisk

/-- The probability of the high exposure state. -/
noncomputable def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The two exposure states have equal mass under the pricing law. -/
noncomputable def sampleQ : Measure Bool := bernoulliMeasure true false half

instance : IsProbabilityMeasure sampleQ := by
  unfold sampleQ
  infer_instance

private theorem sampleSingleton (b : Bool) : sampleQ.real {b} = 1 / 2 := by
  unfold sampleQ
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem half (measurableSet_singleton _)
      (by simp) (by simp)]
    norm_num [half]
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem half (measurableSet_singleton _)
      (by simp) (by simp)]
    norm_num [half]

private theorem sampleIntegral (f : Bool → ℝ) : (∫ ω, f ω ∂sampleQ) =
    f true / 2 + f false / 2 := by
  rw [sampleQ, integral_bernoulliMeasure]
  simp [half, smul_eq_mul]
  ring

private theorem sample_eq_of_ae {f g : Bool → ℝ} (h : f =ᵐ[sampleQ] g) : f = g := by
  funext b
  by_contra hb
  have hzero : sampleQ {ω | ¬ f ω = g ω} = 0 := ae_iff.mp h
  have hsub : ({b} : Set Bool) ⊆ {ω | ¬ f ω = g ω} := by
    intro ω hω
    have heq : ω = b := Set.mem_singleton_iff.mp hω
    exact heq.symm ▸ hb
  have hn : sampleQ {b} = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le
  have hpos := sampleSingleton b
  rw [measureReal_def, hn] at hpos
  norm_num at hpos

/-- The stock value observed on date 1 in each state. -/
def revealedStock (b : Bool) : ℝ := if b then 8 else 2

/-- The stock is quoted at 5 until its value is revealed at time 1. -/
noncomputable def sampleMarket : Market Unit Bool :=
  Market.revealed sampleQ (D := revealedStock) (θ := fun _ ↦ 1)
    Measurable.of_discrete measurable_const 5 0

/-- The original fair-coin law is a pricing measure through the last payment date. -/
theorem sampleMarket_prices : sampleMarket.IsPricingMeasure 2 sampleQ := by
  refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) 2
  by_cases ht : (t : ℝ) < 1
  · rw [show {ω : Bool | (t : ℝ) < (1 : ℝ)} = univ from by simp [ht],
      setIntegral_univ, sampleIntegral, probReal_univ]
    norm_num [revealedStock]
  · simp [ht]

private theorem sampleDeflator (t : ℝ≥0) (ω : Bool) : sampleMarket.deflator t ω = 1 := by
  simp [sampleMarket, Market.deflator, Market.revealed]

private theorem sampleAssetTwo (ω : Bool) : sampleMarket.asset () 2 ω = revealedStock ω := by
  norm_num [sampleMarket, Market.revealed]

/-- The book consists of the floating receipt, its fixed liability, and the date-1 coupon. -/
def sampleTrades : Fin 3 → Contract Unit :=
  ![.pay 2 (.obs () 2), .pay 2 (.const (-4)), .pay 1 (.const 10)]

/-- The net mark comes from the ex-dividend values of the three cashflow contracts. -/
noncomputable def sampleMark : ℝ≥0 → Bool → ℝ :=
  sampleMarket.netExDividendValue sampleQ Finset.univ sampleTrades

private theorem remainingAfterCoupon :
    (∑ i : Fin 3, sampleMarket.remainingPV 1 (sampleTrades i)) =
      fun b ↦ revealedStock b - 4 := by
  funext b
  rw [Finset.sum_apply, Fin.sum_univ_three]
  norm_num [sampleTrades, Market.remainingPV, HasCashflows.remainingPV, Contract.pathPV_pay,
    Payoff.eval, scenarioAt, sampleDeflator, sampleAssetTwo, sub_eq_add_neg]

/-- Close-out on date 1 uses the future floating receipt and liability. The coupon payable
on date 1 has already been settled. -/
theorem afterCouponMark : sampleMark 1 = fun b ↦ if b then 4 else -2 := by
  have hh := Market.deflator_mul_netExDividendValue_ae_eq_condExp (M := sampleMarket)
    (Q := sampleQ) Finset.univ sampleTrades 1 (fun _ _ ↦ Integrable.of_finite)
  have hm : StronglyMeasurable[sampleMarket.𝓕 1]
      (∑ i : Fin 3, sampleMarket.remainingPV 1 (sampleTrades i)) := by
    change StronglyMeasurable[Market.dateFiltration Bool 1 1]
      (∑ i : Fin 3, sampleMarket.remainingPV 1 (sampleTrades i))
    rw [Market.dateFiltration_of_not_lt (lt_irrefl _)]
    exact Measurable.of_discrete.stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (sampleMarket.𝓕.le 1) hm Integrable.of_finite,
    remainingAfterCoupon] at hh
  apply sample_eq_of_ae
  filter_upwards [hh] with b hb
  change sampleMarket.deflator 1 b * sampleMark 1 b = revealedStock b - 4 at hb
  rw [sampleDeflator, one_mul] at hb
  rw [hb]
  cases b <;> norm_num [revealedStock]

/-- After settlement on the last payment date the book has zero net mark. -/
theorem afterMaturityMark : sampleMark 2 = 0 := by
  refine Market.netExDividendValue_eq_zero_of_dates_le Finset.univ sampleTrades 2 ?_
  intro i _ b p hp
  fin_cases i <;>
    simp [sampleTrades, HasCashflows.cashflows, Contract.cashflows] at hp <;>
    subst p <;> norm_num

/-- The collateral posted using the initial mark is known on date 1, and the deflated
residual exposure on that date remains integrable. -/
theorem laggedCollateral_knownAndIntegrable :
    StronglyMeasurable[sampleMarket.𝓕 1] (sampleMark (1 - 1)) ∧
      Integrable (fun b ↦ sampleMarket.deflator 1 b *
        CVA.collateralizedExposure sampleMark 1 1 b) sampleQ :=
  ⟨Market.stronglyMeasurable_lagged_netExDividendValue Finset.univ sampleTrades 1 1,
    Market.integrable_deflator_mul_collateralizedExposure Finset.univ sampleTrades 1 1
      (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite⟩

/-- Date-1 expected exposure is 2 and satisfies the netting bound over the three trades. -/
theorem expectedExposure_afterCoupon :
    CVA.expectedExposure (fun t ↦ sampleMark t.toNNReal) sampleQ 1 = 2 ∧
    CVA.expectedExposure (fun t ↦ sampleMark t.toNNReal) sampleQ 1 ≤
      ∑ i : Fin 3, CVA.expectedExposure
        (fun t ↦ sampleMarket.exDividendPriceAt sampleQ t.toNNReal (sampleTrades i)) sampleQ 1 := by
  constructor
  · rw [CVA.expectedExposure, ← NNReal.coe_one, Real.toNNReal_coe, afterCouponMark, sampleIntegral]
    norm_num
  · exact Market.expectedExposure_netExDividendValue_le (M := sampleMarket)
      Finset.univ sampleTrades 1 (fun _ _ ↦ Integrable.of_finite)

private theorem confidence : (19 / 20 : ℝ) ∈ Ioo 0 1 := by norm_num

private theorem markVaR : valueAtRisk (sampleMark 1) sampleQ (19 / 20) = 4 := by
  rw [afterCouponMark, valueAtRisk_eq_iff Measurable.of_discrete.aemeasurable confidence]
  constructor
  · rw [show {b : Bool | (if b then (4 : ℝ) else -2) ≤ 4} = univ from by
      ext b
      cases b <;> norm_num, probReal_univ]
    norm_num
  · intro x hx
    have hs : {b : Bool | (if b then (4 : ℝ) else -2) ≤ x} ⊆ {false} := by
      intro b hb
      cases b
      · simp
      · exact (hx.not_ge hb).elim
    exact (measureReal_mono hs).trans_lt (by rw [sampleSingleton]; norm_num)

/-- The book's 95% potential future exposure on date 1 is 4. -/
theorem potentialFutureExposure_afterCoupon :
    CVA.potentialFutureExposure (fun t ↦ sampleMark t.toNNReal) sampleQ 1 (19 / 20) = 4 := by
  rw [CVA.potentialFutureExposure_eq_max Measurable.of_discrete.aemeasurable confidence,
    ← NNReal.coe_one, Real.toNNReal_coe, markVaR]
  norm_num

/-- One unit of fixed collateral lowers this date's 95% potential future exposure to 3. -/
theorem potentialFutureExposure_withCollateral :
    CVA.potentialFutureExposure (fun t b ↦ sampleMark t.toNNReal b - 1)
      sampleQ 1 (19 / 20) = 3 := by
  have h := Market.potentialFutureExposure_netExDividendValue_sub_const (M := sampleMarket)
    (Q := sampleQ) (ν := sampleQ) Finset.univ sampleTrades 1 1 confidence
  change CVA.potentialFutureExposure (fun t b ↦ sampleMark t.toNNReal b - 1)
    sampleQ 1 (19 / 20) = max (valueAtRisk (sampleMark 1) sampleQ (19 / 20) - 1) 0 at h
  rw [h, markVaR]
  norm_num

/-- At issue the book has value 11. After one unit of collateral, its EE and
interior-level PFE are both 10 under any scenario probability law. The information is
trivial at issue, so absolute continuity on that information holds even for stressed laws. -/
theorem exposureAtIssue_all_scenario_laws (ν : Measure Bool) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : α ∈ Ioo 0 1) :
    CVA.expectedExposure (fun t b ↦ sampleMark t.toNNReal b - 1) ν 0 = 10 ∧
      CVA.potentialFutureExposure (fun t b ↦ sampleMark t.toNNReal b - 1) ν 0 α = 10 := by
  have hF : sampleMarket.𝓕 0 = ⊥ := Market.dateFiltration_of_lt (zero_lt_one : (0 : ℝ≥0) < 1)
  have hSets (A : Set Bool) (hA : MeasurableSet[sampleMarket.𝓕 0] A) :
      A = univ ∨ A = ∅ := by
    rw [hF] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hAC : ν.trim (sampleMarket.𝓕.le 0) ≪ sampleQ.trim (sampleMarket.𝓕.le 0) := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hn ↦ ?_
    rcases hSets A hA with rfl | rfl
    · rw [trim_measurableSet_eq (sampleMarket.𝓕.le 0) hA, measure_univ] at hn
      exact (one_ne_zero hn).elim
    · simp
  have hr : (fun b ↦ ∑ i : Fin 3, sampleMarket.remainingPV 0 (sampleTrades i) b) =
      fun b ↦ revealedStock b + 6 := by
    funext b
    rw [Fin.sum_univ_three]
    norm_num [sampleTrades, Market.remainingPV, HasCashflows.remainingPV, Contract.pathPV_pay,
      Payoff.eval, scenarioAt, sampleDeflator, sampleAssetTwo]
    ring
  have hMoments (A : Set Bool) (hA : MeasurableSet[sampleMarket.𝓕 0] A) :
      (∫ b in A, sampleMarket.deflator 0 b * 11 ∂sampleQ) =
        ∫ b in A, ∑ i : Fin 3, sampleMarket.remainingPV 0 (sampleTrades i) b ∂sampleQ := by
    rcases hSets A hA with rfl | rfl
    · simp only [setIntegral_univ, sampleDeflator, one_mul]
      rw [hr, sampleIntegral, sampleIntegral]
      norm_num [revealedStock]
    · simp
  have h := Market.exposureMeasures_netExDividendValue_eq_of_setIntegral_eq
    (M := sampleMarket) (ν := ν) Finset.univ sampleTrades 0 hAC
    (fun _ _ ↦ Integrable.of_finite) (W := fun _ ↦ 11) measurable_const (integrable_const 11)
    Integrable.of_finite hMoments 1 α
  have hEE : CVA.expectedExposure (fun t b ↦ sampleMark t.toNNReal b - 1) ν 0 =
      CVA.expectedExposure (fun _ _ ↦ 11 - 1) ν 0 := by
    simpa only [sampleMark, NNReal.coe_zero] using h.2.1
  have hPFE : CVA.potentialFutureExposure (fun t b ↦ sampleMark t.toNNReal b - 1) ν 0 α =
      CVA.potentialFutureExposure (fun _ _ ↦ 11 - 1) ν 0 α := by
    simpa only [sampleMark, NNReal.coe_zero] using h.2.2
  constructor
  · rw [hEE, CVA.expectedExposure, integral_const, probReal_univ]
    norm_num
  · rw [hPFE, CVA.potentialFutureExposure]
    have he : (fun _ : Bool ↦ max ((11 : ℝ) - 1) 0) = fun _ ↦ 10 := by
      funext b
      norm_num
    rw [he]
    exact valueAtRisk_const 10 hα

/-- The counterparty defaults at 1 in the chosen state and survives past maturity otherwise. -/
def defaultAt (state b : Bool) : ℝ≥0 := if b = state then 1 else 3

/-- Both couplings have the same marginal credit survival curve. -/
noncomputable def sampleSurvival (t : ℝ) : ℝ := if t < 1 then 1 else if t < 3 then 1 / 2 else 0

/-- The default-time law is fixed while the state associated with date-1 default changes. -/
theorem sampleDefaultMarginal (state : Bool) (t : ℝ) :
    sampleQ.real {b | (defaultAt state b : ℝ) ≤ t} = 1 - sampleSurvival t := by
  by_cases h1 : t < 1
  · have h3 : t < 3 := h1.trans (by norm_num)
    rw [show {b | (defaultAt state b : ℝ) ≤ t} = ∅ from by
      ext b
      by_cases h : b = state <;> simp [defaultAt, h, h1.not_ge, h3.not_ge]]
    simp [sampleSurvival, h1]
  · by_cases h3 : t < 3
    · rw [show {b | (defaultAt state b : ℝ) ≤ t} = {state} from by
        ext b
        by_cases h : b = state <;> simp [defaultAt, h, le_of_not_gt h1, h3.not_ge],
        sampleSingleton]
      norm_num [sampleSurvival, h1, h3]
    · rw [show {b | (defaultAt state b : ℝ) ≤ t} = univ from by
        ext b
        by_cases h : b = state <;> simp [defaultAt, h, le_of_not_gt h1, le_of_not_gt h3],
        probReal_univ]
      simp [sampleSurvival, h1, h3]

private theorem sampleAnnuity :
    cdsAnnuityGrid (fun _ ↦ 1) sampleSurvival (fun n ↦ n) 1 = 1 / 2 := by
  norm_num [cdsAnnuityGrid, Finset.sum_range_one, sampleSurvival]

private theorem sampleSpread :
    cdsParSpreadGrid (fun _ ↦ 1) sampleSurvival (fun n ↦ n) (1 / 2) 1 = 1 / 2 := by
  norm_num [cdsParSpreadGrid, sampleAnnuity, cdsLossesGrid, Finset.sum_range_one, sampleSurvival]

/-- With half recovery and half probability of default on date 1, the unique fair CDS
premium is 1/2 per unit notional for the unit accrual period. -/
theorem fairCDS (state : Bool) (spread : ℝ) :
    (cdsBuyer (fun n ↦ n) spread (1 / 2) 1).value sampleQ (fun _ _ ↦ 1)
      (defaultIndicator fun b ↦ (defaultAt state b : ℝ)) = 0 ↔ spread = 1 / 2 := by
  rw [value_cdsBuyer_eq_zero_iff (S := sampleSurvival) Measurable.of_discrete
    (fun t ↦ sampleDefaultMarginal state t) _ _ _ _ _ (by rw [sampleAnnuity]; norm_num),
    sampleSpread]

private theorem default_eq_one (state b : Bool) :
    defaultAt state b ≤ 1 → defaultAt state b = 1 := by
  by_cases h : b = state <;> norm_num [defaultAt, h]

private theorem sampleDefaultValue (state : Bool) :
    CVA.valueOfDefaultLoss sampleQ sampleMarket.deflator sampleMark (defaultAt state) 1 (1 / 2) =
      if state then 1 else 0 := by
  have hL : MemLp (fun b ↦ (1 : ℝ) * max (sampleMark 1 b) 0) 2 sampleQ :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 4 (ae_of_all _ fun b ↦ by
      cases b <;> norm_num [afterCouponMark])
  have h := CVA.valueOfDefaultLoss_eq_cdsParSpread_add_covariance (D := fun _ ↦ 1)
    (V := sampleMark) (T := 1) (fun n ↦ n) (by norm_num) (by norm_num) (by norm_num) (1 / 2)
    (τ := defaultAt state) Measurable.of_discrete (ae_of_all _ (default_eq_one state))
    (fun t ↦ sampleDefaultMarginal state t) (by rw [sampleAnnuity]; norm_num) hL
  have hLGD : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hLGD, sampleSpread, sampleAnnuity, NNReal.coe_one, expectedExposure_afterCoupon.1] at h
  rw [show sampleMarket.deflator = fun _ _ ↦ 1 from funext fun t ↦ funext (sampleDeflator t), h]
  have hpos : (fun b ↦ (1 : ℝ) * max (sampleMark 1 b) 0) =
      fun b ↦ 4 * ({true} : Set Bool).indicator 1 b := by
    funext b
    cases b <;> norm_num [afterCouponMark, indicator]
  have hdate : {b | defaultAt state b = 1} = {state} := by
    ext b
    by_cases h : b = state <;> norm_num [defaultAt, h]
  rw [hpos, hdate, covariance_const_mul_left, covariance_indicator_one
    (measurableSet_singleton _) (measurableSet_singleton _), sampleSingleton, sampleSingleton]
  cases state
  · rw [show ({true} : Set Bool) ∩ {false} = ∅ from by
      ext b
      cases b <;> simp]
    norm_num
  · rw [inter_self, sampleSingleton]
    norm_num

/-- The same book and default-time distribution give different CVAs. The CDS par spread is
unchanged, while the relation between default and the book's mark changes. -/
theorem cva_same_marginals_different_coupling :
    (∀ t : ℝ, sampleQ.real {b | (defaultAt true b : ℝ) ≤ t} =
      sampleQ.real {b | (defaultAt false b : ℝ) ≤ t}) ∧
    CVA.valueOfDefaultLoss sampleQ sampleMarket.deflator sampleMark (defaultAt true) 1 (1 / 2) = 1 ∧
    CVA.valueOfDefaultLoss sampleQ sampleMarket.deflator sampleMark
      (defaultAt false) 1 (1 / 2) = 0 :=
  ⟨fun t ↦ (sampleDefaultMarginal true t).trans (sampleDefaultMarginal false t).symm,
    sampleDefaultValue true, sampleDefaultValue false⟩

/-- Drawing the same default time independently of the book gives CVA of 1/2.
This product-law valuation uses the library's existing independent CVA. -/
theorem independent_cva_afterCoupon :
    CVA.valueOfDefaultLoss (sampleQ.prod sampleQ) (fun _ _ ↦ 1)
      (fun t p ↦ sampleMark t p.1) (fun p ↦ defaultAt true p.2) 1 (1 / 2) = 1 / 2 := by
  have h := CVA.valueOfDefaultLoss_prod (ν := sampleQ) (μ := sampleQ)
    (fun _ ↦ 1) (fun s b ↦ sampleMark s.toNNReal b)
    (fun b ↦ (defaultAt true b : ℝ)) 1 (1 / 2)
  simp only [Real.toNNReal_coe] at h
  rw [h, CVA.cva_eq_integral _ _ _ _ _ (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
  rw [integral_prod_symm _ Integrable.of_finite]
  have hinner (b : Bool) :
      (∫ w, (Iic ((1 : ℝ≥0) : ℝ)).indicator (fun _ ↦ 1) (defaultAt true b : ℝ) *
        max (sampleMark ((defaultAt true b : ℝ)).toNNReal w) 0 ∂sampleQ) =
        if b then 2 else 0 := by
    cases b <;> norm_num [defaultAt, indicator, afterCouponMark, sampleIntegral]
  simp_rw [hinner]
  rw [sampleIntegral]
  norm_num

/-- The signed collateral available from date 1 on is 2 received or 1 posted. -/
noncomputable def sampleMargin (t : ℝ≥0) (b : Bool) : ℝ :=
  if 1 ≤ t then (if b then 2 else -1) else 0

/-- With counterparty default in the high state and bank default in the low state,
the first-to-default adjustment after offset of collateral is −1/4. -/
theorem bilateral_afterCollateral :
    sampleMarket.counterpartyCloseout sampleQ Finset.univ sampleTrades sampleMargin
      (defaultAt false) (defaultAt true) 1 (1 / 2) (1 / 2) = -1 / 4 := by
  rw [Market.counterpartyCloseout_eq_grid (M := sampleMarket) Finset.univ sampleTrades sampleMargin
    (τBank := defaultAt false) (τCP := defaultAt true) (T := 1) (1 / 2) (1 / 2) {1}
    Measurable.of_discrete Measurable.of_discrete
    (fun _ ht ↦ (Finset.mem_singleton.mp ht).le)
    (ae_of_all _ fun _ h ↦ Finset.mem_singleton.mpr (default_eq_one false _ h))
    (ae_of_all _ fun _ h ↦ Finset.mem_singleton.mpr (default_eq_one true _ h))
    (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)]
  have hBank : {b | defaultAt false b = 1 ∧ defaultAt false b < defaultAt true b} = {false} := by
    ext b
    cases b <;> norm_num [defaultAt]
  have hCP : {b | defaultAt true b = 1 ∧ defaultAt true b < defaultAt false b} = {true} := by
    ext b
    cases b <;> norm_num [defaultAt]
  rw [Finset.sum_singleton, Finset.sum_singleton, hBank, hCP]
  simp_rw [← integral_indicator (measurableSet_singleton _), sampleIntegral]
  have hmark : sampleMarket.netExDividendValue sampleQ Finset.univ sampleTrades 1 =
      fun b ↦ if b then 4 else -2 := afterCouponMark
  norm_num [sampleDeflator, sampleMargin, hmark, indicator]

/-- With bank default after the horizon and zero collateral, the signed adjustment
is the charge of 1 for the high-exposure counterparty default. -/
theorem unilateral_when_bank_survives :
    sampleMarket.counterpartyCloseout sampleQ Finset.univ sampleTrades 0
      (fun _ ↦ 2) (defaultAt true) 1 (1 / 2) (1 / 2) = -1 := by
  rw [Market.counterpartyCloseout_eq_neg_unilateral_of_no_bank_default _ _ _ _ _
    (ae_of_all _ fun _ ↦ by norm_num), sub_zero]
  change -CVA.valueOfDefaultLoss sampleQ sampleMarket.deflator sampleMark
    (defaultAt true) 1 (1 / 2) = -1
  rw [sampleDefaultValue]
  norm_num

end MathFinLib.Examples.CounterpartyRisk
