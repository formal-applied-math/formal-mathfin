/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib

/-!
# Using the library: a Black–Scholes market with every hypothesis discharged

The sample Black–Scholes market comes with a pricing measure and the price of a one-year
at-the-money call. The driver is BrownianMotion's canonical Brownian motion on path space
(`ProbabilityTheory.brownian` under `gaussianLimit`), and every numerical side condition is
checked by `norm_num`.

1. The market (`sampleMarket`): spot `100`, physical drift `8%`, rate `5%`, volatility `20%`, the
   information of the Brownian motion, and the money market as numéraire
   (`MathFinLib.Contracts.BlackScholes.market`).
2. The pricing measure (`sampleQ`): the Girsanov measure of the market price of risk
   `(8% − 5%)/20%` at a one-year horizon.
3. `sampleMarket_checked` computes the call price under `sampleQ` using the rate `5%` in `d₁`
   and `d₂`. Every pricing measure gives this same value.
4. The continuous market admits an equivalent local martingale law at every compact horizon.
   At one year `sampleQ` supplies such a law and certifies no free lunch with vanishing risk.
5. A digital paying one money market unit when the stock finishes above `100` admits bounded
   replication at its event probability under `sampleQ`. Its physical probability is at least
   one half and zero initial capital cannot cover it. At the sample inputs the call's
   time-to-maturity sensitivity exceeds the carry term of the pricing PDE.
6. Two calls struck at `100`, paying at six months and at one year, are financed by the sum of
   their values and one admissible gain. Between the two dates the account is the discounted
   first payoff plus the discounted value of the second call.
7. The same stock with its drift equal to the rate `5%` is a stock-price model under its own law, so
   its calls have an implied volatility at all large strikes, and there it is the volatility `20%`.

## What the library supplies

* `MathFinLib.Contracts.BlackScholes.market`, `isPricingMeasure_constGirsanovMeasure`,
  `price_europeanCall_of_isPricingMeasure`: the market, its Girsanov pricing measure and the call
  formula under every pricing measure.
* `ProbabilityTheory.isBrownianReal_brownian`, `measurable_brownian` and `continuous_brownian`
  supply the path-space Brownian motion.

## Scope

The model has one stock with constant drift, rate and volatility, without dividends or
transaction costs. The continuous FTAP conclusions use the localized gains on the closed
trading interval, and bounded replication uses limits with a common wealth bound.

## Source

The shape of the file follows the binomial example
(`MathFinLibExamples/Applications/BinomialTree.lean`).
The numbers are illustrative.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open MathFinLib.Market

namespace MathFinLib.Examples.BlackScholesMarket

/-- The sample market: spot `100`, physical drift `8%`, rate `5%`, volatility `20%`, driven by the
canonical Brownian motion. -/
noncomputable def sampleMarket : Market Unit (ℝ≥0 → ℝ) :=
  market gaussianLimit measurable_brownian 100 0.08 0.05 0.2

/-- The Girsanov measure of the market price of risk `(8% − 5%)/20%` at a one-year horizon. -/
noncomputable def sampleQ : Measure (ℝ≥0 → ℝ) :=
  constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian
    ((0.08 - 0.05) / 0.2) 1

/-- **The sample market, checked**: `sampleQ` is a pricing measure up to one year, and under it the
one-year call struck at `100` is worth the Black–Scholes formula at the rate `5%`. -/
theorem sampleMarket_checked :
    sampleMarket.IsPricingMeasure 1 sampleQ ∧
      sampleMarket.price sampleQ (europeanCall 100 1)
        = 100 * Phi (bsd1 100 100 0.05 0.2 (1 : ℝ≥0))
          - 100 * Real.exp (-0.05 * (1 : ℝ≥0)) * Phi (bsd2 100 100 0.05 0.2 (1 : ℝ≥0)) :=
  ⟨isPricingMeasure_constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal
      measurable_brownian (by norm_num) le_rfl,
    price_europeanCall_constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal
      measurable_brownian le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Every pricing measure gives the sample one-year call the same value as the Girsanov law. -/
theorem sampleMarket_call_price_agreement {Q : Measure (ℝ≥0 → ℝ)}
    (hQ : sampleMarket.IsPricingMeasure 1 Q) :
    sampleMarket.price Q (europeanCall 100 1) =
      sampleMarket.price sampleQ (europeanCall 100 1) := by
  have h : sampleMarket.price Q (europeanCall 100 1) = bsCallFormula 100 0.05 0.2 100 1 :=
    price_europeanCall_of_isPricingMeasure isBrownianReal_brownian.toIsPreBrownianReal
      measurable_brownian continuous_brownian (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hQ
  exact h.trans (by
    simpa only [bsCallFormula, NNReal.coe_one, neg_mul] using sampleMarket_checked.2.symm)

private theorem sampleMarket_continuousOn (T : ℝ≥0) (i : Unit) (ω : ℝ≥0 → ℝ) :
    ContinuousOn (fun t ↦ sampleMarket.deflated i t ω) (Icc 0 T) :=
  continuousOn_deflated_market measurable_brownian continuous_brownian i ω

private theorem sampleMarket_continuous (T : ℝ≥0) (i : Unit) (ω : ℝ≥0 → ℝ) :
    Continuous (fun t : Icc 0 T ↦ sampleMarket.deflated i t ω) :=
  continuousOn_iff_continuous_domRestrict.mp (sampleMarket_continuousOn T i ω)

/-- The sample parameters admit a local pricing law on every compact trading horizon. -/
theorem sampleMarket_localPricingLaws_nonempty (T : ℝ≥0) :
    (sampleMarket.localPricingLaws T).Nonempty :=
  ⟨constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian
    ((0.08 - 0.05) / 0.2) T, by
    have hQ : sampleMarket.IsPricingMeasure T
        (constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian
          ((0.08 - 0.05) / 0.2) T) :=
      isPricingMeasure_constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal
        measurable_brownian (by norm_num) le_rfl
    exact hQ.mem_localPricingLaws (sampleMarket_continuousOn T)
      (isEquivProbMeasure_constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal
        measurable_brownian ((0.08 - 0.05) / 0.2) T)⟩

/-- The one-year digital above strike 100 cannot be covered for free even by admissible
limits of trading gains. It pays on at least half the paths under the physical law. -/
theorem sampleMarket_digital_requires_capital :
    let A := {ω | 100 < sampleMarket.asset () 1 ω}
    1 / 2 ≤ gaussianLimit.real A ∧
      ¬ Covered (sampleMarket.intervalFiltration 1) gaussianLimit
        (sampleMarket.continuousGains 1) (A.indicator fun _ ↦ (1 : ℝ)) := by
  intro A
  have hprob : 1 / 2 ≤ gaussianLimit.real A := by
    have hsub : {ω | 0 ≤ brownian 1 ω} ⊆ A := by
      intro ω hω
      change 0 ≤ brownian 1 ω at hω
      change (100 : ℝ) < 100 * Real.exp ((0.08 - 0.2 ^ 2 / 2) * ((1 : ℝ≥0) : ℝ)
        + 0.2 * brownian 1 ω)
      apply lt_mul_of_one_lt_right (by norm_num)
      refine Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr ?_)
      rw [NNReal.coe_one]
      linarith
    refine le_trans ?_ (measureReal_mono hsub)
    rw [measureReal_def, show gaussianLimit {ω | 0 ≤ brownian 1 ω} =
        gaussianReal 0 1 (Ici 0) from
      (isBrownianReal_brownian.hasLaw_eval 1).measure_eq (p := fun x ↦ 0 ≤ x) measurableSet_Ici,
      gaussianReal_Ici_eq_ofReal_Phi one_ne_zero, sub_self, zero_div, Phi_zero,
      ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hprob, fun h ↦ ?_⟩
  have ha : MeasurableSet A := sampleMarket.𝓕.le 1 _
    ((sampleMarket.asset_adapted () 1).measurable measurableSet_Ioi)
  have hn : NoFreeLunchVanishingRisk (sampleMarket.intervalFiltration 1) gaussianLimit
      (sampleMarket.continuousGains 1) :=
    BlackScholes.noFreeLunchVanishingRisk isBrownianReal_brownian.toIsPreBrownianReal
      measurable_brownian continuous_brownian (by norm_num)
  rw [measureReal_def, hn.noCoveredEvent A ha h, ENNReal.toReal_zero] at hprob
  norm_num at hprob

/-- At one year the constructed Girsanov law itself certifies no free lunch with vanishing risk. -/
theorem sampleMarket_noFreeLunch_checked :
    sampleQ ∈ sampleMarket.localPricingLaws 1 ∧
      NoFreeLunchVanishingRisk (sampleMarket.intervalFiltration 1) gaussianLimit
        (sampleMarket.continuousGains 1) := by
  have hQ : sampleQ ∈ sampleMarket.localPricingLaws 1 :=
    sampleMarket_checked.1.mem_localPricingLaws (sampleMarket_continuousOn 1)
      (isEquivProbMeasure_constGirsanovMeasure isBrownianReal_brownian.toIsPreBrownianReal
        measurable_brownian ((0.08 - 0.05) / 0.2) 1)
  exact ⟨hQ, (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk
    (P := gaussianLimit) (sampleMarket.stronglyAdapted_interval 1)
    (sampleMarket_continuous 1)).1 ⟨sampleQ, hQ⟩⟩

/-- A digital paying one money market unit when the year-one stock price exceeds 100
admits bounded replication at its exercise probability under the sample pricing law. -/
theorem sampleMarket_digital_replication :
    let A := {ω | 100 < sampleMarket.asset () 1 ω}
    BoundedReplication (sampleMarket.intervalFiltration 1) gaussianLimit
      (sampleMarket.continuousGains 1) (fun ω ↦ A.indicator (1 : (ℝ≥0 → ℝ) → ℝ) ω
        - sampleQ.real A) := by
  intro A
  let f := A.indicator (1 : (ℝ≥0 → ℝ) → ℝ)
  have hA : MeasurableSet[sampleMarket.𝓕 1] A :=
    (sampleMarket.asset_adapted () 1).measurable measurableSet_Ioi
  have hAm := sampleMarket.𝓕.le 1 _ hA
  have hf : MemLp f ∞ gaussianLimit := (memLp_top_const (1 : ℝ)).indicator hAm.nullMeasurableSet
  have huniq : ∃! ν, ∃ R ∈ sampleMarket.localPricingLaws 1,
      R.trim (sampleMarket.𝓕.le 1) = ν :=
    existsUnique_localPricingLaw isBrownianReal_brownian.toIsPreBrownianReal
      measurable_brownian continuous_brownian (by norm_num) (by norm_num)
  have ha := sampleMarket.stronglyAdapted_interval 1
  have hc := sampleMarket_continuous 1
  obtain ⟨hn, hrep⟩ := (existsUnique_trim_localMartingaleLaw_iff_boundedReplication
    (P := gaussianLimit) ha hc (sampleMarket.𝓕.le 1)).1 huniq
  obtain ⟨a, hgain⟩ := hrep f (measurable_const.indicator hA) hf
  have hprice := (boundedReplication_iff_forall_local_martingales ha hc hn hf a).1
    hgain sampleQ sampleMarket_noFreeLunch_checked.1
  rw [show (∫ ω, f ω ∂sampleQ) = sampleQ.real A from integral_indicator_one hAm] at hprice
  rw [hprice]
  exact hgain

/-- For the sample call, time-to-maturity sensitivity exceeds the carry term
`r(S Δ - C)` because the diffusion term in the pricing PDE is strictly positive. -/
theorem sampleCall_timeSensitivity_gt_carry :
    0.05 * (100 * deriv (fun S ↦ bsCallFormula 100 0.05 0.2 S 1) 100
      - bsCallFormula 100 0.05 0.2 100 1) <
      deriv (bsCallFormula 100 0.05 0.2 100) 1 := by
  obtain ⟨Vτ, VS, VSS, hτ, hS, _, hpde, _, _, hgamma⟩ :=
    bsCallFormula_satisfies_bs_pde_via_feynmanKac (K := 100) (r := 0.05) (σ := 0.2)
      (S := 100) (τ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < VSS := by
    rw [hgamma]
    exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (by positivity)
  rw [hτ.deriv, hS.deriv]
  linarith only [hpde, hpos]

/-- Two calls struck at 100, paying at six months and one year. Capital equal to the sum of their
Black–Scholes values finances both through one admissible gain, and between the two dates the
account holds the discounted first payoff and the second call. -/
theorem sampleMarket_two_calls_funded :
    let a := bsCallPrice 100 0.05 0.2 100 (1 / 2 : ℝ≥0) + bsCallPrice 100 0.05 0.2 100 (1 : ℝ≥0)
    ∃ X, IsAdmissibleGain (sampleMarket.intervalFiltration 1) gaussianLimit
        (sampleMarket.continuousGains 1) X ∧
      ∀ t : Icc (0 : ℝ≥0) 1, 1 / 2 ≤ t.val → t.val < 1 →
        (fun ω ↦ a + X t ω) =ᵐ[sampleQ] fun ω ↦
          Real.exp (-0.05 * (1 / 2)) * max (sampleMarket.asset () (1 / 2) ω - 100) 0 +
          Real.exp (-0.05 * t.val) *
            bsCallFormula 100 0.05 0.2 (sampleMarket.asset () t ω) (1 - t.val : ℝ≥0) := by
  intro a
  let date : ℕ → ℝ≥0 := fun i ↦ if i = 0 then 1 / 2 else 1
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨X, hx, -, h⟩ := exists_admissibleGain_callStrip
    isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian continuous_brownian
    (S_0 := 100) (m := 0.08) (r := 0.05) (σ := 0.2) (T := 1) (by norm_num) (by norm_num)
    (fun _ ↦ 100) date 2 (fun _ _ ↦ by norm_num)
    (fun i _ ↦ by simp only [date]; split_ifs <;> norm_num)
    (fun i _ ↦ by simp only [date]; split_ifs; exacts [hhalf, le_rfl])
  have ha : ∑ i ∈ Finset.range 2, bsCallPrice 100 0.05 0.2 100 (date i) = a := by
    simp [a, date, Finset.sum_range_succ]
  refine ⟨X, hx, fun t h₁ h₂ ↦ ?_⟩
  have h' := (h sampleQ sampleMarket_checked.1 t).2
  rw [ha] at h'
  refine h'.trans (.of_forall fun ω ↦ ?_)
  have hf : (Finset.range 2).filter (fun i ↦ t.val < date i) = {1} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hti⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact absurd (show t.val < 1 / 2 from hti) h₁.not_gt
      · rfl
    · rintro rfl
      exact ⟨one_lt_two, h₂⟩
  have hp : sampleMarket.paidPV t
      (payFlows date (fun i ↦ europeanCallPayoff 100 (date i)) 2) ω
      = Real.exp (-0.05 * (1 / 2)) * max (sampleMarket.asset () (1 / 2) ω - 100) 0 := by
    have hd : sampleMarket.deflator (1 / 2) ω = Real.exp (-0.05 * (1 / 2)) := by
      rw [show sampleMarket.deflator (1 / 2) ω = _ from
        deflator_market gaussianLimit measurable_brownian 100 0.08 0.05 0.2 (1 / 2) ω]
      norm_num
    have h₁' : (2 : ℝ≥0)⁻¹ ≤ t.val := by rwa [← one_div]
    rw [Market.paidPV_payFlows, Finset.sum_apply, Finset.sum_filter]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, date, ↓reduceIte,
      one_ne_zero, h₂.not_ge, add_zero, one_div, h₁']
    rw [← one_div, hd]
    simp [europeanCallPayoff, Payoff.eval, scenarioAt]
  change sampleMarket.paidPV t (payFlows date (fun i ↦ europeanCallPayoff 100 (date i)) 2) ω
    + _ * ∑ i ∈ (Finset.range 2).filter (fun i ↦ t.val < date i), _ = _
  rw [hp, hf, Finset.sum_singleton]
  rfl

/-- **The wing of the sample market is flat.** With the drift equal to the rate `5%`, the sample
stock is priced by its own law. Its calls of a maturity `T > 0` have an implied volatility at all
large strikes, and every such implied volatility is `20%` from some strike on. -/
theorem riskNeutralMarket_wing_flat {T : ℝ≥0} (hT : 0 < T) :
    (∃ I, (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).IsLargeStrikeImpliedVol
      gaussianLimit 0.05 T I) ∧
    ∀ I, (market gaussianLimit measurable_brownian 100 0.05 0.05 0.2).IsLargeStrikeImpliedVol
      gaussianLimit 0.05 T I → ∀ᶠ K in Filter.atTop, I K = 0.2 := by
  have h := isStockPriceModel_market (r := 0.05) isBrownianReal_brownian.toIsPreBrownianReal
    measurable_brownian (S_0 := 100) (σ := 0.2) (by norm_num) (by norm_num)
  refine ⟨h.exists_isLargeStrikeImpliedVol hT, fun I hI ↦
    hI.eventuallyEq hT (h.price_pay_obs_pos T) ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0] with K hK
  refine ⟨by norm_num, ?_⟩
  rw [h.price_pay_obs]
  exact (price_europeanCall_of_isPricingMeasure isBrownianReal_brownian.toIsPreBrownianReal
    measurable_brownian continuous_brownian (by norm_num) hK (by norm_num) hT
    (h.isPricingMeasure T)).symm

end MathFinLib.Examples.BlackScholesMarket
