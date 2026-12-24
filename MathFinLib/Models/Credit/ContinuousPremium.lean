/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Credit.DefaultTime
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The continuously accrued CDS premium account

At time `T`, the account holds premiums accrued at a constant spread until default or
maturity, reinvested at the flat rate. The account at `T` is a single cashflow. Its present
value is the continuous premium leg computed from the survival function. The Cox specialization
uses the model's survival theorem.

## Main definitions

* `cdsPremiumAccount` records the accumulated balance at each observation date.

## Main results

* `value_cdsPremiumAccount_coxDefaultTime` identifies the value with `Cox.premiumLeg`.
* `value_continuousCds_legs_eq_iff` characterizes the par spread of the two valued legs.
* `value_continuousCds_legs_eq_iff_const` gives the positive constant-hazard formula.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], credit default swaps.
* [D. Lando, *Credit Risk Modeling: Theory and Applications*][Lando2004], §8.1.1.

## Tags

credit default swaps, continuous premium, survival function, MSC 91G40, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Contracts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Premiums accrued continuously until default, with each payment reinvested at the flat
rate until the account's observation date. -/
noncomputable def cdsPremiumAccount (τ : Ω → ℝ) (c r : ℝ) : Unit → ℝ≥0 → Ω → ℝ :=
  fun _ T ω ↦ Real.exp (r * T) *
    (c * ∫ s in Ioc 0 (T : ℝ), Real.exp (-(r * s)) * (if s < τ ω then 1 else 0))

/-- The value of the accumulated premiums is the integral of discounted survival probabilities
times the spread. The price of the single terminal cashflow discounts away the reinvestment. -/
theorem value_cdsPremiumAccount {Q : Measure Ω} [IsProbabilityMeasure Q] {τ : Ω → ℝ}
    (hτ : Measurable τ) (c r : ℝ) (T : ℝ≥0) :
    (Contract.pay T (.obs () T)).value Q (fun u _ ↦ Real.exp (-(r * u))) (cdsPremiumAccount τ c r)
      = c * ∫ s in Ioc 0 (T : ℝ), Real.exp (-(r * s)) * Q.real {ω | s < τ ω} := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  let f : Ω × ℝ → ℝ := fun p ↦
    Real.exp (-(r * p.2)) * (if p.2 < τ p.1 then 1 else 0)
  have hD : Integrable (fun s : ℝ ↦ Real.exp (-(r * s))) ν :=
    (((continuous_const.mul continuous_id).neg.rexp).intervalIntegrable 0 (T : ℝ)).1
  have hdom : Integrable (fun p : Ω × ℝ ↦ (1 : ℝ) * Real.exp (-(r * p.2))) (Q.prod ν) :=
    (integrable_const 1).mul_prod hD
  have hmeas : Measurable f :=
    (show Measurable (fun p : Ω × ℝ ↦ Real.exp (-(r * p.2))) by fun_prop).mul
      (Measurable.ite (measurableSet_lt measurable_snd (hτ.comp measurable_fst))
        measurable_const measurable_const)
  have hf : Integrable f (Q.prod ν) := by
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ⟨ω, s⟩ ↦ ?_)
    by_cases hs : s < τ ω
    · simp [f, hs, abs_of_nonneg (Real.exp_pos _).le]
    · simpa [f, hs] using (Real.exp_pos (-(r * s))).le
  have hdisc (ω : Ω) :
      Real.exp (-(r * T)) * cdsPremiumAccount τ c r () T ω = c * ∫ s, f (ω, s) ∂ν := by
    rw [cdsPremiumAccount, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [Contract.value_pay]
  simp only [Payoff.eval, scenarioAt, hdisc, integral_const_mul]
  congr 1
  rw [integral_integral_swap (f := fun ω s ↦ f (ω, s)) hf]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [f, integral_const_mul]
  rw [show (fun ω ↦ if s < τ ω then (1 : ℝ) else 0) = {ω | s < τ ω}.indicator 1 from rfl,
    integral_indicator_one (measurableSet_lt measurable_const hτ)]

open MathFinLib.Cox in
/-- The continuous Cox premium leg is a contract value, realized by the matured premium
account under the specified valuation law. -/
theorem value_cdsPremiumAccount_coxDefaultTime {Q : Measure Ω} [IsProbabilityMeasure Q]
    {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ Q = expMeasure 1) (c r : ℝ) (T : ℝ≥0) :
    (Contract.pay T (.obs () T)).value Q (fun u _ ↦ Real.exp (-(r * u)))
        (cdsPremiumAccount (coxDefaultTime h ξ) c r) = premiumLeg c r h T := by
  rw [value_cdsPremiumAccount (measurable_coxDefaultTime hh hpos hξmeas), premiumLeg, cdsAnnuity,
    intervalIntegral.integral_of_le T.coe_nonneg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [measureReal_def, cox_survival_timeVarying hh hpos hdiv hξmeas hξlaw hs.1.le,
    ENNReal.toReal_ofReal (hazardSurvival_pos h s).le]

open MathFinLib.Cox in
/-- The continuous protection and premium cashflows have equal present value exactly at the par
spread of the deterministic Cox intensity. -/
theorem value_continuousCds_legs_eq_iff {Q : Measure Ω} [IsProbabilityMeasure Q]
    {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ Q = expMeasure 1) (c r R : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    (Contract.pay T (.obs () T)).value Q (fun u _ ↦ Real.exp (-(r * u)))
        (cdsPremiumAccount (coxDefaultTime h ξ) c r) =
      (cdsProtectionAtDefault T R).value Q (fun u _ ↦ Real.exp (-(r * u)))
        (defaultIndicator (coxDefaultTime h ξ)) ↔ c = cdsFairSpreadTV r h R T := by
  rw [value_cdsPremiumAccount_coxDefaultTime hh hpos hdiv hξmeas hξlaw,
    value_cdsProtectionAtDefault_coxDefaultTime hh hpos hdiv hξmeas hξlaw]
  exact cdsFairSpreadTV_balances hh (NNReal.coe_pos.2 hT) c R

open MathFinLib.Cox in
/-- At a positive constant intensity, the unique spread balancing the two continuous legs is
the intensity times loss given default. -/
theorem value_continuousCds_legs_eq_iff_const {Q : Measure Ω} [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) {ξ : Ω → ℝ} (hξmeas : Measurable ξ)
    (hξlaw : Measure.map ξ Q = expMeasure 1) (c r R : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    (Contract.pay T (.obs () T)).value Q (fun u _ ↦ Real.exp (-(r * u)))
        (cdsPremiumAccount (coxDefaultTime (fun _ ↦ lam) ξ) c r) =
      (cdsProtectionAtDefault T R).value Q (fun u _ ↦ Real.exp (-(r * u)))
        (defaultIndicator (coxDefaultTime (fun _ ↦ lam) ξ)) ↔ c = lam * (1 - R) := by
  have hdiv : Filter.Tendsto (cumHazard (fun _ ↦ lam)) Filter.atTop Filter.atTop := by
    rw [show cumHazard (fun _ ↦ lam) = (fun t : ℝ ↦ lam * t) from funext (cumHazard_const lam)]
    exact Filter.tendsto_id.const_mul_atTop hlam
  rw [value_continuousCds_legs_eq_iff continuous_const (fun _ ↦ hlam) hdiv hξmeas hξlaw c r R hT,
    cdsFairSpreadTV_const r lam R T (NNReal.coe_pos.2 hT)]
  rfl

end MathFinLib.Contracts
