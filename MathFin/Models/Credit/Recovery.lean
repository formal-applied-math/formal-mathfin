/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Credit.HazardCurve
public import MathFin.Models.Credit.DefaultTime

/-!
# Recovery conventions: market value and treasury

The two reduced-form recovery conventions whose pricing statements were missing from the credit
modules. Under **fractional recovery of market value** (Duffie–Singleton), a defaulting bond
loses a given fraction of its value just prior to default, so the defaultable discount bond
prices at the defaultable short rate `r + λ·L`: the risk-free rate `r` plus the loss-adjusted
hazard `λ·L`. Under **fractional recovery of treasury** (Jarrow–Turnbull), a defaulting bond is
valued at the fraction `R` of the risk-free present value of its remaining cash flows.

The market-value statement is the multiplicative split of the hazard survival at the summed
hazard (`hazardSurvival_lossHazard_split`): the discount factor at `r + λ·L` is the risk-free
discount `exp(−∫ r)` times the survival at the loss-adjusted hazard `λ·L`, with the
constant-hazard instance (`hazardSurvival_const_lossHazard`).

The treasury statement is a contract value. The zero-coupon form of the convention is the
contract `treasuryRecoveryBond`: it pays the recovered fraction `R` at maturity if default
happened first, and the principal `1` at maturity on survival; under a deterministic discount
curve `D` and survival function `S` it is worth `D(T)·(R + (1 − R)·S(T))`
(`value_treasuryRecoveryBond`), the convention's value `P(0,T)·(S(T) + R·(1 − S(T)))`. The
convention is commonly read as paying the recovery at the default time (the Jarrow–Turnbull
timing); under deterministic discounting, for a discount curve nonzero on `[0, T]`, the two
timings have the same value:
the discounted at-default payment
`D(τ⁺)·R·D(T)/D(τ⁺)` is `R·D(T)·1{τ ≤ T}` (`value_treasuryRecoveryAtDefault`, with `D` read at
`τ` made nonnegative), which is exactly the value of the contract's maturity-paid recovery leg.
For a *constant* payment the at-default-versus-maturity gap is
`ρ·E[(D(τ) − D(T))·1{τ ≤ T}]` (`value_scale_cdsProtectionAtDefault_sub_pay`); the treasury
recovery's per-path scale `R·D(T)/D(τ⁺)` is the instance that closes it.

## Main definitions

* `MathFin.Contracts.treasuryRecoveryBond`: the treasury-recovery discount bond as a contract.

## Main results

* `hazardSurvival_lossHazard_split`, `hazardSurvival_const_lossHazard` — the market-value
  discount factor at `r + λ·L`.
* `value_treasuryRecoveryBond` — the treasury-recovery bond's contract value.
* `value_treasuryRecoveryAtDefault` — the at-default timing has the same value.
* `value_treasuryRecoveryBond_coxDefaultTime` — the value under the Cox default time, off the
  hazard curve.

## References

* [D. Duffie and K. J. Singleton, *Modeling Term Structures of Defaultable
  Bonds*][DuffieSingleton1999]
* [R. A. Jarrow and S. M. Turnbull, *Pricing Derivatives on Financial Securities Subject to
  Credit Risk*][JarrowTurnbull]
* [A. M. Berd, *A Guide to Modeling Credit Term Structures*][Berd2009], §4.2
* [D. Lando, *Credit Risk Modeling*][Lando2004]

The Duffie–Singleton and Jarrow–Turnbull papers were not reachable in open access; the two
conventions here follow the account of [Berd2009], §4.2, which
names each convention's source paper, and the bibliographic data of both primaries is taken from
that account's reference list, completed and corrected against publisher metadata (the list
prints a volume and a first page for each, and a working-paper title for the Jarrow–Turnbull
article). Section 4.2 is definitional: the closed forms here are consequences of the definitions
it states, proved in this module rather than transcribed, and the section's own assessment of the
conventions (neither fits market behaviour well when bonds trade at substantial discounts,
recovery of treasury is called wholly unsuitable for valuing credit-risky instruments, and
recovery of par is advocated instead) concerns market adequacy, which this entry does not
formalize.

Two relatives of the split are in the library. `thieleFactor_eq_exp_neg_integral`
(`MathFin/Insurance/Mortality.lean`) is its general form: at two integrable forces the Thiele
factor `exp(−∫ₜˢ δ)·S(s)/S(t)` equals `exp(−∫ₜˢ(δ + μ))`, which at `t = 0`, with `μ` the
loss-adjusted hazard, is `hazardSurvival_lossHazard_split`. That theorem sits in a limb that
imports the models, and a model module does not import a limb, so the credit instance is proved
here. The private `Funding.fundedDiscount_eq` is its constant-rate form.

## Tags

recovery of market value, recovery of treasury, reduced-form credit model, loss given default,
defaultable bond, MSC 91G40, JEL G12, JEL G33
-/

@[expose] public section

namespace MathFin

open Real MeasureTheory intervalIntegral

/-- **Recovery of market value: the defaultable discount factor splits.** Under the
fractional-recovery-of-market-value convention a defaulting bond loses the fraction `L` of its
value just prior to default, so the defaultable discount factor `exp(−∫(r + λ·L))` — the hazard
survival at the defaultable short rate `r + λ·L` — is the risk-free discount `exp(−∫ r)` times
the survival at the loss-adjusted hazard `λ·L` (`hazardSurvival` at `lam·L`). The zero-anchored
credit instance of `thieleFactor_eq_exp_neg_integral` (`MathFin/Insurance/Mortality.lean`). -/
theorem hazardSurvival_lossHazard_split {r lam L : ℝ → ℝ} (T : ℝ)
    (hr : IntervalIntegrable r volume 0 T)
    (hlamL : IntervalIntegrable (fun s ↦ lam s * L s) volume 0 T) :
    hazardSurvival (fun s ↦ r s + lam s * L s) T
      = Real.exp (-(∫ s in (0:ℝ)..T, r s)) * hazardSurvival (fun s ↦ lam s * L s) T := by
  unfold hazardSurvival survivalFromIntensity cumulativeIntensity
  beta_reduce
  rw [intervalIntegral.integral_add (f := fun s ↦ r s) (g := fun s ↦ lam s * L s) hr hlamL,
    neg_add, Real.exp_add]

/-- **Recovery of market value at constant rates**: the defaultable discount factor at the flat
defaultable short rate `r + λ·L` is the flat risk-free discount `exp(−r·T)` times the
constant-hazard survival at `λ·L`. It is the public statement, with `L = 1` and the sides
swapped, of the step that `cdsAnnuity_eq_riskyAnnuity` and `cdsLosses_eq_riskyAnnuity_mul` in
`Cox.lean` prove inline. -/
theorem hazardSurvival_const_lossHazard (r lam L T : ℝ) :
    hazardSurvival (fun _ ↦ r + lam * L) T
      = Real.exp (-(r * T)) * survivalProbability (lam * L) 0 T := by
  rw [hazardSurvival_lossHazard_split (r := fun _ ↦ r) (lam := fun _ ↦ lam) (L := fun _ ↦ L)
    (T := T) (hr := intervalIntegrable_const) (hlamL := intervalIntegrable_const)]
  rw [show (∫ s in (0:ℝ)..T, (fun _ ↦ r) s) = r * T from by
    rw [intervalIntegral.integral_const]; simp [mul_comm],
    hazardSurvival_eq_const_survival]

end MathFin

namespace MathFin.Contracts

open MeasureTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {τ : Ω → ℝ} {S : ℝ → ℝ}

/-- The **treasury recovery discount bond** at recovery `R`: the zero-coupon form of the
fractional-recovery-of-treasury convention. It pays the recovered fraction `R` at maturity `T`
if the name has defaulted by then, and the principal `1` at maturity on survival — a payment at
`T` of `R·N_T + (1 − N_T)` for the default indicator `N`. -/
noncomputable def treasuryRecoveryBond (T : ℝ≥0) (R : ℝ) : Contract Unit :=
  .both (.pay T (.mul (.const R) (.obs () T)))
    (.pay T (.sub (.const 1) (.obs () T)))

private theorem integrable_pathPV_treasuryRecoveryBond_leg (hτ : Measurable τ)
    (D : ℝ≥0 → ℝ) (T : ℝ≥0) (c : ℝ) :
    Integrable (fun ω ↦ (Contract.pay T (.mul (.const c) (.obs () T))).pathPV
      (fun t ↦ D t) (scenarioAt (defaultIndicator τ) ω)) Q := by
  simp only [Contract.pathPV, Contract.cashflows, Payoff.eval, scenarioAt, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ((integrable_defaultIndicator (Q := Q) hτ T).const_mul _).const_mul _

private theorem integrable_pathPV_treasuryRecoveryBond_principal (hτ : Measurable τ)
    (D : ℝ≥0 → ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ (Contract.pay T (.sub (.const 1) (.obs () T))).pathPV
      (fun t ↦ D t) (scenarioAt (defaultIndicator τ) ω)) Q := by
  simp only [Contract.pathPV, Contract.cashflows, Payoff.eval, scenarioAt, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact (integrable_one_sub_defaultIndicator (Q := Q) hτ T).const_mul _

/-- **Recovery of treasury: the contract value.** Under the fractional-recovery-of-treasury
convention a defaulting bond is valued at the fraction `R` of the risk-free present value of its
remaining cash flows; the zero-coupon form is the contract `treasuryRecoveryBond`. Against a
default time `τ` with survival function `S` (`Q(τ ≤ u) = 1 − S u`) and a deterministic discount
curve `D`, it is worth `D(T)·(R + (1 − R)·S(T))`: the expected recovery `R·(1 − S(T))` (the
fraction `R` times the default probability `1 − S(T)`) plus the expected principal `S(T)` (the
unit principal times the survival probability), both discounted at `T` — the convention's value
`P(0,T)·(S(T) + R·(1 − S(T)))`. -/
theorem value_treasuryRecoveryBond (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (T : ℝ≥0) (R : ℝ) :
    (treasuryRecoveryBond T R).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = D T * (R + (1 - R) * S T) := by
  have h1 : ∫ ω, (fun t _ ↦ D t) T ω *
      (Payoff.eval (scenarioAt (defaultIndicator τ) ω)
        (Payoff.mul (.const R) (.obs () T))) ∂Q = D T * (R * (1 - S T)) := by
    rw [integral_const_mul]
    simp only [Payoff.eval, scenarioAt]
    rw [integral_const_mul, integral_defaultIndicator (Q := Q) hτ hS]
  have h2 : ∫ ω, (fun t _ ↦ D t) T ω *
      (Payoff.eval (scenarioAt (defaultIndicator τ) ω)
        (Payoff.sub (.const 1) (.obs () T))) ∂Q = D T * S T := by
    rw [integral_const_mul]
    simp only [Payoff.eval, scenarioAt]
    rw [integral_sub (integrable_const (μ := Q) (1 : ℝ))
      (integrable_defaultIndicator (Q := Q) hτ T),
      integral_defaultIndicator (Q := Q) hτ hS]
    simp
  rw [treasuryRecoveryBond, Contract.value_both _ _ _ _ _
    (integrable_pathPV_treasuryRecoveryBond_leg hτ D T R)
    (integrable_pathPV_treasuryRecoveryBond_principal hτ D T), Contract.value_pay,
    Contract.value_pay, h1, h2]
  ring

omit [IsProbabilityMeasure Q] in
/-- **Recovery of treasury, paid at the default time, has the same value.** The convention pays
at default the fraction `R` of the risk-free present value of the remaining cash flows; for a
zero-coupon bond and a discount curve `D` (read at `τ` made nonnegative) that is nonzero on
`[0, T]`, that payment at the default time `τ` is `R·D(T)/D(τ⁺)`: `R` times the default-free
forward bond price, which `bondPrice_deterministic` gives as the ratio `D T / D t`. The payment's
discounted value is `R·D(T)·1{τ ≤ T}` pointwise: the discounting and the treasury value cancel.
Its value is
`R·D(T)·(1 − S(T))`, the value of `treasuryRecoveryBond`'s recovery leg — so the contract's
maturity-paid form and the convention's at-default form are worth the same. -/
theorem value_treasuryRecoveryAtDefault (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hD : ∀ t : ℝ≥0, t ≤ T → D t ≠ 0) (R : ℝ) :
    ∫ ω, (Set.Iic (T : ℝ)).indicator
        (fun s ↦ D s.toNNReal * (R * (D T / D s.toNNReal))) (τ ω) ∂Q
      = R * D T * (1 - S T) := by
  have hpoint (ω : Ω) : (Set.Iic (T : ℝ)).indicator
      (fun s ↦ D s.toNNReal * (R * (D T / D s.toNNReal))) (τ ω)
      = R * D T * defaultIndicator τ () T ω := by
    by_cases h : τ ω ≤ T
    · have hDne : D (τ ω).toNNReal ≠ 0 := hD _ (Real.toNNReal_le_iff_le_coe.2 h)
      rw [Set.indicator_of_mem (Set.mem_Iic.2 h), defaultIndicator,
        Set.indicator_of_mem h]
      rw [show D (τ ω).toNNReal * (R * (D T / D (τ ω).toNNReal)) = R * D T from by
        field_simp]
      simp
    · simp [Set.indicator, defaultIndicator, h]
  rw [← integral_defaultIndicator (Q := Q) hτ hS, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all Q hpoint)

section CoxInstance

open MathFin.Cox ProbabilityTheory

variable {h : ℝ → ℝ}

/-- **The treasury recovery bond under the Cox default time**: against the default time built
from a unit-exponential clock by inverting the cumulative hazard of a continuous positive
intensity `h`, the survival function is `hazardSurvival h`, so the treasury recovery bond is
worth `D(T)·(R + (1 − R)·hazardSurvival h T)` — the convention's value read off the hazard
curve. -/
theorem value_treasuryRecoveryBond_coxDefaultTime (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ Q = expMeasure 1) (D : ℝ≥0 → ℝ)
    (T : ℝ≥0) (R : ℝ) :
    (treasuryRecoveryBond T R).value Q (fun t _ ↦ D t) (defaultIndicator (coxDefaultTime h ξ))
      = D T * (R + (1 - R) * hazardSurvival h T) :=
  value_treasuryRecoveryBond (measurable_coxDefaultTime hh hpos hξmeas)
    (measureReal_coxDefaultTime_le hh hpos hdiv hξmeas hξlaw) D T R

end CoxInstance

end MathFin.Contracts
