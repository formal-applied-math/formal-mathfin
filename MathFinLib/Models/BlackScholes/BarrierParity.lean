/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Pricing.Value

/-!
# Knock-in / knock-out barrier parity (in–out parity)

A knock-**in** option pays the vanilla payoff `f` only if the underlying path
hits the barrier during the option's life; the matching knock-**out** pays `f`
only if it does *not*. The barrier-hit event `A` and its complement `Aᶜ`
partition every path, so the two discounted expected payoffs add back to the
vanilla price:

`V_in + V_out = V_vanilla`.

This needs **no** barrier density and no running-max law — it is a pure
linearity-of-expectation identity, in the register of
`Models/BlackScholes/ChooserComposition.lean`'s `chooser_integral_decomp`: a pathwise
payoff decomposition (`barrier_payoff_partition`) lifted through the integral.

All three legs use the same one-payment contract. The observed random variable
changes with the event. The measure and discount are inputs to valuation.

## Main definitions

* `discountedValue`: the discounted integral `D · ∫ g dQ`. The pricing interpretation
  requires an integrable payoff and a pricing measure.
* `knockInValue`: the value of an option that pays `f` only on the barrier-hit event `A`.
* `knockOutValue`: the value of an option that pays `f` only off the barrier-hit event, that is on
  the complement `Aᶜ`.

## Main results

* `discountedValue_eq_integral` evaluates the contract as a discounted expectation.
* `barrier_payoff_partition`: the pathwise split `𝟙_A·f + 𝟙_{Aᶜ}·f = f`.
* `knockIn_add_knockOut_eq_vanilla`: in–out parity `V_in + V_out = V_vanilla`.
* `knockIn_add_knockOut_eq_bsCallFormula`: for a call under the Black–Scholes lognormal hypothesis,
  the knock-in and knock-out values sum to the Black–Scholes price `bsCallFormula`, for any
  measurable
  barrier event. So a closed form for either leg gives the other as `bsCallFormula` minus it; no
  closed form for either leg is proved here.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull]
* [E. Reiner and M. Rubinstein, *Breaking down the barriers*][ReinerRubinstein1991]

## Tags

in–out parity, barrier option, knock-in, knock-out, vanilla decomposition, discounted value,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A one-payment contract on the observed payoff, with a constant discount.
The time index is immaterial because both the observable and the discount are constant in time. -/
noncomputable def discountedValue (D : ℝ) (Q : Measure Ω) (g : Ω → ℝ) : ℝ :=
  (Contracts.Contract.pay 0 (Contracts.Payoff.obs () 0)).value Q (fun _ _ ↦ D)
    (fun _ _ ↦ g)

/-- Evaluation of the one-payment contract. -/
theorem discountedValue_eq_integral (D : ℝ) (Q : Measure Ω) (g : Ω → ℝ) :
    discountedValue D Q g = D * ∫ ω, g ω ∂Q := by
  simp only [discountedValue, Contracts.Contract.value_pay, Contracts.Payoff.eval,
    Contracts.scenarioAt, integral_const_mul]

/-- **Knock-in value**: the option pays the payoff `f` only on the barrier-hit
event `A`, so its value is the discounted expectation of `𝟙_A · f`. -/
noncomputable def knockInValue (D : ℝ) (Q : Measure Ω) (A : Set Ω) (f : Ω → ℝ) : ℝ :=
  discountedValue D Q (A.indicator f)

/-- **Knock-out value**: the option pays `f` only off the barrier-hit event, i.e.
on the complement `Aᶜ`, so its value is the discounted expectation of
`𝟙_{Aᶜ} · f = (1 − 𝟙_A) · f`. -/
noncomputable def knockOutValue (D : ℝ) (Q : Measure Ω) (A : Set Ω) (f : Ω → ℝ) : ℝ :=
  discountedValue D Q (Aᶜ.indicator f)

/-- **Barrier payoff partition** (pathwise): the knock-in payoff `𝟙_A · f` and the
knock-out payoff `𝟙_{Aᶜ} · f` sum to the vanilla payoff `f` on every path — each
path either hits the barrier (`ω ∈ A`) or does not (`ω ∈ Aᶜ`), and contributes
`f ω` to exactly one leg. -/
theorem barrier_payoff_partition (A : Set Ω) (f : Ω → ℝ) :
    A.indicator f + Aᶜ.indicator f = f :=
  Set.indicator_self_add_compl A f

/-- **In–out barrier parity**: `V_in + V_out = V_vanilla`. The barrier-hit event
`A` and its complement partition the paths (`barrier_payoff_partition`), so the
discounted expected payoffs add to the vanilla price. Pure linearity of the
integral — no barrier density required. -/
theorem knockIn_add_knockOut_eq_vanilla_of_nullMeasurableSet
    (D : ℝ) (Q : Measure Ω) (A : Set Ω) (f : Ω → ℝ)
    (hA : NullMeasurableSet A Q) (hf : Integrable f Q) :
    knockInValue D Q A f + knockOutValue D Q A f = discountedValue D Q f := by
  simp only [knockInValue, knockOutValue, discountedValue_eq_integral]
  rw [← mul_add, integral_indicator₀ hA, integral_indicator₀ hA.compl,
    integral_add_compl₀ hA hf]

/-- In–out parity for a measurable barrier event. -/
theorem knockIn_add_knockOut_eq_vanilla
    (D : ℝ) (Q : Measure Ω) (A : Set Ω) (f : Ω → ℝ)
    (hA : MeasurableSet A) (hf : Integrable f Q) :
    knockInValue D Q A f + knockOutValue D Q A f = discountedValue D Q f :=
  knockIn_add_knockOut_eq_vanilla_of_nullMeasurableSet D Q A f hA.nullMeasurableSet hf

/-- **In–out parity for a Black–Scholes call.** Under `BSCallHyp`, for any measurable
barrier-hit event `A`, the knock-in and knock-out calls (payoff `max(S_T − K, 0)`, discount
`e^{−rT}`) sum to the Black–Scholes price: `V_in + V_out = bsCallFormula K r σ S₀ T`. This is
`knockIn_add_knockOut_eq_vanilla` with the vanilla leg priced by
`integral_bsCall_payoff_eq_bsCallFormula`. -/
theorem knockIn_add_knockOut_eq_bsCallFormula_of_nullMeasurableSet
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ} (h : BSCallHyp Q S_0 K r σ T Z) {A : Set Ω}
    (hA : NullMeasurableSet A Q) :
    knockInValue (Real.exp (-r * T)) Q A (fun ω ↦ max (bsTerminal S_0 r σ T (Z ω) - K) 0) +
        knockOutValue (Real.exp (-r * T)) Q A (fun ω ↦ max (bsTerminal S_0 r σ T (Z ω) - K) 0)
      = bsCallFormula K r σ S_0 T := by
  rw [knockIn_add_knockOut_eq_vanilla_of_nullMeasurableSet _ _ _ _ hA
      ((integrable_bsTerminal h.Z_law S_0 r σ T).sub' (integrable_const K)).pos_part,
    discountedValue_eq_integral, ← integral_const_mul,
    integral_bsCall_payoff_eq_bsCallFormula h]

/-- In–out parity for a Black–Scholes call and a measurable barrier event. -/
theorem knockIn_add_knockOut_eq_bsCallFormula {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ} (h : BSCallHyp Q S_0 K r σ T Z) {A : Set Ω}
    (hA : MeasurableSet A) :
    knockInValue (Real.exp (-r * T)) Q A (fun ω ↦ max (bsTerminal S_0 r σ T (Z ω) - K) 0) +
        knockOutValue (Real.exp (-r * T)) Q A (fun ω ↦ max (bsTerminal S_0 r σ T (Z ω) - K) 0)
      = bsCallFormula K r σ S_0 T :=
  knockIn_add_knockOut_eq_bsCallFormula_of_nullMeasurableSet h hA.nullMeasurableSet

end MathFinLib
