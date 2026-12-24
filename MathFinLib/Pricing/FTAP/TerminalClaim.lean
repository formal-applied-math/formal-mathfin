/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Market
import MathFinLib.Probability.Martingales.EquivMeasure

/-!
# What information prices a terminal claim?

The deflated payoff is known by maturity. A pricing measure on that information
and any extension to a larger σ-algebra therefore give the same integral.
This permits a replication argument to use a globally equivalent extension.
The integral is zero off integrability. Financial valuation requires a pricing
measure and an integrable deflated payoff.

## Main results

* `Market.measurable_deflated_terminalClaim` verifies measurability at the payment date.
* `Market.price_terminalClaim_eq_of_trim_eq` compares integrals along an extension.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

terminal payoff, numéraire, pricing measure, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω}

/-- The discounted payoff of a measurable terminal claim is measurable with
respect to the market's information at the payment date. -/
theorem measurable_deflated_terminalClaim (M : Market ι Ω) (c : TerminalClaim ι) :
    Measurable[M.𝓕 c.maturity] (fun ω ↦ M.deflator c.maturity ω *
      c.payoff (fun i ↦ M.asset i c.maturity ω)) := by
  have ha (i : ι) : Measurable[M.𝓕 c.maturity] (M.asset i c.maturity) :=
    (M.asset_adapted i _).measurable
  let _ := M.𝓕 c.maturity
  exact (M.stronglyMeasurable_deflator _).measurable.mul
    (c.measurable.comp (measurable_pi_iff.mpr ha))

/-- Agreement at maturity suffices for equality of the deflated payoff integrals,
including their totalized value zero off integrability. -/
theorem price_terminalClaim_eq_of_trim_eq (M : Market ι Ω) (c : TerminalClaim ι)
    {Q R : Measure Ω} (he : Q.trim (M.𝓕.le c.maturity) = R.trim (M.𝓕.le c.maturity)) :
    M.price Q c = M.price R c := by
  have hm := (M.measurable_deflated_terminalClaim c).stronglyMeasurable
  rw [price_terminalClaim, price_terminalClaim]
  exact hm.integral_eq_of_trim_eq he

end MathFinLib.Market
