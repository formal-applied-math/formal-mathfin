/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.Options

/-!
# Arithmetic Asian calls

Both contracts use one arithmetic mean of the observed levels. A repeated fixing
has its full multiplicity. Pricing the contract requires all observations by maturity.

## Main definitions

* `Payoff.fixingSum` adds observations of one asset across dates.
* `Payoff.arithmeticMean` divides the sum by the number of observations.
* `arithAsianCall` strikes the average at a fixed amount.
* `averageStrikeCall` strikes the terminal spot at the average.

## Main results

* `Payoff.eval_arithmeticMean` evaluates the average on a scenario.

## References

* [G. W. P. Thompson, *Fast narrow bounds on the value of Asian options*][ThompsonAsianBounds], §3

## Tags

Asian option, discrete fixing, arithmetic average, floating strike, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

/-- The sum of observations of a single asset on a schedule. -/
def Payoff.fixingSum {ι : Type*} (i : ι) : List ℝ≥0 → Payoff ι
  | [] => .const 0
  | t :: ts => .add (.obs i t) (fixingSum i ts)

theorem Payoff.eval_fixingSum {ι : Type*} (s : Scenario ι) (i : ι) (ts : List ℝ≥0) :
    (Payoff.fixingSum i ts).eval s = (ts.map (s i)).sum := by
  induction ts with
  | nil => simp [Payoff.fixingSum, Payoff.eval]
  | cons t ts ih => simp [Payoff.fixingSum, Payoff.eval, ih]

/-- Arithmetic average on a nonempty schedule. The empty schedule gives zero. -/
noncomputable def Payoff.arithmeticMean {ι : Type*} (i : ι) {n : ℕ} (τ : Fin n → ℝ≥0) :
    Payoff ι :=
  .mul (.const (1 / n)) (.fixingSum i (List.ofFn τ))

theorem Payoff.eval_arithmeticMean {ι : Type*} (s : Scenario ι) (i : ι) {n : ℕ}
    (τ : Fin n → ℝ≥0) :
    (Payoff.arithmeticMean i τ).eval s = 1 / (n : ℝ) * ∑ j, s i (τ j) := by
  simp only [arithmeticMean, eval, eval_fixingSum, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]

/-- The fixed-strike arithmetic Asian pays the positive part of the average less `K`. -/
noncomputable def arithAsianCall (K : ℝ) (T : ℝ≥0) {n : ℕ} (τ : Fin n → ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (.arithmeticMean () τ) (.const K)) (.const 0))

/-- The floating-strike arithmetic Asian pays the positive part of spot less the average. -/
noncomputable def averageStrikeCall (T : ℝ≥0) {n : ℕ} (τ : Fin n → ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (.obs () T) (.arithmeticMean () τ)) (.const 0))

end MathFinLib.Contracts
