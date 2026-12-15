/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Init

public import Mathlib.Probability.Process.Filtration

/-!
# Conditional expected returns and cost of capital

The value is given independently, in particular by risk-neutral asset pricing under Q.
The subjective measure P determines the conditional expected return of that value process.

## Main definitions

* `costOfCapital`, `DeterministicCostOfCapital`, `ValuationInputs`

## Main results

* `costOfCapital_measurable`, `return_iff_grossValue`, `grossValue_iff_discountedValue`,
  `onePeriodGrossValue`, `onePeriodValue`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §§1.4.2–1.4.3

## Tags

discounted cash flow, firm valuation, cost of capital, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFin.DCF

/-- A real-valued process with a state of the world and a natural-number date. -/
abbrev Process (Ω : Type*) := ℕ → Ω → ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Definition 1.1. The next payment and ex-payment value form the investor's payoff.
The ratio represents an economic return when the total payoff is integrable and
the current value is nonzero. These conditions are supplied by `ValuationInputs`. -/
noncomputable def costOfCapital (P : Measure Ω) (F : Filtration ℕ m)
    (CF V : Process Ω) (t : ℕ) : Ω → ℝ :=
  fun ω => (P[CF (t + 1) + V (t + 1) | F t]) ω / V t ω - 1

/-- Assumption 1.2. At each preterminal date the conditional expected return
agrees almost surely with the specified deterministic rate for that date. -/
def DeterministicCostOfCapital (P : Measure Ω) (F : Filtration ℕ m)
    (CF V : Process Ω) (k : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ t < T, costOfCapital P F CF V t =ᵐ[P] fun _ => k t

/-- Economic and analytic assumptions through date `T`. Cash payments start at
date one. A terminal payoff condition, when needed, is a separate hypothesis. -/
structure ValuationInputs (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (CF V : Process Ω) (k : ℕ → ℝ) (T : ℕ) : Prop where
  cash_integrable : ∀ i < T, Integrable (CF (i + 1)) P
  value_integrable : ∀ t ≤ T, Integrable (V t) P
  value_measurable : ∀ t ≤ T, Measurable[F t] (V t)
  value_ne_zero : ∀ t < T, ∀ᵐ ω ∂P, V t ω ≠ 0
  gross_ne_zero : ∀ t < T, 1 + k t ≠ 0
  deterministic : DeterministicCostOfCapital P F CF V k T

/-- Given observable current value, the conditional expected return is a
random variable measurable with respect to the same date's information. -/
theorem costOfCapital_measurable (P : Measure Ω) (F : Filtration ℕ m)
    (CF V : Process Ω) (t : ℕ) (hknown : Measurable[F t] (V t)) :
    Measurable[F t] (costOfCapital P F CF V t) :=
  (stronglyMeasurable_condExp.measurable.div hknown).sub measurable_const

variable {P : Measure Ω} {v payoff : Ω → ℝ}

/-- Clearing a nonzero current value converts the net return into a gross payoff. -/
theorem return_iff_grossValue {r : ℝ} (hv : ∀ᵐ ω ∂P, v ω ≠ 0) :
    ((fun ω => payoff ω / v ω - 1) =ᵐ[P] fun _ => r) ↔
      (1 + r) • v =ᵐ[P] payoff := by
  apply eventually_congr
  filter_upwards [hv] with ω hω
  change payoff ω / v ω - 1 = r ↔ (1 + r) * v ω = payoff ω
  rw [sub_eq_iff_eq_add, div_eq_iff_mul_eq hω, add_comm r 1]

/-- Multiplication by a nonzero gross rate and division by it give equivalent
almost sure one-period valuation equations. -/
theorem grossValue_iff_discountedValue {g : ℝ} (hg : g ≠ 0) :
    (g • v =ᵐ[P] payoff) ↔ v =ᵐ[P] fun ω => payoff ω / g := by
  apply eventually_congr
  apply Eventually.of_forall
  intro ω
  change g * v ω = payoff ω ↔ v ω = payoff ω / g
  rw [eq_div_iff hg, mul_comm g]

variable [IsProbabilityMeasure P] {F : Filtration ℕ m} {CF V : Process Ω}
  {k : ℕ → ℝ} {T t : ℕ}

/-- The deterministic gross return times invested capital equals the conditional
expected payoff. This direction only clears the current firm value. -/
theorem onePeriodGrossValue (h : ValuationInputs P F CF V k T) (ht : t < T) :
    (1 + k t) • V t =ᵐ[P] P[CF (t + 1) + V (t + 1) | F t] :=
  (return_iff_grossValue (h.value_ne_zero t ht)).mp (h.deterministic t ht)

/-- The one-period discounted value derived from Definition 1.1 and Assumption 1.2. -/
theorem onePeriodValue (h : ValuationInputs P F CF V k T) (ht : t < T) :
    V t =ᵐ[P] fun ω => (P[CF (t + 1) + V (t + 1) | F t]) ω / (1 + k t) :=
  (grossValue_iff_discountedValue (h.gross_ne_zero t ht)).mp (onePeriodGrossValue h ht)

end MathFin.DCF
