/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Roots of a real quadratic with nonpositive constant term

The two branches of the quadratic formula and their signs for a negative constant term.

## Main definitions

* `positiveRoot` and `negativeRoot`: the two branches of the quadratic formula.

## Main results

* `roots_equations`: both branches solve the equation for a nonnegative discriminant parameter.
* `roots_signs`: the roots have opposite signs when the constant term is strictly negative.
* `roots_sum_product`: the roots satisfy Viète's relations.

## Tags

quadratic formula, roots, MSC 12D10
-/

@[expose] public section

namespace MathFinLib

/-- The upper branch `(-β + Real.sqrt (β ^ 2 + 4 * ρ)) / 2` of the quadratic formula for
`z ^ 2 + β * z - ρ = 0`. -/
noncomputable def positiveRoot (β ρ : ℝ) : ℝ :=
  (-β + Real.sqrt (β ^ 2 + 4 * ρ)) / 2

/-- The lower branch `(-β - Real.sqrt (β ^ 2 + 4 * ρ)) / 2` of the quadratic formula for
`z ^ 2 + β * z - ρ = 0`. -/
noncomputable def negativeRoot (β ρ : ℝ) : ℝ :=
  (-β - Real.sqrt (β ^ 2 + 4 * ρ)) / 2

theorem roots_equations {β ρ : ℝ} (hρ : 0 ≤ ρ) :
    positiveRoot β ρ ^ 2 + β * positiveRoot β ρ - ρ = 0 ∧
    negativeRoot β ρ ^ 2 + β * negativeRoot β ρ - ρ = 0 := by
  have hsq := Real.sq_sqrt (show 0 ≤ β ^ 2 + 4 * ρ by positivity)
  unfold positiveRoot negativeRoot
  constructor <;> nlinarith

theorem roots_signs {β ρ : ℝ} (hρ : 0 < ρ) :
    0 < positiveRoot β ρ ∧ negativeRoot β ρ < 0 := by
  have hsq := Real.sq_sqrt (show 0 ≤ β ^ 2 + 4 * ρ by positivity)
  have hs := Real.sqrt_nonneg (β ^ 2 + 4 * ρ)
  unfold positiveRoot negativeRoot
  constructor <;> nlinarith

theorem roots_sum_product {β ρ : ℝ} (hρ : 0 ≤ ρ) :
    positiveRoot β ρ + negativeRoot β ρ = -β ∧
      positiveRoot β ρ * negativeRoot β ρ = -ρ := by
  have hsq := Real.sq_sqrt (show 0 ≤ β ^ 2 + 4 * ρ by positivity)
  unfold positiveRoot negativeRoot
  constructor <;> nlinarith

end MathFinLib
