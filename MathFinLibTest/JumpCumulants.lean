/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The cumulant theorem applies at an order the instances do not cover

The general cumulant theorem covers every order from the third on; the named per-order results
stop at the fourth. A check at the fifth order exercises the induction that the instances at
`n = 3, 4` do not reach.
-/

@[expose] public section

open MathFinLib MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLibTest.JumpCumulants

/-- The fifth cumulant per unit time is the general theorem at `n = 5`. -/
example (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ} (h : 0 ∈ interior (integrableExpSet id ν)) :
    iteratedDeriv 5 (jumpDiffusionExponent b σ Λ ν) 0 = Λ * ∫ x, x ^ 5 ∂ν :=
  iteratedDeriv_jumpDiffusionExponent_zero b σ Λ h (by omega)

end MathFinLibTest.JumpCumulants
