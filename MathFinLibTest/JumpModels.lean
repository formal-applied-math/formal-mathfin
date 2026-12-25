/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A Poisson random measure with jumps exists

The Itô–Lévy isometry and the theorems built on it take a `PoissonRandomMeasure` as data. Here
one exists for a jump measure that is not zero: jumps of size one at rate one.
-/

@[expose] public section

open MathFinLib MeasureTheory

namespace MathFinLibTest.JumpModels

example : Measure.dirac (1 : ℝ) ≠ 0 := IsProbabilityMeasure.ne_zero _

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
    Nonempty (PoissonRandomMeasure P (Measure.dirac (1 : ℝ))) :=
  exists_poissonRandomMeasure _

end MathFinLibTest.JumpModels
