/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Coefficient fields of a power series

## Main definitions

* `EscapesFiniteFields`: for each finite set of complex numbers, some coefficient of the
  series lies outside the field it generates over the rationals.

## Tags

power series, coefficient field, MSC 12H05
-/

@[expose] public section

namespace MathFinLib

open PowerSeries

/-- The coefficients of `a` lie in no field generated over `ℚ` by a finite set: for every finite
`S ⊆ ℂ` some coefficient is outside `ℚ(S)`. -/
def EscapesFiniteFields (a : PowerSeries ℂ) : Prop :=
  ∀ S : Finset ℂ, ∃ j, coeff j a ∉ IntermediateField.adjoin ℚ (S : Set ℂ)

end MathFinLib
