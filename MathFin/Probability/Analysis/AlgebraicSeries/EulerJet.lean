/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Complex.Basic

/-!
# Formal Euler jets

The formal Euler derivatives `(w d/dw)^i a` of a power series `a ∈ ℂ⟦w⟧`, indexed by
`Fin m`. The `n`-th coefficient of the `i`-th jet is `nⁱ aₙ`.

## Main definitions

* `eulerJet a i`: the formal Euler derivative `(w d/dw)^i a`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Euler operator, power series, formal derivative, American put, MSC 12H05, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

/-- The formal Euler derivative `(w d/dw)^i a`, with `n`-th coefficient `nⁱ aₙ`. -/
noncomputable def eulerJet {m : ℕ} (a : PowerSeries ℂ) (i : Fin m) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) ^ (i : ℕ) * PowerSeries.coeff n a

end MathFin.BlackScholes.AmericanPut.Hyper
