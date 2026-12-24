/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Prime places, recurrence weights and the cut recurrence

Shared definitions for the coefficient recurrence at the branch points of the transform. The
coefficients `recurrenceCoeff γ r m = weight γ r m / m!` enter the recurrence `CutRecurrence`,
  which says that
`coeff n a + ∑_{m=2}^n recurrenceCoeff γ (-v + v u n) m coeff n (a ^ m) = 0` for every `n ≥ 2`,
  where
`u n ^ 2 = 1 - n`. `PrimePlace` records a ring homomorphism from a subring of `ℂ` containing the
data to a field of characteristic `p`, used to reduce the recurrence modulo a prime.

## Main definitions

* `PrimePlace v γ u p`: a homomorphism to a field of characteristic `p` from a subring of `ℂ`
  containing `v`, `γ`, all `u j` and the inverses of `1, …, p - 1`, sending `u p` to `1`.
* `weight γ r m`: `(-1)^(m-1) (γ (r + γ)^(m-1) - (γ - 1) (r + γ - 1)^(m-1))`.
* `recurrenceCoeff γ r m`: `weight γ r m / m!`.
* `CutRecurrence v γ u a`: normalization of `a` and the coefficient recurrence at each `n ≥ 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, exercise boundary, power series, recurrence, characteristic p, MSC 12H05,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open PowerSeries

/-- A place over a rational prime, on enough of the coefficient ring. -/
structure PrimePlace (v γ : ℂ) (u : ℕ → ℂ) (p : ℕ) where
  /-- The subring of `ℂ` on which the place is defined. -/
  S : Subring ℂ
  /-- The residue field. -/
  F : Type
  /-- The field structure on the residue field. -/
  [fld : Field F]
  /-- The residue field has characteristic `p`. -/
  [charP : CharP F p]
  /-- The reduction map from `S` to the residue field. -/
  f : S →+* F
  hv : v ∈ S
  hg : γ ∈ S
  hu : ∀ j, u j ∈ S
  hinv : ∀ j : ℕ, 0 < j → j < p → (j : ℂ)⁻¹ ∈ S
  hroot : f ⟨u p, hu p⟩ = 1

attribute [instance] PrimePlace.fld PrimePlace.charP

/-- Polynomial part of the coefficients before division by the factorial. -/
noncomputable def weight (γ r : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (m - 1) *
    (γ * (r + γ) ^ (m - 1) - (γ - 1) * (r + γ - 1) ^ (m - 1))

/-- The recurrence coefficient `weight γ r m / m!`. -/
noncomputable def recurrenceCoeff (γ r : ℂ) (m : ℕ) : ℂ :=
  weight γ r m / (m.factorial : ℂ)

/-- The normalized leading jumps at all the cuts, equation (H1): `a` has `coeff 0 a = 0` and
`coeff 1 a = 1`, `u n ^ 2 = 1 - n`, `v ≠ 0`, `v` and `γ` are real, and for each `n ≥ 2`,
`coeff n a + ∑_{m=2}^n recurrenceCoeff γ (-v + v u n) m coeff n (a ^ m) = 0`. -/
structure CutRecurrence (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ) : Prop where
  zero : coeff 0 a = 0
  one : coeff 1 a = 1
  root : ∀ n, u n ^ 2 = 1 - (n : ℂ)
  pos : v ≠ 0
  rv : star v = v
  rg : star γ = γ
  step : ∀ n : ℕ, 2 ≤ n →
    coeff n a + ∑ m ∈ Finset.Icc 2 n,
      recurrenceCoeff γ (-v + v * u n) m * coeff n (a ^ m) = 0

end MathFinLib.BlackScholes.AmericanPut.Hyper
