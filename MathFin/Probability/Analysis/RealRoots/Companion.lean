/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs

/-! # The companion matrix is multiplication by the root

For `f ≠ 0`, `companion f f.natDegree` is the matrix of multiplication by the class of `X` in
`ℝ[X]/(f)`, in the power basis, with no irreducibility or squarefreeness assumed. Its
characteristic polynomial is `f` made monic, and traces of its powers are algebra traces.

## Main definitions

* `scaledCompanion`: `ℓ` times the companion matrix of `f / ℓ`, with `ℓ = leadingCoeff f`.
* `companion`: the companion matrix of `f` at size `n`, normalised by the leading coefficient.
* `hermite`: the Hermite matrix of `f` with weight `q` at size `n`; entry `(i, j)` is
  `∑ᵣ qᵣ·tr(Cⁱ⁺ʲ⁺ʳ)` for the companion matrix `C`.

## Main results

* `trace_companion_pow`: `tr(Cʳ) = leadingCoeff⁻¹ ^ r · tr(scaledCompanion ^ r)`.
* `hermite_symmetric`: the Hermite matrix `hermite f q n` is symmetric.
* `companion_eq_leftMulMatrix`: for `f ≠ 0`, `companion f f.natDegree` is the matrix of
  multiplication by `AdjoinRoot.root f` in the power basis of `AdjoinRoot f`.
* `companion_charpoly`: its characteristic polynomial is `f * C f.leadingCoeff⁻¹`.
* `trace_companion_pow_eq_algebraTrace`: the trace of its `r`-th power is the algebra trace of
  `(AdjoinRoot.root f)^r`.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*][BasuPollackRoy2006], Chapter 4

## Tags

companion matrix, characteristic polynomial, trace of powers, quotient algebra, MSC 15A63, MSC 12D10
-/

@[expose] public section

namespace MathFin
open Polynomial

/-- ℓ times the companion matrix of f/ℓ, where ℓ = leadingCoeff f.
Intended dimension: n = natDegree f, positive. -/
noncomputable def scaledCompanion (f : ℝ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if j.val + 1 = n then -f.coeff i.val
    else if i.val = j.val + 1 then f.leadingCoeff else 0

/-- The companion matrix of `f` at size `n`, normalised by the leading coefficient. -/
noncomputable def companion (f : ℝ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  f.leadingCoeff⁻¹ • scaledCompanion f n

/-- The Hermite matrix of `f` with weight `q` at size `n`: entry `(i, j)` is `∑ᵣ qᵣ·tr(Cⁱ⁺ʲ⁺ʳ)` for
the companion matrix `C`. -/
noncomputable def hermite (f q : ℝ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ∑ r ∈ q.support,
    q.coeff r * Matrix.trace ((companion f n) ^ (i.val + j.val + r))

theorem trace_companion_pow (f : ℝ[X]) (n r : ℕ) :
    Matrix.trace ((companion f n)^r) =
      f.leadingCoeff⁻¹ ^ r * Matrix.trace ((scaledCompanion f n)^r) := by
  simp [companion, _root_.smul_pow, Matrix.trace_smul]

theorem hermite_symmetric (f q : ℝ[X]) (n : ℕ) : (hermite f q n).IsSymm := by
  ext i j
  simp [hermite, Matrix.transpose_apply, Nat.add_comm]

/-- The concrete companion matrix really is multiplication by the residue
class of X in the full quotient algebra. No irreducibility or squarefreeness
is imposed. -/
theorem companion_eq_leftMulMatrix (f : ℝ[X]) (hf : f ≠ 0) :
    companion f f.natDegree =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis hf).basis (AdjoinRoot.root f) := by
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  rw [show AdjoinRoot.root f = (AdjoinRoot.powerBasis hf).gen from rfl,
    (AdjoinRoot.powerBasis hf).leftMulMatrix]
  ext i j
  simp only [companion, scaledCompanion, Matrix.smul_apply, smul_eq_mul,
    PowerBasis.minpolyGen_eq, AdjoinRoot.minpoly_powerBasis_gen,
    coeff_mul_C, AdjoinRoot.powerBasis_dim]
  change _ = if (j : ℕ) + 1 = f.natDegree then _ else _
  split_ifs <;> simp [hl, mul_comm]

theorem companion_charpoly (f : ℝ[X]) (hf : f ≠ 0) :
    (companion f f.natDegree).charpoly = f * C f.leadingCoeff⁻¹ := by
  rw [companion_eq_leftMulMatrix f hf]
  exact (charpoly_leftMulMatrix (AdjoinRoot.powerBasis hf)).trans
    (AdjoinRoot.minpoly_powerBasis_gen hf)

/-- Every matrix power computes the trace of the corresponding quotient
algebra element, including nilpotent directions at multiple roots. -/
theorem trace_companion_pow_eq_algebraTrace (f : ℝ[X]) (hf : f ≠ 0) (r : ℕ) :
    Matrix.trace ((companion f f.natDegree)^r) =
      Algebra.trace ℝ (AdjoinRoot f) ((AdjoinRoot.root f)^r) := by
  rw [companion_eq_leftMulMatrix f hf]
  change Matrix.trace (((Algebra.leftMulMatrix (AdjoinRoot.powerBasis hf).basis)
    (AdjoinRoot.root f))^r) = _
  rw [← map_pow]
  exact (Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis hf).basis _).symm

end MathFin
