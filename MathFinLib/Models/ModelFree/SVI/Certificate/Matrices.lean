/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.RealRoots.Companion
public import MathFinLib.Probability.Analysis.RealRoots.SignVariations

/-! # The certificate matrices

Part of the polynomial-sign certificate assembly (#174).

Explicit denominator-free matrix constructions over the companion matrix of `RealRoots/Companion`.
Their correctness as a root-counting certificate is proved in `MatrixCertificate`.

## Main definitions

* `clearedHermite`: the Hermite matrix of `f` with weight `q` built from `scaledCompanion` and
  powers of the leading coefficient, so that no division by it occurs.
* `certificateMatrices`: the four cleared Hermite matrices of `P'` with weights `X²P²`, `XP²`,
  `X²P`, `XP`.
* `matrixCountFour`: the signed combination of the four signature tests.

## Main results

* `clearedHermite_symmetric`: `clearedHermite f q n` is symmetric.
* `exponent_bound`: for `n ≤ 9`, `i, j < n` and `r ≤ 22`, `i + j + r ≤ 38`.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*][BasuPollackRoy2006]

## Tags

Hermite matrices, root counting certificate, denominator-free, SVI, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib
namespace SVI
open Polynomial

/-- The finite-support version of formula (17). Correct denominator clearing
requires i+j+r ≤ 38 on q.support, proved below for the SVI size bounds. -/
noncomputable def clearedHermite (f q : ℝ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ∑ r ∈ q.support,
    q.coeff r * f.leadingCoeff ^ (38 - (i.val + j.val + r)) *
      Matrix.trace ((scaledCompanion f n) ^ (i.val + j.val + r))

theorem clearedHermite_symmetric (f q : ℝ[X]) (n : ℕ) :
    (clearedHermite f q n).IsSymm := by
  ext i j
  simp [clearedHermite, Matrix.transpose_apply, Nat.add_comm]

theorem exponent_bound (n : ℕ) (hn : n ≤ 9) (i j : Fin n) (r : ℕ) (hr : r ≤ 22) :
    i.val + j.val + r ≤ 38 := by omega

/-- The four denominator-cleared Hermite matrices of `P'` with weights `X²P²`, `XP²`, `X²P`, `XP`.
-/
noncomputable def certificateMatrices (P : ℝ[X]) : Fin 4 →
    Matrix (Fin P.derivative.natDegree) (Fin P.derivative.natDegree) ℝ :=
  ![clearedHermite P.derivative (X^2*P^2) P.derivative.natDegree,
    clearedHermite P.derivative (X*P^2) P.derivative.natDegree,
    clearedHermite P.derivative (X^2*P) P.derivative.natDegree,
    clearedHermite P.derivative (X*P) P.derivative.natDegree]

/-- The signed combination of the four signature tests, which is four times `badCriticalCount` for a
nonconstant polynomial of degree at most ten (`matrixCountFour_eq`). -/
noncomputable def matrixCountFour (P : ℝ[X]) : ℤ :=
  signatureTest (certificateMatrices P 0) + signatureTest (certificateMatrices P 1) -
    signatureTest (certificateMatrices P 2) - signatureTest (certificateMatrices P 3)

end SVI
end MathFinLib
