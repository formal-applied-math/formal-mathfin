/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Probability.Analysis.RealRoots.RankOneSignature
public import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-! # Signature of an orthogonal product

The signature of a weighted sum of squares is the sum of the signs of its weights, equivalent
forms have equal signatures, and the signature is additive over orthogonal products, degenerate
forms included (`formSignature_prod`).

## Main results

* `formSignature_weightedSumSquares`: the signature of `weightedSumSquares ℝ w` is
  `∑ i, SignType.sign (w i)`.
* `formSignature_eq_of_equivalent`: equivalent real quadratic forms have equal signature.
* `formSignature_prod`: for finite-dimensional `V`, `W`, the signature of `Q.prod R` is the
  sum of the signatures of `Q` and `R`, degenerate forms included.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*][BasuPollackRoy2006]

## Tags

quadratic form signature, orthogonal product, sum of squares signature, MSC 15A63, MSC 12D10
-/

@[expose] public section

namespace MathFin
open scoped BigOperators

private theorem sign_indicators (a : ℝ) :
    (SignType.sign a : ℤ) = (if 0 < a then (1 : ℤ) else 0) - (if a < 0 then 1 else 0) := by
  rcases lt_trichotomy a 0 with h | rfl | h <;> simp [sign_apply, *, not_lt_of_ge, le_of_lt]

/-- The signature of a weighted sum of squares is the sum of the signs of its weights. -/
theorem formSignature_weightedSumSquares {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    formSignature (QuadraticMap.weightedSumSquares ℝ w) = ∑ i, (SignType.sign (w i) : ℤ) := by
  classical
  unfold formSignature
  rw [QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  simp_rw [sign_indicators]
  rw [Finset.sum_sub_distrib]
  simp [Set.ncard_eq_toFinset_card']

/-- Equivalent real quadratic forms have the same signature (Sylvester's law of inertia). -/
theorem formSignature_eq_of_equivalent {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {Q : QuadraticForm ℝ V} {R : QuadraticForm ℝ W}
    (he : QuadraticMap.Equivalent Q R) : formSignature Q = formSignature R := by
  unfold formSignature
  rw [he.sigPos_eq, he.sigNeg_eq]

/-- Signature is additive under orthogonal products, including degenerate forms. -/
theorem formSignature_prod {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) :
    formSignature (Q.prod R) = formSignature Q + formSignature R := by
  classical
  obtain ⟨w, hw⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  obtain ⟨v, hv⟩ := QuadraticForm.equivalent_weightedSumSquares R
  have he : QuadraticMap.Equivalent ((QuadraticMap.weightedSumSquares ℝ w).prod
      (QuadraticMap.weightedSumSquares ℝ v))
      (QuadraticMap.weightedSumSquares ℝ (Sum.elim w v)) :=
    ⟨{ (LinearEquiv.sumArrowLequivProdArrow (Fin (Module.finrank ℝ V))
        (Fin (Module.finrank ℝ W)) ℝ ℝ).symm with
      map_app' := by rintro ⟨f, g⟩; simp [Fintype.sum_sum_type] }⟩
  rw [formSignature_eq_of_equivalent ((hw.prod hv).trans he), formSignature_eq_of_equivalent hw,
    formSignature_eq_of_equivalent hv]
  simp [formSignature_weightedSumSquares, Fintype.sum_sum_type]

end MathFin
