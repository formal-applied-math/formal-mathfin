/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Probability.Analysis.RealRoots.SignVariations
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! # Signature of a symmetric matrix from its characteristic polynomial

The sign variations of the characteristic coefficients compute the inertia signature of a real
symmetric matrix (`signatureTest_eq_matrixSignature`), and a positive scalar factor does not
change the test.

## Main definitions

* `matrixSignature`: the signature `sigPos - sigNeg` of the quadratic form of a real matrix.

## Main results

* `Matrix.toQuadraticForm'_apply_eq_dotProduct`, `Matrix.toQuadraticForm'_diagonal`,
  `Matrix.toQuadraticForm'_conj_unitary`, `Matrix.toQuadraticForm'_smul`: the quadratic form of a
  matrix is `x ⬝ᵥ M *ᵥ x`, a diagonal matrix gives a weighted sum of squares, unitary conjugation
  composes with the unitary, and scalars pull out.
* `sigPos_smul_of_pos`, `sigNeg_smul_of_pos`: a positive multiple of a quadratic form on a
  finite-dimensional real space has the same positive and negative indices.
* `signatureTest_eq_matrixSignature`: for a symmetric real matrix `M`, `signatureTest M` equals
  `matrixSignature M`, singular matrices included.
* `signatureTest_smul_pos`: for symmetric `M` and `c > 0`, `signatureTest (c • M)` equals
  `signatureTest M`.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*][BasuPollackRoy2006], Chapter 4

## Tags

matrix inertia, Descartes rule of signs, characteristic polynomial, symmetric matrix signature,
MSC 15A63, MSC 12D10
-/

@[expose] public section

namespace Matrix

/-- The quadratic form of a matrix evaluates as `x ⬝ᵥ M *ᵥ x`. -/
theorem toQuadraticForm'_apply_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : M.toQuadraticForm' x = dotProduct x (M *ᵥ x) := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- The quadratic form of a diagonal matrix is the weighted sum of squares. -/
theorem toQuadraticForm'_diagonal {n : ℕ} (w : Fin n → ℝ) :
    (diagonal w).toQuadraticForm' = QuadraticMap.weightedSumSquares ℝ w := by
  ext x
  simp only [toQuadraticForm'_apply_eq_dotProduct, dotProduct, mulVec_diagonal,
    QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The quadratic form of `Uᴴ * M * U` is that of `M` composed with `U`. -/
theorem toQuadraticForm'_conj_unitary {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin n) ℝ) :
    ((star (U : Matrix (Fin n) (Fin n) ℝ)) * M * (U : Matrix (Fin n) (Fin n) ℝ)).toQuadraticForm' =
      M.toQuadraticForm'.comp ((Matrix.UnitaryGroup.toLinearEquiv U).toLinearMap) := by
  ext x
  simp only [QuadraticMap.comp_apply, toQuadraticForm'_apply_eq_dotProduct]
  change dotProduct x
      ((star (U : Matrix (Fin n) (Fin n) ℝ) * M * (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) =
    dotProduct ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)
      (M *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x))
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  change dotProduct (vecMul x (U : Matrix (Fin n) (Fin n) ℝ).conjTranspose) _ = _
  rw [vecMul_conjTranspose]
  simp

/-- The quadratic form of a scalar multiple of a matrix is the scalar multiple. -/
theorem toQuadraticForm'_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (c • M).toQuadraticForm' = c • M.toQuadraticForm' := by
  ext x
  simp [toQuadraticForm'_apply_eq_dotProduct, Matrix.smul_mulVec, dotProduct_smul]

end Matrix

/-- A positive scalar multiple of a quadratic form has the same positive index. -/
theorem sigPos_smul_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (c : ℝ) (hc : 0 < c) : sigPos (c • Q) = sigPos Q := by
  have hpos (W : Submodule ℝ V) :
      ((c • Q).restrict W).PosDef ↔ (Q.restrict W).PosDef := by
    change (∀ x : W, x ≠ 0 → 0 < c * Q x) ↔ (∀ x : W, x ≠ 0 → 0 < Q x)
    simp only [mul_pos_iff_of_pos_left hc]
  apply le_antisymm
  · obtain ⟨W, hv, hp⟩ := exists_finrank_eq_sigPos_and_posDef (c • Q)
    rw [← hv]
    exact le_sigPos_of_posDef Q ((hpos W).mp hp)
  · obtain ⟨W, hv, hp⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hv]
    exact le_sigPos_of_posDef (c • Q) ((hpos W).mpr hp)

/-- A positive scalar multiple of a quadratic form has the same negative index. -/
theorem sigNeg_smul_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (c : ℝ) (hc : 0 < c) : sigNeg (c • Q) = sigNeg Q := by
  have he : -(c • Q) = c • (-Q) := by
    ext x
    simp
  rw [← sigPos_neg, he, sigPos_smul_of_pos _ c hc, sigPos_neg]

namespace MathFin
open Matrix Polynomial

/-- The signature `sigPos - sigNeg` of the quadratic form of a matrix. -/
noncomputable def matrixSignature {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℤ :=
  (sigPos M.toQuadraticForm' : ℤ) - (sigNeg M.toQuadraticForm' : ℤ)

/-- Characteristic sign variations compute the inertia signature of the
associated real quadratic form, even for singular matrices. -/
theorem signatureTest_eq_matrixSignature {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) : signatureTest M = matrixSignature M := by
  have hh : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have heq : (diagonal hh.eigenvalues).toQuadraticForm' =
      M.toQuadraticForm'.comp
          (Matrix.UnitaryGroup.toLinearEquiv hh.eigenvectorUnitary).toLinearMap := by
    rw [← toQuadraticForm'_conj_unitary]
    have hdiag := hh.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
      congrArg Matrix.toQuadraticForm' hdiag.symm
  have he : QuadraticMap.Equivalent M.toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ hh.eigenvalues) := by
    rw [← toQuadraticForm'_diagonal, heq]
    exact ⟨QuadraticMap.isometryEquivOfCompLinearEquiv _ _⟩
  unfold signatureTest matrixSignature
  rw [signatureTest_eq_root_counts M hM, he.sigPos_eq, he.sigNeg_eq,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    hh.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.countP_map, RCLike.ofReal_real_eq_id, Function.comp_def]
  simp only [id_eq, ← Finset.filter_val, ← Finset.card_def,
    Set.ncard_eq_toFinset_card' , Set.toFinset_ofPred]

/-- A positive common denominator does not change the sign certificate. -/
theorem signatureTest_smul_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) (c : ℝ) (hc : 0 < c) : signatureTest (c • M) = signatureTest M := by
  have hcs : (c • M).IsSymm := by
    ext i j
    simpa using congrArg (c * ·) (congrFun (congrFun hM i) j)
  rw [signatureTest_eq_matrixSignature _ hcs, signatureTest_eq_matrixSignature _ hM]
  unfold matrixSignature
  rw [toQuadraticForm'_smul, sigPos_smul_of_pos _ c hc,
    sigNeg_smul_of_pos _ c hc]

end MathFin
