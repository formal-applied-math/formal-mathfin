/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.CovariancePSD
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The correlation triple: when three pairwise correlations are attainable

Three numbers can be the pairwise correlations of three random variables only when the
$3\times 3$ correlation matrix they fill is positive semidefinite (Bagaria, Calculation 18.7;
Embrechts–McNeil–Straumann (2002), the Gram-matrix argument). This file states the condition in
the Markowitz form the library prices portfolios in: the quadratic form of the correlation
matrix with off-diagonal entries $r_{12}, r_{13}, r_{23}$ is nonnegative on every weight
vector exactly when

$$1 - r_{12}^2 - r_{13}^2 - r_{23}^2 + 2 r_{12} r_{13} r_{23} \ge 0,$$

once two of the pairwise correlations lie in $[-1, 1]$
(`dotProduct_mulVec_correlationTriple_iff`); positive semidefiniteness forces the remaining
range itself (`abs_le_of_posSemidef_correlationTriple`). The determinant of the correlation
triple is exactly that expression (`det_correlationTriple`), so the matrix statement is PSD
$\iff$ nonnegative determinant (`posSemidef_correlationTriple_iff`). The range hypotheses are
load-bearing: with all three entries equal to $2$ the determinant condition holds
($5 \ge 0$) while the quadratic form fails on the weight $(1, -1, 0)$
(`exists_det_condition_not_posSemidef`), because a two-variable principal block already fails.
And the constraint binds real returns: since a covariance matrix of square-integrable returns
is positive semidefinite (`posSemidef_covariance`), three returns whose covariance matrix is
the correlation triple (the variances are then one) always satisfy the determinant condition
(`det_condition_of_covariance_eq_correlationTriple`) — no joint law of three real variables
carries the triple $(2, 2, 2)$, or any triple failing either clause.

The equicorrelated case, where the off-diagonal entries share one value, is
`posSemidef_equicorrelationMatrix_iff` in `Equicorrelation.lean`; there the determinant
condition reads $-1/2 \le r_{12} \le 1$.

## Main definitions

* `correlationTriple`: the $3\times 3$ matrix with unit diagonal and off-diagonal entries
  $r_{12}$, $r_{13}$, $r_{23}$, symmetric by construction.

## Main results

* `det_correlationTriple`: the determinant is
  $1 - r_{12}^2 - r_{13}^2 - r_{23}^2 + 2 r_{12} r_{13} r_{23}$.
* `posSemidef_correlationTriple_iff`: with $\lvert r_{13}\rvert \le 1$ and
  $\lvert r_{23}\rvert \le 1$, PSD $\iff$ that expression is nonnegative.
* `abs_le_of_posSemidef_correlationTriple`: PSD forces every $\lvert r_{ij}\rvert \le 1$.
* `dotProduct_mulVec_correlationTriple_iff`: the same equivalence with the matrix read as a
  Markowitz variance kernel, nonnegative on every weight vector.
* `exists_det_condition_not_posSemidef`: the determinant condition alone does not make the
  quadratic form nonnegative; the range hypotheses cannot be dropped.
* `det_condition_of_covariance_eq_correlationTriple`: the application to real returns — a
  covariance matrix of square-integrable returns shaped as the correlation triple satisfies
  the determinant condition.

## References

* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Calculation 18.7
* [Embrechts, McNeil and Straumann (2002)][EmbrechtsMcNeilStraumann2002]

## Tags

correlation matrix, correlation triple, positive semidefinite, attainable correlation,
portfolio variance, Markowitz, MSC 62H05, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Finset Matrix MeasureTheory ProbabilityTheory

/-- The **correlation triple**: the $3\times 3$ matrix with unit diagonal and off-diagonal
entries $r_{12}$, $r_{13}$, $r_{23}$, symmetric by construction. -/
noncomputable def correlationTriple (r₁₂ r₁₃ r₂₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, r₁₂, r₁₃], ![r₁₂, 1, r₂₃], ![r₁₃, r₂₃, 1]]

/-- The correlation triple is symmetric, hence Hermitian over `ℝ`. -/
lemma isHermitian_correlationTriple (r₁₂ r₁₃ r₂₃ : ℝ) :
    (correlationTriple r₁₂ r₁₃ r₂₃).IsHermitian :=
  IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [correlationTriple]

/-- The determinant of the correlation triple is the attainability expression
$1 - r_{12}^2 - r_{13}^2 - r_{23}^2 + 2 r_{12} r_{13} r_{23}$. -/
theorem det_correlationTriple (r₁₂ r₁₃ r₂₃ : ℝ) :
    (correlationTriple r₁₂ r₁₃ r₂₃).det
      = 1 - r₁₂ ^ 2 - r₁₃ ^ 2 - r₂₃ ^ 2 + 2 * r₁₂ * r₁₃ * r₂₃ := by
  simp [correlationTriple, Matrix.det_fin_three]
  ring

/-- The quadratic form of the correlation triple:
$x^2 + y^2 + z^2 + 2 r_{12} xy + 2 r_{13} xz + 2 r_{23} yz$. -/
private lemma correlationTriple_quadForm (r₁₂ r₁₃ r₂₃ : ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (correlationTriple r₁₂ r₁₃ r₂₃ *ᵥ x)
      = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * r₁₂ * x 0 * x 1 + 2 * r₁₃ * x 0 * x 2
        + 2 * r₂₃ * x 1 * x 2 := by
  have e00 : correlationTriple r₁₂ r₁₃ r₂₃ 0 0 = 1 := rfl
  have e01 : correlationTriple r₁₂ r₁₃ r₂₃ 0 1 = r₁₂ := rfl
  have e02 : correlationTriple r₁₂ r₁₃ r₂₃ 0 2 = r₁₃ := rfl
  have e10 : correlationTriple r₁₂ r₁₃ r₂₃ 1 0 = r₁₂ := rfl
  have e11 : correlationTriple r₁₂ r₁₃ r₂₃ 1 1 = 1 := rfl
  have e12 : correlationTriple r₁₂ r₁₃ r₂₃ 1 2 = r₂₃ := rfl
  have e20 : correlationTriple r₁₂ r₁₃ r₂₃ 2 0 = r₁₃ := rfl
  have e21 : correlationTriple r₁₂ r₁₃ r₂₃ 2 1 = r₂₃ := rfl
  have e22 : correlationTriple r₁₂ r₁₃ r₂₃ 2 2 = 1 := rfl
  rw [star_trivial]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, e00, e01, e02, e10, e11, e12, e20, e21,
    e22]
  ring

/-- **The correlation triple is a kernel exactly when its determinant condition holds**: with
$\lvert r_{13}\rvert \le 1$ and $\lvert r_{23}\rvert \le 1$, the matrix is positive semidefinite
if and only if
$1 - r_{12}^2 - r_{13}^2 - r_{23}^2 + 2 r_{12} r_{13} r_{23} \ge 0$
(Bagaria, Calculation 18.7, eq. (18.11); Embrechts–McNeil–Straumann (2002), the one inequality
beyond the pairwise ranges). The proof completes the square in the third coordinate: the
quadratic form is $(z + r_{13} x + r_{23} y)^2$ plus a two-variable form whose matrix has
diagonal $1 - r_{13}^2$, $1 - r_{23}^2$ and determinant exactly the attainability expression.
The ranges themselves are forced by positive semidefiniteness
(`abs_le_of_posSemidef_correlationTriple`), so the missing $\lvert r_{12}\rvert \le 1$ follows
from the right-hand side together with the two hypotheses, and the statement is symmetric in
content though not in form. -/
theorem posSemidef_correlationTriple_iff {r₁₂ r₁₃ r₂₃ : ℝ}
    (h₁₃ : |r₁₃| ≤ 1) (h₂₃ : |r₂₃| ≤ 1) :
    (correlationTriple r₁₂ r₁₃ r₂₃).PosSemidef ↔
      0 ≤ 1 - r₁₂ ^ 2 - r₁₃ ^ 2 - r₂₃ ^ 2 + 2 * r₁₂ * r₁₃ * r₂₃ := by
  refine ⟨fun h ↦ ?_, fun hcond ↦ ?_⟩
  · rw [← det_correlationTriple]
    rcases eq_or_ne (correlationTriple r₁₂ r₁₃ r₂₃).det 0 with h0 | h0
    · rw [h0]
    · exact (h.posDef_iff_det_ne_zero.2 h0).det_pos.le
  · refine posSemidef_iff_dotProduct_mulVec.2 ⟨isHermitian_correlationTriple r₁₂ r₁₃ r₂₃,
      fun x ↦ ?_⟩
    have ha : 0 ≤ 1 - r₁₃ ^ 2 := by nlinarith [abs_le.1 h₁₃]
    have hc : 0 ≤ 1 - r₂₃ ^ 2 := by nlinarith [abs_le.1 h₂₃]
    have hac : (1 - r₁₃ ^ 2) * (1 - r₂₃ ^ 2) - (r₁₂ - r₁₃ * r₂₃) ^ 2
        = 1 - r₁₂ ^ 2 - r₁₃ ^ 2 - r₂₃ ^ 2 + 2 * r₁₂ * r₁₃ * r₂₃ := by ring
    have h : 0 ≤ (1 - r₁₃ ^ 2) * (1 - r₂₃ ^ 2) - (r₁₂ - r₁₃ * r₂₃) ^ 2 := by
      rw [hac]; exact hcond
    have htwo (x y : ℝ) :
        0 ≤ (1 - r₁₃ ^ 2) * ((1 - r₁₃ ^ 2) * x ^ 2 + (1 - r₂₃ ^ 2) * y ^ 2
          + 2 * (r₁₂ - r₁₃ * r₂₃) * x * y) := by
      have hsquare : (1 - r₁₃ ^ 2) * ((1 - r₁₃ ^ 2) * x ^ 2 + (1 - r₂₃ ^ 2) * y ^ 2
          + 2 * (r₁₂ - r₁₃ * r₂₃) * x * y)
          = ((1 - r₁₃ ^ 2) * x + (r₁₂ - r₁₃ * r₂₃) * y) ^ 2
            + ((1 - r₁₃ ^ 2) * (1 - r₂₃ ^ 2) - (r₁₂ - r₁₃ * r₂₃) ^ 2) * y ^ 2 := by
        ring
      rw [hsquare, hac]
      nlinarith
    have hexpr : 0 ≤ (1 - r₁₃ ^ 2) * x 0 ^ 2 + (1 - r₂₃ ^ 2) * x 1 ^ 2
        + 2 * (r₁₂ - r₁₃ * r₂₃) * x 0 * x 1 := by
      rcases eq_or_lt_of_le ha with hzero | hpos
      · have hzero' : 1 - r₁₃ ^ 2 = 0 := hzero.symm
        have hb : r₁₂ - r₁₃ * r₂₃ = 0 := by
          rw [hzero'] at h
          have hsq : (r₁₂ - r₁₃ * r₂₃) ^ 2 ≤ 0 := by linarith
          exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
        rw [hzero', hb]
        simp only [zero_mul, mul_zero, add_zero, zero_add]
        exact mul_nonneg hc (sq_nonneg _)
      · have hdiv : (1 - r₁₃ ^ 2) * x 0 ^ 2 + (1 - r₂₃ ^ 2) * x 1 ^ 2
            + 2 * (r₁₂ - r₁₃ * r₂₃) * x 0 * x 1
          = (1 - r₁₃ ^ 2) * ((1 - r₁₃ ^ 2) * x 0 ^ 2 + (1 - r₂₃ ^ 2) * x 1 ^ 2
            + 2 * (r₁₂ - r₁₃ * r₂₃) * x 0 * x 1) / (1 - r₁₃ ^ 2) := by
          field_simp
        rw [hdiv]
        exact div_nonneg (htwo (x 0) (x 1)) (le_of_lt hpos)
    have hsquare : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * r₁₂ * x 0 * x 1 + 2 * r₁₃ * x 0 * x 2
        + 2 * r₂₃ * x 1 * x 2
        = (x 2 + r₁₃ * x 0 + r₂₃ * x 1) ^ 2 + ((1 - r₁₃ ^ 2) * x 0 ^ 2 + (1 - r₂₃ ^ 2) * x 1 ^ 2
          + 2 * (r₁₂ - r₁₃ * r₂₃) * x 0 * x 1) := by
      ring
    rw [correlationTriple_quadForm r₁₂ r₁₃ r₂₃ x, hsquare]
    exact add_nonneg (sq_nonneg _) hexpr

/-- A positive semidefinite correlation triple has every pairwise correlation in $[-1, 1]$: the
weight vectors $(1, \pm 1, 0)$, $(1, 0, \pm 1)$ and $(0, 1, \pm 1)$ are the two-variable
principal blocks. -/
theorem abs_le_of_posSemidef_correlationTriple {r₁₂ r₁₃ r₂₃ : ℝ}
    (h : (correlationTriple r₁₂ r₁₃ r₂₃).PosSemidef) :
    |r₁₂| ≤ 1 ∧ |r₁₃| ≤ 1 ∧ |r₂₃| ≤ 1 := by
  obtain ⟨-, hp⟩ := posSemidef_iff_dotProduct_mulVec.1 h
  have h12p : 0 ≤ 2 + 2 * r₁₂ := by
    have := hp ![1, 1, 0]
    rw [correlationTriple_quadForm r₁₂ r₁₃ r₂₃] at this
    simp at this
    linarith
  have h12n : 0 ≤ 2 - 2 * r₁₂ := by
    have := hp ![1, -1, 0]
    rw [correlationTriple_quadForm r₁₂ r₁₃ r₂₃] at this
    simp at this
    linarith
  have h13p : 0 ≤ 2 + 2 * r₁₃ := by
    have := hp ![1, 0, 1]
    rw [correlationTriple_quadForm r₁₂ r₁₃ r₂₃] at this
    simp at this
    linarith
  have h13n : 0 ≤ 2 - 2 * r₁₃ := by
    have := hp ![1, 0, -1]
    rw [correlationTriple_quadForm r₁₂ r₁₃ r₂₃] at this
    simp at this
    linarith
  have h23p : 0 ≤ 2 + 2 * r₂₃ := by
    have := hp ![0, 1, 1]
    rw [correlationTriple_quadForm r₁₂ r₁₃ r₂₃] at this
    simp at this
    linarith
  have h23n : 0 ≤ 2 - 2 * r₂₃ := by
    have := hp ![0, 1, -1]
    rw [correlationTriple_quadForm r₁₂ r₁₃ r₂₃] at this
    simp at this
    linarith
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The bridge form**: the correlation triple's quadratic form — its Markowitz reading as a
portfolio variance — is nonnegative on every weight vector exactly when
$1 - r_{12}^2 - r_{13}^2 - r_{23}^2 + 2 r_{12} r_{13} r_{23} \ge 0$, once
$\lvert r_{13}\rvert \le 1$ and $\lvert r_{23}\rvert \le 1$. The determinant condition and
these two ranges then force $\lvert r_{12}\rvert \le 1$ too
(`abs_le_of_posSemidef_correlationTriple`), so the statement is symmetric in content. -/
theorem dotProduct_mulVec_correlationTriple_iff {r₁₂ r₁₃ r₂₃ : ℝ}
    (h₁₃ : |r₁₃| ≤ 1) (h₂₃ : |r₂₃| ≤ 1) :
    (∀ w : Fin 3 → ℝ, 0 ≤ w ⬝ᵥ (correlationTriple r₁₂ r₁₃ r₂₃ *ᵥ w)) ↔
      0 ≤ 1 - r₁₂ ^ 2 - r₁₃ ^ 2 - r₂₃ ^ 2 + 2 * r₁₂ * r₁₃ * r₂₃ := by
  rw [← posSemidef_correlationTriple_iff h₁₃ h₂₃, posSemidef_iff_dotProduct_mulVec]
  simp only [isHermitian_correlationTriple, true_and]
  exact forall_congr' fun w ↦ by rw [star_trivial]

/-- The determinant condition alone does not make the quadratic form nonnegative: the triple
$(2, 2, 2)$ satisfies $1 - r_{12}^2 - r_{13}^2 - r_{23}^2 + 2 r_{12} r_{13} r_{23} = 5 \ge 0$,
yet the quadratic form fails on the weight $(1, -1, 0)$, which gives $-2$ — so the range
hypotheses in `posSemidef_correlationTriple_iff` cannot be dropped. -/
theorem exists_det_condition_not_posSemidef :
    ∃ r₁₂ r₁₃ r₂₃ : ℝ, 0 ≤ 1 - r₁₂ ^ 2 - r₁₃ ^ 2 - r₂₃ ^ 2 + 2 * r₁₂ * r₁₃ * r₂₃ ∧
      ¬ ∀ w : Fin 3 → ℝ, 0 ≤ w ⬝ᵥ (correlationTriple r₁₂ r₁₃ r₂₃ *ᵥ w) := by
  refine ⟨2, 2, 2, by norm_num, fun hall ↦ ?_⟩
  have hstar : (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ (correlationTriple 2 2 2 *ᵥ ![1, -1, 0])
      = star (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ (correlationTriple 2 2 2 *ᵥ ![1, -1, 0]) := by
    rw [star_trivial]
  have h1 := hall ![1, -1, 0]
  rw [hstar, correlationTriple_quadForm 2 2 2] at h1
  simp at h1
  linarith

/-- **The attainability constraint on real returns** (the sentence after Bagaria's eq.
(18.11)): three square-integrable returns whose covariance matrix is the correlation triple -
the variances are then one - satisfy the determinant condition. The covariance matrix of
returns is positive semidefinite (`posSemidef_covariance`), that forces the two ranges
(`abs_le_of_posSemidef_correlationTriple`), and the determinant condition follows
(`posSemidef_correlationTriple_iff`). -/
theorem det_condition_of_covariance_eq_correlationTriple {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : Fin 3 → Ω → ℝ} (hR : ∀ i, MemLp (R i) 2 μ)
    {r₁₂ r₁₃ r₂₃ : ℝ}
    (hcov : (Matrix.of fun i j ↦ cov[R i, R j; μ]) = correlationTriple r₁₂ r₁₃ r₂₃) :
    0 ≤ 1 - r₁₂ ^ 2 - r₁₃ ^ 2 - r₂₃ ^ 2 + 2 * r₁₂ * r₁₃ * r₂₃ := by
  have hPSD : (correlationTriple r₁₂ r₁₃ r₂₃).PosSemidef := by
    rw [← hcov]
    exact posSemidef_covariance R hR
  obtain ⟨-, h₁₃, h₂₃⟩ := abs_le_of_posSemidef_correlationTriple hPSD
  exact (posSemidef_correlationTriple_iff h₁₃ h₂₃).1 hPSD

end MathFinLib
