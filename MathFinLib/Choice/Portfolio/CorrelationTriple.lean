/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.CovariancePSD
public import MathFinLib.Probability.Dependence.CorrelationTriple

/-!
# The attainability constraint on real returns

The correlation triple's determinant condition is a statement about a matrix
(`Probability/Dependence/CorrelationTriple.lean`). This file draws the consequence the
determinant condition has for real returns, one cell up: since the covariance matrix of
square-integrable returns is positive semidefinite (`posSemidef_covariance`), three returns
whose covariance matrix is the correlation triple — the variances are then one — always
satisfy the determinant condition. No joint law of three real variables carries an
unattainable triple such as $(2, 2, 2)$.

## Main results

* `det_condition_of_covariance_eq_correlationTriple`: a covariance matrix of
  square-integrable returns shaped as the correlation triple satisfies the determinant
  condition.
* `abs_le_of_covariance_eq_correlationTriple`: the same hypothesis forces every pairwise
  correlation into $[-1, 1]$ - no joint law of three real variables carries an unattainable
  triple such as $(2, 2, 2)$.

## References

* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Calculation 18.7
* [Embrechts, McNeil and Straumann (2002)][EmbrechtsMcNeilStraumann2002]
* [R. B. Nelsen, *An Introduction to Copulas*][Nelsen2006], §5.1

## Tags

correlation matrix, correlation triple, attainable correlation, covariance matrix,
positive semidefinite, portfolio variance, Markowitz, MSC 62H05, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Finset Matrix MeasureTheory ProbabilityTheory

/-- **The attainability constraint on real returns** (Bagaria, Calculation 18.7, the
standardization sentence): three square-integrable returns whose covariance matrix is the
correlation triple - the variances are then one - satisfy the determinant condition. The
covariance matrix of returns is positive semidefinite (`posSemidef_covariance`), which forces
the two ranges (`abs_le_of_posSemidef_correlationTriple`), and the determinant condition
follows (`posSemidef_correlationTriple_iff`). -/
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

/-- **The ranges a real covariance triple can carry**: three square-integrable returns whose
covariance matrix is the correlation triple have every pairwise correlation in $[-1, 1]$ - the
covariance matrix of returns is positive semidefinite (`posSemidef_covariance`), and positive
semidefiniteness forces the ranges (`abs_le_of_posSemidef_correlationTriple`). No joint law of
three real variables carries an unattainable triple such as $(2, 2, 2)$: its off-diagonal
entries lie outside these ranges. -/
theorem abs_le_of_covariance_eq_correlationTriple {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : Fin 3 → Ω → ℝ} (hR : ∀ i, MemLp (R i) 2 μ)
    {r₁₂ r₁₃ r₂₃ : ℝ}
    (hcov : (Matrix.of fun i j ↦ cov[R i, R j; μ]) = correlationTriple r₁₂ r₁₃ r₂₃) :
    |r₁₂| ≤ 1 ∧ |r₁₃| ≤ 1 ∧ |r₂₃| ≤ 1 :=
  abs_le_of_posSemidef_correlationTriple (by
    rw [← hcov]
    exact posSemidef_covariance R hR)

end MathFinLib
