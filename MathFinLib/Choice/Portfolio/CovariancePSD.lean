/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.MarkowitzNAsset
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Covariance kernels are positive semidefinite (the self-dot variance identity)

The portfolio variance is the quadratic form `w ⬝ᵥ (Σ *ᵥ w)` of the covariance matrix
(`MarkowitzNAsset.lean`). This file shows that, for the covariance matrix `σ_{ij} = cov(R_i, R_j)`
of genuine square-integrable random returns, it is positive semidefinite.

The whole argument is the **self-dot identity**: Mathlib's `variance_sum'`
("the variance of a sum is the double sum of covariances") read backwards,
with `covariance_smul_left`/`covariance_smul_right` peeling the weights,
collapses the Markowitz double sum onto a single variance,

  `∑_{i,j} w_i w_j · cov(R_i, R_j) = cov(∑ w_i R_i, ∑ w_j R_j) = Var(∑ w_i R_i)`,

and a variance is non-negative. The quadratic form is non-negative *because it
IS a variance* — that is why covariance matrices are PSD.

## Main results

* `dotProduct_mulVec_covariance_eq_variance`: the Markowitz quadratic form with the
  genuine covariance matrix equals the variance of the portfolio return.
* `variance_equal_weights_of_uncorrelated`: equally weighted pairwise uncorrelated returns
  of common variance have portfolio variance equal to that variance divided by the asset count.
* `mulVec_covariance_eq_covariance`: the marginal variance `(Σw)ᵢ` is the covariance
  `cov(Rᵢ, ∑ wₖ Rₖ)` of the asset with the portfolio return.
* `dotProduct_mulVec_covariance_nonneg`: the capstone non-negativity.
* `posSemidef_covariance`: the covariance matrix is `Matrix.PosSemidef` — derived, not assumed.

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], Ch 7
* [H. Markowitz, *Portfolio selection*][Markowitz1952]

## Tags

covariance matrix, positive semidefinite, portfolio variance, Markowitz, variance of a sum,
quadratic form, MSC 91G10, MSC 62H05, JEL G11
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset Matrix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ι : Type*} [Fintype ι]

/-- **Self-dot variance identity**: the n-asset Markowitz quadratic form, evaluated
at the *genuine* covariance matrix `σ_{ij} = cov(R_i, R_j)` of square-integrable
random returns, is exactly the variance of the portfolio return `∑ wᵢ Rᵢ`:

  `w ⬝ᵥ (cov(R_·, R_·) *ᵥ w) = Var[∑ i, wᵢ • Rᵢ]`.

Mathlib's `variance_sum'` unfolds the portfolio variance into the double sum
of covariances; the `smul` lemmas peel the weights. No PSD assumption appears
anywhere. -/
theorem dotProduct_mulVec_covariance_eq_variance (w : ι → ℝ) (R : ι → Ω → ℝ)
    (hR : ∀ i, MemLp (R i) 2 μ) :
    w ⬝ᵥ (Matrix.of (fun i j ↦ cov[R i, R j; μ]) *ᵥ w) = Var[∑ i, w i • R i; μ] := by
  rw [variance_sum' fun i _ ↦ (hR i).const_smul (w i), dotProduct_mulVec_eq_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [covariance_smul_left, covariance_smul_right, of_apply]
  ring

/-- With pairwise uncorrelated assets of common variance, the equally weighted portfolio
has variance `v / n`. -/
theorem variance_equal_weights_of_uncorrelated [Nonempty ι] (R : ι → Ω → ℝ)
    (hR : ∀ i, MemLp (R i) 2 μ) {v : ℝ} (hvar : ∀ i, Var[R i; μ] = v)
    (hcov : ∀ i j, i ≠ j → cov[R i, R j; μ] = 0) :
    Var[∑ i, (Fintype.card ι : ℝ)⁻¹ • R i; μ] = v / Fintype.card ι := by
  rw [← dotProduct_mulVec_covariance_eq_variance (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) R hR,
    dotProduct_mulVec_const_of_diag _ v (Matrix.of fun i j ↦ cov[R i, R j; μ]) hcov
      (fun i ↦ (covariance_self (hR i).aestronglyMeasurable.aemeasurable).trans (hvar i))]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- The marginal variance `(Σ w)_i` of the market portfolio `∑ w_k R_k` is the covariance
`Cov(R_i, R_m)`, when `Σ` is the covariance matrix of the returns. -/
lemma mulVec_covariance_eq_covariance (R : ι → Ω → ℝ)
    (hR : ∀ i, MemLp (R i) 2 μ) (w : ι → ℝ) (i : ι) :
    ((Matrix.of fun j k ↦ cov[R j, R k; μ]) *ᵥ w) i = cov[R i, ∑ k, w k • R k; μ] := by
  rw [covariance_sum_right' (fun k _ ↦ (hR k).const_smul (w k)) (hR i)]
  simp only [mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [covariance_smul_right]; ring

/-- **N-asset portfolio variance non-negativity from random returns**: with the
genuine covariance matrix of square-integrable returns, the Markowitz portfolio
variance is non-negative — because it *is* the variance `Var[∑ wᵢ Rᵢ] ≥ 0`. -/
theorem dotProduct_mulVec_covariance_nonneg (w : ι → ℝ) (R : ι → Ω → ℝ)
    (hR : ∀ i, MemLp (R i) 2 μ) :
    0 ≤ w ⬝ᵥ (Matrix.of (fun i j ↦ cov[R i, R j; μ]) *ᵥ w) :=
  by rw [dotProduct_mulVec_covariance_eq_variance w R hR]; exact variance_nonneg _ μ

/-- **Covariance matrices are positive semidefinite** (in Mathlib's `Matrix.PosSemidef`
sense): the covariance matrix of square-integrable returns is symmetric
(`covariance_comm`) and its quadratic form is the variance of `∑ vᵢ Rᵢ`
(`dotProduct_mulVec_covariance_eq_variance`), hence non-negative. -/
theorem posSemidef_covariance (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 μ) :
    (Matrix.of fun i j ↦ cov[R i, R j; μ]).PosSemidef :=
  .of_dotProduct_mulVec_nonneg
    (IsHermitian.ext fun i j ↦ by simp only [of_apply, star_trivial]; exact covariance_comm _ _)
    fun v ↦ by rw [star_trivial]; exact dotProduct_mulVec_covariance_nonneg v R hR

end MathFinLib
