/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.BlackLitterman
public import MathFinLib.Choice.Portfolio.ConvexQPKKT
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# N-dimensional Black-Litterman posterior (matrix form)

`Choice/Portfolio/BlackLitterman.lean` gives the algebraic formulas for the scalar
mean and variance of a single asset with a single direct view. This file extends to
the **N-asset / m-view matrix** formulation, the standard form used in
production.

## Setup

* `π : Fin n → ℝ` — prior mean of expected returns.
* `Sg_inv : Matrix (Fin n) (Fin n) ℝ` — prior *precision* (inverse covariance).
* `Q : Fin m → ℝ` — view vector (target values).
* `P : Matrix (Fin m) (Fin n) ℝ` — view-selection matrix (which linear
  combinations of `μ` the views talk about).
* `Om_inv : Matrix (Fin m) (Fin m) ℝ` — view *precision* (inverse covariance
  of view noise).

## Posterior identities

In the Gaussian prior/view model, the Bayesian-conjugate update gives

  `posterior_precision = Sg_inv + Pᵀ · Om_inv · P`,             (additive precision)
  `posterior_precision · μ_post = Sg_inv · π + Pᵀ · Om_inv · Q`. (normal equation)

The matrix result takes the normal equation as the definition of the posterior mean
(`IsBLPosteriorMean`). For one direct view, `isMinOn_blLoss_condExp` derives the
conditional mean from the Gaussian model and proves its optimality.
When posterior precision is invertible, the posterior mean has the explicit
form

  `μ_post = (posterior_precision)⁻¹ · (Sg_inv · π + Pᵀ · Om_inv · Q)`.

This file proves: (a) the explicit form satisfies the normal equation,
(b) the solution to the normal equation is *unique* (when precision is
invertible), and (c) for positive semidefinite precisions, every solution of the
normal equation minimises the **mixed-estimation loss** of Theil and Goldberger,

  `½ (μ − π)ᵀ Sg_inv (μ − π) + ½ (Pμ − Q)ᵀ Om_inv (Pμ − Q)`,

the generalized-least-squares fit of `μ` to the prior and the views together — by
the KKT sufficiency theorem of `Choice/Portfolio/ConvexQPKKT.lean` with no constraints.

## Connection to the scalar formulas

With one asset and one direct view, take `P = (1)`, `Sg_inv = (1/s0sq)` and
`Om_inv = (1/s1sq)` for positive prior and view-noise variances. The scalar
posterior variance is the reciprocal of the sum of the two precisions.
The precision-weighted mean solves the normal equation
(`isBLPosteriorMean_one_dim`), so the matrix result gives the scalar
mixed-estimation minimum (`blackLitterman_one_dim_loss_le`).

## Main definitions

* `blPosteriorPrecision`: the posterior precision `Sg_inv + Pᵀ·Om_inv·P`.
* `blPrecisionWeightedMean`: the right-hand side `Sg_inv·π + Pᵀ·Om_inv·Q` of the normal equation.
* `IsBLPosteriorMean`: `μ_post` solves the Black-Litterman normal equation.
* `blPosteriorMean`: the explicit solution, the inverse of the posterior precision applied to
  the precision-weighted mean (when the posterior precision is invertible).
* `blLoss`: the Theil-Goldberger mixed-estimation loss, half the prior-precision-weighted squared
  distance from `π` plus half the view-precision-weighted squared distance of `P·μ` from `Q`.

## Main results

* `blPosteriorMean_satisfies_normal_eq`: when the posterior precision is invertible, the explicit
  form `blPosteriorMean` satisfies the normal equation `IsBLPosteriorMean`.
* `IsBLPosteriorMean.unique`: solution to the normal equation is unique
  (when posterior precision is invertible); dot-notation `h.unique`.
* `blLoss_eq_convexQP_obj`: for symmetric `Sg_inv` and `Om_inv`, the mixed-estimation loss
  `blLoss` is the convex QP objective `ConvexQP.obj` with Hessian the posterior precision, up to a
  constant.
* `IsBLPosteriorMean.blLoss_le`: a solution of the normal equation minimises `blLoss`
  when `Sg_inv` and `Om_inv` are positive semidefinite.
* `blackLitterman_one_dim_loss_le`: the precision-weighted scalar mean minimises the scalar
  mixed-estimation loss for positive prior and view variances.
* `isMinOn_blLoss_condExp`: the conditional mean minimizes that loss almost surely for
  one centered Gaussian observation error uncorrelated with the Gaussian prior, under
  joint Gaussianity.

## References

* [Black and Litterman, *Global portfolio optimization*][BlackLitterman1992]
* [Theil and Goldberger, *On pure and mixed statistical estimation in
  economics*][TheilGoldberger1961]

## Tags

Black-Litterman model, posterior precision, mixed estimation, Theil-Goldberger, normal equation,
investor views, generalized least squares, MSC 91G10, MSC 62F10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Matrix

/-- **N-dim BL posterior precision**: additive Bayesian update of precision.
`posterior_precision = prior_precision + view_precision`, where the view
precision is `Pᵀ · Om_inv · P` (the information about `μ` provided by the
linear views). -/
def blPosteriorPrecision {n m : ℕ}
    (Sg_inv : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ)
    (Om_inv : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Sg_inv + Pᵀ * Om_inv * P

/-- **N-dim BL precision-weighted mean RHS**: `Sg_inv · π + Pᵀ · Om_inv · Q`.
This is the RHS of the BL normal equation. -/
def blPrecisionWeightedMean {n m : ℕ}
    (π : Fin n → ℝ) (Q : Fin m → ℝ)
    (Sg_inv : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ)
    (Om_inv : Matrix (Fin m) (Fin m) ℝ) :
    Fin n → ℝ :=
  Sg_inv *ᵥ π + (Pᵀ * Om_inv) *ᵥ Q

/-- **N-dim BL posterior mean as the normal-equation solution** (variational
characterisation). A vector `μ_post : Fin n → ℝ` is a BL posterior mean iff
it satisfies

  `(Sg_inv + Pᵀ · Om_inv · P) · μ_post = Sg_inv · π + Pᵀ · Om_inv · Q`.

This characterisation does not require the precision to be invertible — it
is well-defined for any precision (the existence of a solution requires
the RHS to be in the column span of the LHS; uniqueness requires
invertibility). -/
def IsBLPosteriorMean {n m : ℕ}
    (μ_post π : Fin n → ℝ) (Q : Fin m → ℝ)
    (Sg_inv : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ)
    (Om_inv : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (blPosteriorPrecision Sg_inv P Om_inv).mulVec μ_post =
    blPrecisionWeightedMean π Q Sg_inv P Om_inv

/-- **Explicit form of the N-dim BL posterior mean** (when posterior
precision is invertible): apply the inverse to the precision-weighted mean. -/
noncomputable def blPosteriorMean {n m : ℕ}
    (π : Fin n → ℝ) (Q : Fin m → ℝ)
    (Sg_inv : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ)
    (Om_inv : Matrix (Fin m) (Fin m) ℝ) :
    Fin n → ℝ :=
  (blPosteriorPrecision Sg_inv P Om_inv)⁻¹ *ᵥ
    blPrecisionWeightedMean π Q Sg_inv P Om_inv

/-- **Explicit form satisfies the normal equation** (when posterior precision
is invertible). -/
theorem blPosteriorMean_satisfies_normal_eq {n m : ℕ}
    (π : Fin n → ℝ) (Q : Fin m → ℝ)
    (Sg_inv : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ)
    (Om_inv : Matrix (Fin m) (Fin m) ℝ)
    [Invertible (blPosteriorPrecision Sg_inv P Om_inv)] :
    IsBLPosteriorMean (blPosteriorMean π Q Sg_inv P Om_inv) π Q Sg_inv P Om_inv := by
  unfold IsBLPosteriorMean blPosteriorMean
  rw [Matrix.mulVec_mulVec]
  rw [Matrix.mul_inv_of_invertible]
  rw [Matrix.one_mulVec]

/-- **Uniqueness of the BL posterior mean** (when posterior precision is
invertible): any solution to the normal equation equals the explicit form. -/
theorem IsBLPosteriorMean.unique {n m : ℕ}
    {μ_post π : Fin n → ℝ} {Q : Fin m → ℝ}
    {Sg_inv : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) ℝ}
    {Om_inv : Matrix (Fin m) (Fin m) ℝ}
    [Invertible (blPosteriorPrecision Sg_inv P Om_inv)]
    (h : IsBLPosteriorMean μ_post π Q Sg_inv P Om_inv) :
    μ_post = blPosteriorMean π Q Sg_inv P Om_inv := by
  unfold IsBLPosteriorMean at h
  unfold blPosteriorMean
  rw [← h]
  rw [Matrix.mulVec_mulVec]
  rw [Matrix.inv_mul_of_invertible]
  rw [Matrix.one_mulVec]

/-- **n = 1 recovers the scalar posterior**: at `n = m = 1`, `P = 1`,
`Sg_inv = (1/s0sq)`, `Om_inv = (1/s1sq)`, the scalar `posteriorMean1d` is the
BL posterior mean — the 1-D case of the matrix normal equation, showing the
N-asset form specialises to `Choice/Portfolio/BlackLitterman`. -/
theorem isBLPosteriorMean_one_dim (π₀ Q₀ s0sq s1sq : ℝ) (h₀ : 0 < s0sq) (h₁ : 0 < s1sq) :
    IsBLPosteriorMean ![posteriorMean1d π₀ Q₀ s0sq s1sq] ![π₀] ![Q₀]
        (!![1 / s0sq]) (1 : Matrix (Fin 1) (Fin 1) ℝ) (!![1 / s1sq]) := by
  unfold IsBLPosteriorMean blPosteriorPrecision blPrecisionWeightedMean
  funext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_one,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  have hprecision : s0sq⁻¹ + s1sq⁻¹ ≠ 0 :=
    (add_pos (inv_pos.mpr h₀) (inv_pos.mpr h₁)).ne'
  rw [blackLitterman_mean_eq_precision_weighted π₀ Q₀ s0sq s1sq h₀ h₁]
  simp only [one_div]
  rw [mul_div_cancel₀ _ hprecision]
  simp only [div_eq_mul_inv]

/-- **Black–Litterman mixed-estimation loss** (Theil–Goldberger): half the
prior-precision-weighted squared distance of `μ` from the prior mean `π`, plus half the
view-precision-weighted squared residual of the views `P μ − Q`. -/
noncomputable def blLoss {n m : ℕ} (π : Fin n → ℝ) (Q : Fin m → ℝ)
    (Sg_inv : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin m) (Fin n) ℝ)
    (Om_inv : Matrix (Fin m) (Fin m) ℝ) (μ : Fin n → ℝ) : ℝ :=
  (1 / 2) * ((μ - π) ⬝ᵥ (Sg_inv *ᵥ (μ - π))) +
    (1 / 2) * ((P *ᵥ μ - Q) ⬝ᵥ (Om_inv *ᵥ (P *ᵥ μ - Q)))

/-- For symmetric precisions, the mixed-estimation loss is the convex QP objective
`ConvexQP.obj` with linear term `−(Sg_inv π + Pᵀ Om_inv Q)` and Hessian the posterior precision
`Sg_inv + Pᵀ Om_inv P`, plus a constant: expanding the two quadratics, the cross terms
are collected by symmetry and `(Pμ) ⬝ (Om_inv x) = μ ⬝ (Pᵀ Om_inv x)`. -/
lemma blLoss_eq_convexQP_obj {n m : ℕ} (π : Fin n → ℝ) (Q : Fin m → ℝ)
    {Sg_inv : Matrix (Fin n) (Fin n) ℝ} (hS : Sg_inv.IsSymm) (P : Matrix (Fin m) (Fin n) ℝ)
    {Om_inv : Matrix (Fin m) (Fin m) ℝ} (hO : Om_inv.IsSymm) (μ : Fin n → ℝ) :
    blLoss π Q Sg_inv P Om_inv μ =
      ConvexQP.obj (-blPrecisionWeightedMean π Q Sg_inv P Om_inv)
          (blPosteriorPrecision Sg_inv P Om_inv) μ +
        ((1 / 2) * (π ⬝ᵥ (Sg_inv *ᵥ π)) + (1 / 2) * (Q ⬝ᵥ (Om_inv *ᵥ Q))) := by
  have hPOP : (P *ᵥ μ) ⬝ᵥ (Om_inv *ᵥ (P *ᵥ μ)) = μ ⬝ᵥ ((Pᵀ * Om_inv * P) *ᵥ μ) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec μ Pᵀ, vecMul_transpose]
  have hPOQ : (P *ᵥ μ) ⬝ᵥ (Om_inv *ᵥ Q) = ((Pᵀ * Om_inv) *ᵥ Q) ⬝ᵥ μ := by
    rw [← mulVec_mulVec, dotProduct_comm _ μ, dotProduct_mulVec μ Pᵀ, vecMul_transpose]
  simp only [blLoss, ConvexQP.obj, blPrecisionWeightedMean, blPosteriorPrecision, mulVec_sub,
    sub_dotProduct, dotProduct_sub, add_mulVec, dotProduct_add, add_dotProduct, neg_dotProduct]
  rw [hO.dotProduct_mulVec_comm (x := Q) (y := P *ᵥ μ), hPOQ, hPOP,
    hS.dotProduct_mulVec_comm (x := π) (y := μ), dotProduct_comm (Sg_inv *ᵥ π) μ]
  ring

/-- **The Black–Litterman posterior mean minimises the mixed-estimation loss.** If
`μ_post` solves the normal equation and the prior and view precisions are positive
semidefinite, then `blLoss μ_post ≤ blLoss μ` for every `μ`: the posterior mean is the
generalized-least-squares fit of `μ` to the prior and the views (Theil–Goldberger mixed
estimation). Proof: `blLoss_eq_convexQP_obj` and the unconstrained case (`κ = Fin 0`) of
`kkt_sufficient_of_eq`, whose stationarity condition is the normal equation; the
posterior precision `Sg_inv + Pᵀ Om_inv P` is positive semidefinite as a sum of
positive semidefinite matrices. -/
theorem IsBLPosteriorMean.blLoss_le {n m : ℕ} {μ_post π : Fin n → ℝ} {Q : Fin m → ℝ}
    {Sg_inv : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin m) (Fin n) ℝ}
    {Om_inv : Matrix (Fin m) (Fin m) ℝ} (h : IsBLPosteriorMean μ_post π Q Sg_inv P Om_inv)
    (hS : Sg_inv.PosSemidef) (hO : Om_inv.PosSemidef) (μ : Fin n → ℝ) :
    blLoss π Q Sg_inv P Om_inv μ_post ≤ blLoss π Q Sg_inv P Om_inv μ := by
  have hS' : Sg_inv.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hO' : Om_inv.IsSymm := isHermitian_iff_isSymm.mp hO.isHermitian
  have hA : (blPosteriorPrecision Sg_inv P Om_inv).PosSemidef := by
    simpa [blPosteriorPrecision, conjTranspose_eq_transpose_of_trivial] using
      hS.add (hO.conjTranspose_mul_mul_same P)
  rw [blLoss_eq_convexQP_obj π Q hS' P hO', blLoss_eq_convexQP_obj π Q hS' P hO',
    add_le_add_iff_right]
  refine kkt_sufficient_of_eq (a := fun _ : Fin 0 ↦ 0) (b := fun _ ↦ 0) (ν := fun _ ↦ 0) hA
    (fun k ↦ k.elim0) ?_ μ fun k ↦ k.elim0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_add_eq_zero]
  exact Eq.symm h

/-- **Scalar Black–Litterman as mixed estimation.** With positive prior and view variances, the
precision-weighted posterior mean minimises the sum of the squared deviations from the prior
and view, each weighted by its precision. This is the one-dimensional instance of
`IsBLPosteriorMean.blLoss_le` for a direct view. -/
theorem blackLitterman_one_dim_loss_le (π Q s0sq s1sq : ℝ) (h₀ : 0 < s0sq) (h₁ : 0 < s1sq)
    (x : ℝ) :
    let loss (y : ℝ) := (1 / 2) * ((y - π) ^ 2 / s0sq + (y - Q) ^ 2 / s1sq)
    loss (posteriorMean1d π Q s0sq s1sq) ≤ loss x := by
  have hPSD (a : ℝ) (ha : 0 ≤ a) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    rw [← diagonal_vec1]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    exact ha
  have h := (isBLPosteriorMean_one_dim π Q s0sq s1sq h₀ h₁).blLoss_le
    (hPSD _ (one_div_pos.mpr h₀).le) (hPSD _ (one_div_pos.mpr h₁).le) ![x]
  dsimp only
  convert h using 1 <;>
    simp [blLoss, Matrix.mulVec, dotProduct, Matrix.cons_val_fin_one, Matrix.of_apply,
      div_eq_mul_inv] <;> ring

open MeasureTheory ProbabilityTheory

/-- **A Gaussian view as mixed estimation.** Almost surely, the conditional mean of `X`
given the view `X + ε` minimizes the one-view mixed-estimation loss. The regression formula
identifies the conditional mean and the matrix optimality theorem certifies the minimum. -/
theorem isMinOn_blLoss_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X ε : Ω → ℝ}
    (h : HasGaussianLaw (fun ω ↦ (X ω, ε ω)) P) (hX : Measurable X) (hε : Measurable ε)
    (hm : P[ε] = 0) (hc : cov[X, ε; P] = 0) (hx : 0 < Var[X; P]) (he : 0 < Var[ε; P]) :
    ∀ᵐ ω ∂P, IsMinOn (fun y : ℝ ↦ (1 / 2) *
      ((y - P[X]) ^ 2 / Var[X; P] + (y - (X ω + ε ω)) ^ 2 / Var[ε; P]))
      Set.univ (P[X | MeasurableSpace.comap (X + ε) inferInstance] ω) := by
  filter_upwards [condExp_eq_posteriorMean1d h hX hε hm hc hx he] with ω hω
  rw [hω]
  exact isMinOn_iff.2 fun y _ ↦ blackLitterman_one_dim_loss_le _ _ _ _ hx he y

end MathFinLib
