/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Performance.Ratios
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Choice.Portfolio.CAPMEquilibrium
public import MathFinLib.Choice.Portfolio.ConvexQPKKT
public import MathFinLib.Choice.Portfolio.CovariancePSD
public import MathFinLib.Choice.Portfolio.Markowitz
public import MathFinLib.Choice.Portfolio.TangentPortfolio
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# N-asset Markowitz from constrained-variance Lagrangian (first principles)

The 2-asset Sharpe-ratio file (`Choice/Portfolio/SharpeFOCDerivation.lean`)
derives the cross-product FOC `r₂(Σw)₁ = r₁(Σw)₂` from `d(Sh²)/dw = 0`.
This file extends the first-principles derivation to N assets, but for the
*constrained variance minimization* formulation —
which is the textbook Markowitz statement and gives the canonical
Lagrangian FOC `Σw = lam_1 · 1 + lam_2 · μ`.

## The problem

Minimize `(1/2) · w^T Σ w` (portfolio variance) subject to

  * `1^T w = 1` (budget constraint),
  * `μ^T w = m` (expected-return target).

## The Lagrangian

`L(w, lam_1, lam_2) := (1/2) · w^T Σ w − lam_1 · (1^T w − 1) − lam_2 · (μ^T w − m)`.

## The FOC (textbook derivation)

`∂L/∂w_i = (Σw)_i − lam_1 − lam_2 · μ_i = 0`,    i.e.,    `Σw = lam_1 · 1 + lam_2 · μ`.

This says that the marginal variance vector `Σw` lies in the span of the two
constraint normals `1` and `μ`.

## Variational characterisation

A portfolio `w` is a **constrained variance critical point** if for every
admissible perturbation `δw` (orthogonal to budget and expected-return
normals, i.e., `1^T δw = 0` and `μ^T δw = 0`),

  `(Σw)^T δw = 0`.

For symmetric `Σ` this is the vanishing of `d/dt [(1/2) (w + t δw)^T Σ (w + t δw)] |_{t=0}`:
`quadratic_form_perturb_linear_coeff` identifies `(Σw)^T δw` as the linear coefficient of
that polynomial in `t` (no derivative statement is proved).

## Main definitions

* `IsConstrainedVarianceCriticalPoint`: `w` is a critical point of `(1/2) wᵀ Σ w` under the
  budget constraint `1ᵀ w = 1` and the return constraint `μᵀ w = m`, in the variational form:
  `(Σw)ᵀ δw = 0` for every perturbation `δw` orthogonal to `1` and `μ`.

## Main results

* `isCriticalPoint_of_lagrangian_FOC` (forward direction): if `Σw = lam_1 ·
  1 + lam_2 · μ` componentwise, then `w` is a constrained-variance critical
  point. *Proof*: direct algebra — substitute the FOC, use the
  perturbation's orthogonality to the constraint normals.
* `quadratic_form_perturb_linear_coeff`: the explicit linear coefficient `(Σw) · δw` of a
  perturbation of `(1/2) wᵀΣw` for symmetric `Σ` — the directional-derivative content
  underlying the FOC.
* `lagrangian_FOC_of_isMin`, `isMin_iff_lagrangian_FOC`: necessity. A minimiser of the
  variance over the budget and return constraints has `Σw ∈ span {1, μ}`
  (`kkt_necessary_of_eq`, from the finite-dimensional duality
  `exists_fun_eq_sum_smul_of_dotProduct_eq_zero`), so for positive semidefinite `Σ` the
  Lagrangian FOC characterises the minimum-variance portfolio.
* `dotProduct_mulVec_le_of_lagrangian_FOC`: for positive semidefinite `Σ`, a portfolio
  meeting both constraints and the Lagrangian FOC has the least variance among all
  portfolios meeting the same constraints — the KKT sufficiency theorem
  `kkt_sufficient_of_eq` (`Choice/Portfolio/ConvexQPKKT.lean`) for the QP `min ½ wᵀΣw`.
* `lagrangian_FOC_of_variance_isMin`: necessity for square-integrable random returns, from
  `lagrangian_FOC_of_isMin` through `dotProduct_mulVec_covariance_eq_variance`.
* `isMinOn_variance_iff_lagrangian_FOC`: the corresponding characterization of a
  minimum-variance portfolio by its covariance with the assets.
* `isMin_iff_eq_two_fund`, `isMinOn_variance_iff_eq_two_fund`: the two-fund theorem. For a positive
  definite covariance matrix the minimum-variance portfolios are the mixes of any two of them.
* `exists_isMinOn_variance`: such portfolios exist at every expected return, when two assets have
  different expected returns.
* `isTangentPortfolioN_covariance_and_variance_le`: the tangent-portfolio theorem for random
  returns, from `variance_le_of_lagrangian_FOC`.
* `posSemidef_covariance`, `variance_le_of_lagrangian_FOC`: the same for the covariance
  matrix of square-integrable random returns, whose positive semidefiniteness is derived
  (`posSemidef_covariance`, `Choice/Portfolio/CovariancePSD.lean`), stated for the variance of
  the portfolio return itself.
* `isTangentPortfolioN_and_dotProduct_mulVec_le`: a portfolio with `Σw = λ(μ − r_f)` is a tangent
  portfolio and has the least variance at its budget and expected return.
* `dotProduct_mulVec_minVarWeightTwo_le`: the closed-form two-asset weight minimises the variance
  `w ⬝ᵥ (covTwo *ᵥ w)`.
* Two assets: `portfolioVarTwo_eq_variance` identifies the closed form `portfolioVarTwo`
  (`Choice/Portfolio/Markowitz.lean`) with `Var[w R₁ + (1 − w) R₂]`;
  `covTwo_mulVec_minVarWeightTwo` shows that at the minimum-variance
  weight each asset's marginal variance `(Σw)ᵢ` equals `V_min` (for `D ≠ 0`), so
  (`isConstrainedVarianceCriticalPoint_minVarWeightTwo`) that weight satisfies the budget-only
  Lagrangian FOC with multiplier `V_min`.
* `isMinOn_variance_two_asset_and_eq_minPortfolioVarTwo`: the two-asset weight minimizes the
  actual portfolio variance and attains the closed-form value for `D > 0`.
* `variance_two_asset_min_eq_zero_of_perfect_anticorr`: with positive volatilities and
  perfect anticorrelation the actual portfolio variance at that weight vanishes.
* `sharpe_le_of_covariance_proportional`: a portfolio whose covariances with the assets are a
  positive multiple of the excess returns attains the maximal Sharpe ratio.

## What is *not* in this file

Necessity is proved for minimisers (`lagrangian_FOC_of_isMin`), not for the weaker notion of a
critical point: a point with `(Σw)ᵀδw = 0` on the admissible directions is a critical point
(`IsConstrainedVarianceCriticalPoint`), and for positive semidefinite `Σ` such a point is
already a minimiser, but that converse of `isCriticalPoint_of_lagrangian_FOC` is not stated.

## Why this is "first principles"

`Choice/Portfolio/Markowitz.lean` states the two-asset minimum-variance weight in closed form and
`Choice/Portfolio/MarkowitzNAsset.lean` the n-asset variance identities. This file derives the
optimality of Lagrangian-FOC weights from the constrained variance-minimization problem,
for N assets with budget and target-return constraints (the standard textbook setup).

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], ch. 7
* [Boyd and Vandenberghe, *Convex Optimization*][BoydVandenberghe2004], §5.5.3
* [H. Markowitz, *Portfolio selection*][Markowitz1952]
* [Sharpe, *Capital asset prices*][Sharpe1964]
* [R. C. Merton, *An analytic derivation of the efficient portfolio frontier*][Merton1972], §II

## Tags

Markowitz, mean-variance optimization, Lagrangian, first-order condition, two-fund separation,
minimum variance, constrained optimization, MSC 91G10, MSC 90C25, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Finset Matrix

/-- **Constrained-variance critical-point property** (variational form):
`w` is a critical point of `(1/2) w^T Σ w` subject to `1^T w = 1` and
`μ^T w = m` if, for every admissible perturbation `δw` (orthogonal to
both constraint normals), the directional derivative `(Σw) · δw` vanishes. -/
def IsConstrainedVarianceCriticalPoint {ι : Type*} [Fintype ι] (Sg : Matrix ι ι ℝ)
    (μ w : ι → ℝ) : Prop :=
  ∀ δw : ι → ℝ, (∑ i, δw i) = 0 → (∑ i, μ i * δw i) = 0 → (Sg *ᵥ w) ⬝ᵥ δw = 0

/-- **Forward direction of the Lagrangian FOC characterisation**: if there
exist scalars `lam_1, lam_2` such that `(Σw)_i = lam_1 + lam_2 · μ_i` for every
asset `i`, then `w` is a constrained-variance critical point.

The "Lagrangian FOC" `Σw = lam_1 · 1 + lam_2 · μ` is the textbook
characterisation of efficient portfolios. This direction (FOC ⟹ critical
point) is proved here, together with FOC ⟹ global minimum for positive
semidefinite `Σ` (`dotProduct_mulVec_le_of_lagrangian_FOC`); that every
variance-minimising portfolio satisfies the FOC is `lagrangian_FOC_of_isMin`.

Proof: substitute the FOC into the directional-derivative sum and use the
perturbation's orthogonality to the constraint normals (`∑ δw = 0` kills
the `lam_1` term, `∑ μ δw = 0` kills the `lam_2 μ` term). -/
theorem isCriticalPoint_of_lagrangian_FOC {ι : Type*} [Fintype ι] (Sg : Matrix ι ι ℝ)
    (μ w : ι → ℝ) (lam_1 lam_2 : ℝ) (h_FOC : ∀ i, (Sg *ᵥ w) i = lam_1 + lam_2 * μ i) :
    IsConstrainedVarianceCriticalPoint Sg μ w := by
  intro δw h_sum_zero h_mu_zero
  -- ∑ (Σw)_i · δw_i = ∑ (lam_1 + lam_2 μ_i) · δw_i
  --                 = lam_1 · ∑ δw_i + lam_2 · ∑ μ_i δw_i
  --                 = lam_1 · 0 + lam_2 · 0 = 0
  have h_subst : (Sg *ᵥ w) ⬝ᵥ δw = ∑ i, (lam_1 + lam_2 * μ i) * δw i := by
    unfold dotProduct
    exact sum_congr rfl fun i _ ↦ by rw [h_FOC i]
  rw [h_subst]
  -- ∑ (lam_1 + lam_2 μ i) · δw i = lam_1 · ∑ δw + lam_2 · ∑ μ δw
  have h_split : ∑ i, (lam_1 + lam_2 * μ i) * δw i =
      lam_1 * (∑ i, δw i) + lam_2 * (∑ i, μ i * δw i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h_split, h_sum_zero, h_mu_zero]
  ring

/-- **Directional derivative of the variance objective at `w` in direction
`δw`**, for *symmetric* `Sg`:

  `d/dt [(1/2) (w + t δw)^T Σ (w + t δw)] |_{t=0} = (Σw)^T δw`.

This is the calculus content underlying the FOC. Proof: expand the
quadratic in `t`, the linear coefficient is `(1/2) · [(δw)^T Σ w + w^T Σ δw]`,
which for symmetric `Σ` equals `(Σw)^T δw`.

(No `HasDerivAt` statement is proved: the identity below is the linear
coefficient of the polynomial `t ↦ ½ (w + t δw)ᵀ Σ (w + t δw)`, stated
algebraically.) -/
lemma quadratic_form_perturb_linear_coeff {ι : Type*} [Fintype ι] (Sg : Matrix ι ι ℝ)
    (w δw : ι → ℝ) (h_symm : Sg.IsSymm) :
    (1 / 2 : ℝ) * (δw ⬝ᵥ (Sg *ᵥ w) + w ⬝ᵥ (Sg *ᵥ δw)) = (Sg *ᵥ w) ⬝ᵥ δw := by
  have h : w ⬝ᵥ (Sg *ᵥ δw) = (Sg *ᵥ w) ⬝ᵥ δw := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h_symm.eq]
  rw [h, dotProduct_comm δw]
  ring

/-! ### Global optimality of the Lagrangian FOC (KKT sufficiency) -/

section Global

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The budget and return constraints as the two linear equations `a k ⬝ᵥ x = b k` of
`ConvexQP`: `∑ xᵢ = 1` and `∑ xᵢ μᵢ = m`. -/
lemma forall_dotProduct_budget_return_iff (x μ : ι → ℝ) (m : ℝ) :
    (∀ k, ![fun _ ↦ (1 : ℝ), μ] k ⬝ᵥ x = ![1, m] k) ↔ ∑ i, x i = 1 ∧ x ⬝ᵥ μ = m := by
  simp [Fin.forall_fin_two, dotProduct, mul_comm]

/-- **The Lagrangian FOC is sufficient for minimum variance.** Let `Σ` be positive
semidefinite and let `w` meet the budget `∑ wᵢ = 1` and the return target `∑ wᵢ μᵢ = m`.
If `(Σw)ᵢ = λ₁ + λ₂ μᵢ` for every asset, then `w` has the least variance among all
portfolios meeting the same two constraints.

This is `kkt_sufficient_of_eq` for the QP `min ½ wᵀΣw` with the equality constraints
`1 ⬝ᵥ w = 1`, `μ ⬝ᵥ w = m` and multipliers `(λ₁, λ₂)`. That every
minimiser satisfies the FOC is `lagrangian_FOC_of_isMin`; the two together are
`isMin_iff_lagrangian_FOC`. -/
theorem dotProduct_mulVec_le_of_lagrangian_FOC {Sg : Matrix ι ι ℝ} (hSg : Sg.PosSemidef)
    {μ w : ι → ℝ} {m lam₁ lam₂ : ℝ} (hw₁ : ∑ i, w i = 1) (hwμ : w ⬝ᵥ μ = m)
    (h_FOC : ∀ i, (Sg *ᵥ w) i = lam₁ + lam₂ * μ i) {v : ι → ℝ} (hv₁ : ∑ i, v i = 1)
    (hvμ : v ⬝ᵥ μ = m) :
    w ⬝ᵥ (Sg *ᵥ w) ≤ v ⬝ᵥ (Sg *ᵥ v) := by
  have hfeas (x : ι → ℝ) (h₁ : ∑ i, x i = 1) (hμ : x ⬝ᵥ μ = m) :
      ∀ k, ![fun _ ↦ (1 : ℝ), μ] k ⬝ᵥ x = ![1, m] k :=
    (forall_dotProduct_budget_return_iff x μ m).2 ⟨h₁, hμ⟩
  have hstat : 0 + Sg *ᵥ w = ∑ k, ![lam₁, lam₂] k • ![fun _ ↦ (1 : ℝ), μ] k := by
    rw [zero_add]
    funext i
    simp [Finset.sum_apply, Fin.sum_univ_two, h_FOC]
  have key := kkt_sufficient_of_eq hSg (hfeas w hw₁ hwμ) hstat v (hfeas v hv₁ hvμ)
  simp only [ConvexQP.obj, zero_dotProduct, zero_add] at key
  linarith

/-- **The Lagrangian FOC is necessary for minimum variance.** If `w` meets the budget `∑ wᵢ = 1`
and the return target `∑ wᵢ μᵢ = m` and has the least variance among the portfolios meeting
them, then `(Σw)ᵢ = λ₁ + λ₂ μᵢ` for every asset, for some multipliers `λ₁, λ₂`: that is,
`Σw ∈ span {1, μ}`. This is `kkt_necessary_of_eq` for the QP `min ½ wᵀΣw`. Only the symmetry of
`Σ` is used, and no constraint qualification (the constraints are affine). -/
theorem lagrangian_FOC_of_isMin {Sg : Matrix ι ι ℝ} (hSg : Sg.IsSymm)
    {μ w : ι → ℝ} {m : ℝ} (hw₁ : ∑ i, w i = 1) (hwμ : w ⬝ᵥ μ = m)
    (hmin : ∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = m → w ⬝ᵥ (Sg *ᵥ w) ≤ v ⬝ᵥ (Sg *ᵥ v)) :
    ∃ lam₁ lam₂ : ℝ, ∀ i, (Sg *ᵥ w) i = lam₁ + lam₂ * μ i := by
  obtain ⟨ν, hν⟩ := kkt_necessary_of_eq (c := 0) (a := ![fun _ ↦ (1 : ℝ), μ]) (b := ![1, m])
    hSg ((forall_dotProduct_budget_return_iff w μ m).2 ⟨hw₁, hwμ⟩) fun v hv ↦ by
      obtain ⟨hv₁, hvμ⟩ := (forall_dotProduct_budget_return_iff v μ m).1 hv
      have := hmin v hv₁ hvμ
      simp only [ConvexQP.obj, zero_dotProduct, zero_add]
      linarith
  refine ⟨ν 0, ν 1, fun i ↦ ?_⟩
  have := congr_fun hν i
  simpa [Finset.sum_apply, Fin.sum_univ_two] using this

/-- **Markowitz's first-order conditions characterise the minimum-variance portfolio.** For
positive semidefinite `Σ` and a portfolio `w` meeting the budget and the return target, `w` has
the least variance among the portfolios meeting them iff `Σw ∈ span {1, μ}`, that is
`(Σw)ᵢ = λ₁ + λ₂ μᵢ` for every asset and some `λ₁, λ₂`. The two directions are
`lagrangian_FOC_of_isMin` and `dotProduct_mulVec_le_of_lagrangian_FOC`. -/
theorem isMin_iff_lagrangian_FOC {Sg : Matrix ι ι ℝ} (hSg : Sg.PosSemidef)
    {μ w : ι → ℝ} {m : ℝ} (hw₁ : ∑ i, w i = 1) (hwμ : w ⬝ᵥ μ = m) :
    (∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = m → w ⬝ᵥ (Sg *ᵥ w) ≤ v ⬝ᵥ (Sg *ᵥ v)) ↔
      ∃ lam₁ lam₂ : ℝ, ∀ i, (Sg *ᵥ w) i = lam₁ + lam₂ * μ i :=
  ⟨lagrangian_FOC_of_isMin (isHermitian_iff_isSymm.mp hSg.isHermitian) hw₁ hwμ,
    fun ⟨_, _, h⟩ _ hv₁ hvμ ↦ dotProduct_mulVec_le_of_lagrangian_FOC hSg hw₁ hwμ h hv₁ hvμ⟩

/-- **Markowitz for random returns.** For square-integrable returns `R`, a portfolio `w`
meeting the budget and the return target whose covariances with the assets satisfy the
Lagrangian FOC `∑ⱼ cov(Rᵢ, Rⱼ) wⱼ = λ₁ + λ₂ μᵢ` minimises the variance of the portfolio
return `∑ wᵢ Rᵢ` among all portfolios meeting the same constraints. The positive
semidefiniteness that `dotProduct_mulVec_le_of_lagrangian_FOC` needs is derived
(`posSemidef_covariance`), not assumed. -/
theorem variance_le_of_lagrangian_FOC {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    {μ w : ι → ℝ} {m lam₁ lam₂ : ℝ} (hw₁ : ∑ i, w i = 1) (hwμ : w ⬝ᵥ μ = m)
    (h_FOC : ∀ i, ((Matrix.of fun i j ↦ cov[R i, R j; P]) *ᵥ w) i = lam₁ + lam₂ * μ i)
    {v : ι → ℝ} (hv₁ : ∑ i, v i = 1) (hvμ : v ⬝ᵥ μ = m) :
    Var[∑ i, w i • R i; P] ≤ Var[∑ i, v i • R i; P] := by
  rw [← dotProduct_mulVec_covariance_eq_variance w R hR,
    ← dotProduct_mulVec_covariance_eq_variance v R hR]
  exact dotProduct_mulVec_le_of_lagrangian_FOC (posSemidef_covariance R hR) hw₁ hwμ h_FOC
    hv₁ hvμ

/-- **Markowitz's first-order conditions are necessary, for random returns.** For
square-integrable returns `R`, a portfolio `w` meeting the budget and the return target that
minimises the variance `Var[∑ wᵢ Rᵢ]` of the portfolio return among the portfolios meeting them
has covariances with the assets of the form `∑ⱼ cov(Rᵢ, Rⱼ) wⱼ = λ₁ + λ₂ μᵢ`, for some
`λ₁, λ₂`.
This is `lagrangian_FOC_of_isMin` for the covariance matrix, whose quadratic form is the variance
(`dotProduct_mulVec_covariance_eq_variance`); with `variance_le_of_lagrangian_FOC` the first-order
condition characterises the minimum-variance portfolio. -/
theorem lagrangian_FOC_of_variance_isMin {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    {μ w : ι → ℝ} {m : ℝ} (hw₁ : ∑ i, w i = 1) (hwμ : w ⬝ᵥ μ = m)
    (hmin : ∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = m →
      Var[∑ i, w i • R i; P] ≤ Var[∑ i, v i • R i; P]) :
    ∃ lam₁ lam₂ : ℝ,
      ∀ i, ((Matrix.of fun i j ↦ cov[R i, R j; P]) *ᵥ w) i = lam₁ + lam₂ * μ i :=
  lagrangian_FOC_of_isMin (isHermitian_iff_isSymm.mp (posSemidef_covariance R hR).isHermitian)
    hw₁ hwμ fun v hv₁ hvμ ↦ by
      rw [dotProduct_mulVec_covariance_eq_variance w R hR,
        dotProduct_mulVec_covariance_eq_variance v R hR]
      exact hmin v hv₁ hvμ

/-- With prescribed integral on a finite measure space, a fully invested portfolio of
square-integrable returns minimizes variance exactly when its covariance with each asset is
affine in that asset's integral. On a probability space these integrals are expected returns. -/
theorem isMinOn_variance_iff_lagrangian_FOC {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    {w : ι → ℝ} {m : ℝ} (hw₁ : ∑ i, w i = 1) (hwμ : w ⬝ᵥ (fun i ↦ P[R i]) = m) :
    IsMinOn (fun v ↦ Var[∑ i, v i • R i; P])
        {v | (∑ i, v i) = 1 ∧ v ⬝ᵥ (fun i ↦ P[R i]) = m} w ↔
      ∃ l₁ l₂ : ℝ, ∀ i, cov[R i, ∑ j, w j • R j; P] = l₁ + l₂ * P[R i] := by
  simp only [isMinOn_iff, Set.mem_ofPred_eq, and_imp, ← mulVec_covariance_eq_covariance R hR w]
  exact ⟨lagrangian_FOC_of_variance_isMin R hR hw₁ hwμ,
    fun ⟨_, _, h⟩ _ hv₁ hvμ ↦ variance_le_of_lagrangian_FOC R hR hw₁ hwμ h hv₁ hvμ⟩

/-- For positive definite `Σ`, two portfolios with the same budget and return target that both
satisfy the Lagrangian FOC are equal: their difference `d` has `dᵀΣd = 0`. -/
lemma eq_of_lagrangian_FOC {Sg : Matrix ι ι ℝ} (hSg : Sg.PosDef) {μ w v : ι → ℝ}
    {m l₁ l₂ k₁ k₂ : ℝ} (hw₁ : ∑ i, w i = 1) (hwμ : w ⬝ᵥ μ = m)
    (hw : ∀ i, (Sg *ᵥ w) i = l₁ + l₂ * μ i) (hv₁ : ∑ i, v i = 1) (hvμ : v ⬝ᵥ μ = m)
    (hv : ∀ i, (Sg *ᵥ v) i = k₁ + k₂ * μ i) : w = v := by
  by_contra hne
  have hpos := hSg.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  have hzero : (w - v) ⬝ᵥ (Sg *ᵥ (w - v)) = 0 := by
    have h₁ : ∑ i, (w i - v i) = 0 := by rw [sum_sub_distrib, hw₁, hv₁, sub_self]
    have h₂ : ∑ i, (w i - v i) * μ i = 0 := by
      have := sub_dotProduct w v μ
      rw [hwμ, hvμ, sub_self] at this
      simpa [dotProduct] using this
    have h (i : ι) : (w - v) i * (Sg *ᵥ (w - v)) i
        = (l₁ - k₁) * (w i - v i) + (l₂ - k₂) * ((w i - v i) * μ i) := by
      rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply, hw i, hv i]
      ring
    rw [dotProduct, sum_congr rfl fun i _ ↦ h i, sum_add_distrib, ← mul_sum, ← mul_sum, h₁, h₂]
    ring
  rw [star_trivial, hzero] at hpos
  exact hpos.false

/-- For a positive definite `Σ` and two assets with different expected returns, some fully invested
portfolio with the expected return `m` satisfies the Lagrangian FOC. With `Σp = 1` and `Σq = μ` it
is the mix `((c − b m) p + (a m − b) q) / (a c − b²)`, where `a = p ⬝ 1`, `b = p ⬝ μ` and
`c = q ⬝ μ`. -/
theorem exists_lagrangian_FOC {Sg : Matrix ι ι ℝ} (hSg : Sg.PosDef) {μ : ι → ℝ} {i j : ι}
    (hμ : μ i ≠ μ j) (m : ℝ) :
    ∃ w : ι → ℝ, ∑ k, w k = 1 ∧ w ⬝ᵥ μ = m ∧ ∃ l₁ l₂ : ℝ, ∀ k, (Sg *ᵥ w) k = l₁ + l₂ * μ k := by
  have hsurj (u : ι → ℝ) : ∃ v, Sg *ᵥ v = u :=
    (LinearMap.injective_iff_surjective (f := Sg.mulVecLin)).1 hSg.mulVec_injective u
  have hpos (v : ι → ℝ) (hv : Sg *ᵥ v ≠ 0) : 0 < v ⬝ᵥ (Sg *ᵥ v) := by
    simpa only [star_trivial] using
      hSg.dotProduct_mulVec_pos (x := v) fun h ↦ hv (by rw [h, mulVec_zero])
  obtain ⟨p, hp⟩ := hsurj 1
  obtain ⟨q, hq⟩ := hsurj μ
  obtain ⟨a, hpa⟩ : ∃ a, p ⬝ᵥ (1 : ι → ℝ) = a := ⟨_, rfl⟩
  obtain ⟨b, hpb⟩ : ∃ b, p ⬝ᵥ μ = b := ⟨_, rfl⟩
  obtain ⟨c, hqc⟩ : ∃ c, q ⬝ᵥ μ = c := ⟨_, rfl⟩
  have hqb : q ⬝ᵥ (1 : ι → ℝ) = b := by
    have h := (isHermitian_iff_isSymm.mp hSg.isHermitian).dotProduct_mulVec_comm (x := q) (y := p)
    rwa [hp, hq, hpb] at h
  have ha : 0 < a := by
    have h := hpos p (by rw [hp]; exact fun h ↦ one_ne_zero (congr_fun h i))
    rwa [hp, hpa] at h
  have hD : 0 < a * c - b ^ 2 := by
    have hv : Sg *ᵥ (a • q - b • p) = a • μ - b • (1 : ι → ℝ) := by
      rw [mulVec_sub, mulVec_smul, mulVec_smul, hp, hq]
    have hk (h : a • μ - b • (1 : ι → ℝ) = 0) (k : ι) : a * μ k = b := by
      simpa [sub_eq_zero] using congr_fun h k
    have h := hpos (a • q - b • p) (by
      rw [hv]
      exact fun h ↦ hμ (mul_left_cancel₀ ha.ne' ((hk h i).trans (hk h j).symm)))
    have e : (a • q - b • p) ⬝ᵥ (a • μ - b • (1 : ι → ℝ)) = a * (a * c - b ^ 2) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hpa,
        hpb, hqb, hqc]
      ring
    rw [hv, e] at h
    exact (mul_pos_iff_of_pos_left ha).1 h
  refine ⟨((c - b * m) / (a * c - b ^ 2)) • p + ((a * m - b) / (a * c - b ^ 2)) • q,
    (dotProduct_one _).symm.trans ?_, ?_, (c - b * m) / (a * c - b ^ 2),
    (a * m - b) / (a * c - b ^ 2), fun k ↦ ?_⟩
  · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hpa, hqb, smul_eq_mul, smul_eq_mul,
      div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']
    ring
  · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hpb, hqc, smul_eq_mul, smul_eq_mul,
      div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']
    ring
  · simp only [mulVec_add, mulVec_smul, hp, hq, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]

/-- **A portfolio of least variance exists at every expected return.** Let the covariance matrix of
the square-integrable returns `R` be positive definite, and let two assets have different expected
returns. Then for each `m` some fully invested portfolio with the expected return `m` minimises the
variance among all of them. -/
theorem exists_isMinOn_variance {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    (hcov : (Matrix.of fun i j ↦ cov[R i, R j; P]).PosDef) {i j : ι} (hμ : P[R i] ≠ P[R j])
    (m : ℝ) :
    ∃ w : ι → ℝ, (∑ i, w i = 1 ∧ w ⬝ᵥ (fun i ↦ P[R i]) = m) ∧
      IsMinOn (fun v ↦ Var[∑ i, v i • R i; P])
        {v | (∑ i, v i) = 1 ∧ v ⬝ᵥ (fun i ↦ P[R i]) = m} w := by
  obtain ⟨w, h₁, h₂, _, _, h⟩ := exists_lagrangian_FOC hcov (μ := fun i ↦ P[R i]) hμ m
  refine ⟨w, ⟨h₁, h₂⟩, ?_⟩
  simp only [isMinOn_iff, Set.mem_ofPred_eq, and_imp]
  exact fun v hv₁ hvμ ↦ variance_le_of_lagrangian_FOC R hR h₁ h₂ h hv₁ hvμ

/-- **The two-fund theorem.** Let `Σ` be positive definite, and let `w₁` and `w₂` have the least
variance among the fully invested portfolios with expected returns `m₁ ≠ m₂`. Then the portfolio of
least variance at any other expected return `m` is the mix of these two funds with weight
`(m − m₁) / (m₂ − m₁)` in the second: the minimum-variance portfolios form the line through
`w₁` and `w₂`. -/
theorem isMin_iff_eq_two_fund {Sg : Matrix ι ι ℝ} (hSg : Sg.PosDef) {μ w₁ w₂ : ι → ℝ} {m₁ m₂ : ℝ}
    (hm : m₁ ≠ m₂) (h₁ : ∑ i, w₁ i = 1) (hμ₁ : w₁ ⬝ᵥ μ = m₁)
    (hmin₁ : ∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = m₁ → w₁ ⬝ᵥ (Sg *ᵥ w₁) ≤ v ⬝ᵥ (Sg *ᵥ v))
    (h₂ : ∑ i, w₂ i = 1) (hμ₂ : w₂ ⬝ᵥ μ = m₂)
    (hmin₂ : ∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = m₂ → w₂ ⬝ᵥ (Sg *ᵥ w₂) ≤ v ⬝ᵥ (Sg *ᵥ v))
    {w : ι → ℝ} {m : ℝ} :
    (∑ i, w i = 1 ∧ w ⬝ᵥ μ = m ∧
        ∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = m → w ⬝ᵥ (Sg *ᵥ w) ≤ v ⬝ᵥ (Sg *ᵥ v)) ↔
      w = w₁ + ((m - m₁) / (m₂ - m₁)) • (w₂ - w₁) := by
  have hsymm : Sg.IsSymm := isHermitian_iff_isSymm.mp hSg.isHermitian
  obtain ⟨l₁, l₂, hl⟩ := lagrangian_FOC_of_isMin hsymm h₁ hμ₁ hmin₁
  obtain ⟨k₁, k₂, hk⟩ := lagrangian_FOC_of_isMin hsymm h₂ hμ₂ hmin₂
  set a := (m - m₁) / (m₂ - m₁)
  have ha : a * (m₂ - m₁) = m - m₁ := div_mul_cancel₀ _ (sub_ne_zero.2 hm.symm)
  have hu₁ : ∑ i, (w₁ + a • (w₂ - w₁)) i = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_sub_distrib, h₁, h₂]
    ring
  have huμ : (w₁ + a • (w₂ - w₁)) ⬝ᵥ μ = m := by
    rw [add_dotProduct, smul_dotProduct, sub_dotProduct, hμ₁, hμ₂, smul_eq_mul, ha]
    ring
  have hu (i : ι) : (Sg *ᵥ (w₁ + a • (w₂ - w₁))) i
      = (l₁ + a * (k₁ - l₁)) + (l₂ + a * (k₂ - l₂)) * μ i := by
    rw [mulVec_add, mulVec_smul, mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hl i, hk i,
      smul_eq_mul]
    ring
  constructor
  · rintro ⟨hw₁, hwμ, hmin⟩
    obtain ⟨c₁, c₂, hc⟩ := lagrangian_FOC_of_isMin hsymm hw₁ hwμ hmin
    exact eq_of_lagrangian_FOC hSg hw₁ hwμ hc hu₁ huμ hu
  · rintro rfl
    exact ⟨hu₁, huμ, fun _ hv₁ hvμ ↦
      dotProduct_mulVec_le_of_lagrangian_FOC hSg.posSemidef hu₁ huμ hu hv₁ hvμ⟩

/-- **The two-fund theorem for random returns.** Let the covariance matrix of the square-integrable
returns `R` be positive definite, and let `w₁` and `w₂` minimise the variance of the portfolio
return over the fully invested portfolios with expected returns `m₁ ≠ m₂`. Then the minimiser at
any expected return `m` is the mix of these two funds with weight `(m − m₁) / (m₂ − m₁)` in the
second. The two funds exist when two assets have different expected returns
(`exists_isMinOn_variance`). -/
theorem isMinOn_variance_iff_eq_two_fund {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    (hcov : (Matrix.of fun i j ↦ cov[R i, R j; P]).PosDef) {w₁ w₂ : ι → ℝ} {m₁ m₂ : ℝ}
    (hm : m₁ ≠ m₂) (hw₁ : ∑ i, w₁ i = 1 ∧ w₁ ⬝ᵥ (fun i ↦ P[R i]) = m₁)
    (hmin₁ : IsMinOn (fun v ↦ Var[∑ i, v i • R i; P])
      {v | (∑ i, v i) = 1 ∧ v ⬝ᵥ (fun i ↦ P[R i]) = m₁} w₁)
    (hw₂ : ∑ i, w₂ i = 1 ∧ w₂ ⬝ᵥ (fun i ↦ P[R i]) = m₂)
    (hmin₂ : IsMinOn (fun v ↦ Var[∑ i, v i • R i; P])
      {v | (∑ i, v i) = 1 ∧ v ⬝ᵥ (fun i ↦ P[R i]) = m₂} w₂)
    {w : ι → ℝ} {m : ℝ} :
    (∑ i, w i = 1 ∧ w ⬝ᵥ (fun i ↦ P[R i]) = m) ∧
        IsMinOn (fun v ↦ Var[∑ i, v i • R i; P])
          {v | (∑ i, v i) = 1 ∧ v ⬝ᵥ (fun i ↦ P[R i]) = m} w ↔
      w = w₁ + ((m - m₁) / (m₂ - m₁)) • (w₂ - w₁) := by
  simp only [isMinOn_iff, Set.mem_ofPred_eq, and_imp,
    ← dotProduct_mulVec_covariance_eq_variance _ R hR] at hmin₁ hmin₂ ⊢
  rw [and_assoc]
  exact isMin_iff_eq_two_fund hcov hm hw₁.1 hw₁.2 hmin₁ hw₂.1 hw₂.2 hmin₂

/-- **The tangent portfolio is mean–variance efficient.** If `Σw = λ(μ − r_f)` and `∑ wᵢ = 1`,
then `w` is a tangent portfolio, and it has the least variance among the portfolios with the same
budget and expected return: the tangency condition is the Lagrangian condition with multipliers
`(−λ r_f, λ)`. Positive semidefiniteness of `Σ` is a hypothesis. -/
theorem isTangentPortfolioN_and_dotProduct_mulVec_le {Sg : Matrix ι ι ℝ} (hSg : Sg.PosSemidef)
    {μ w : ι → ℝ} {rf lam : ℝ} (hw₁ : ∑ i, w i = 1)
    (h : ∀ i, (Sg *ᵥ w) i = lam * (μ i - rf)) :
    IsTangentPortfolioN (fun i ↦ μ i - rf) Sg w ∧
      ∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = w ⬝ᵥ μ → w ⬝ᵥ (Sg *ᵥ w) ≤ v ⬝ᵥ (Sg *ᵥ v) :=
  ⟨isTangent_of_proportional _ _ _ lam h,
    fun _ hv₁ hvμ ↦ dotProduct_mulVec_le_of_lagrangian_FOC (lam₁ := -(lam * rf)) (lam₂ := lam)
      hSg hw₁ rfl (fun i ↦ by rw [h i]; ring) hv₁ hvμ⟩

/-- **The tangent portfolio is mean–variance efficient, for random returns.** For
square-integrable returns `R` and a fully invested portfolio `w` whose covariances with the assets
are proportional to the excess expected returns, `∑ⱼ cov(Rᵢ, Rⱼ) wⱼ = λ(μᵢ − r_f)`, `w` is
a tangent portfolio for the covariance matrix and minimises the variance of the portfolio return
`∑ wᵢ Rᵢ` among the fully invested portfolios with the same expected return. This is
`variance_le_of_lagrangian_FOC` with multipliers `(−λ r_f, λ)`. -/
theorem isTangentPortfolioN_covariance_and_variance_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    {μ w : ι → ℝ} {rf lam : ℝ} (hw₁ : ∑ i, w i = 1)
    (h : ∀ i, ((Matrix.of fun i j ↦ cov[R i, R j; P]) *ᵥ w) i = lam * (μ i - rf)) :
    IsTangentPortfolioN (fun i ↦ μ i - rf) (Matrix.of fun i j ↦ cov[R i, R j; P]) w ∧
      ∀ v : ι → ℝ, ∑ i, v i = 1 → v ⬝ᵥ μ = w ⬝ᵥ μ →
        Var[∑ i, w i • R i; P] ≤ Var[∑ i, v i • R i; P] :=
  ⟨isTangent_of_proportional _ _ _ lam h,
    fun _ hv₁ hvμ ↦ variance_le_of_lagrangian_FOC R hR (lam₁ := -(lam * rf)) (lam₂ := lam)
      hw₁ rfl (fun i ↦ by rw [h i]; ring) hv₁ hvμ⟩

end Global

/-! ### Two assets: the closed form as an instance -/

section TwoAsset

open MeasureTheory ProbabilityTheory

/-- **The two-asset variance formula is the variance of the portfolio return.** For
square-integrable returns with `Var[R₁] = σ₁²`, `Var[R₂] = σ₂²` and `cov[R₁, R₂] = ρσ₁σ₂`,
`portfolioVarTwo σ₁ σ₂ ρ w = Var[w R₁ + (1 − w) R₂]`: the closed form of
`Choice/Portfolio/Markowitz.lean` is derived from the covariance matrix
(`dotProduct_mulVec_covariance_eq_variance`), not posited. -/
theorem portfolioVarTwo_eq_variance {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {R₁ R₂ : Ω → ℝ} (h₁ : MemLp R₁ 2 P) (h₂ : MemLp R₂ 2 P)
    {σ₁ σ₂ ρ : ℝ} (hv₁ : Var[R₁; P] = σ₁ ^ 2) (hv₂ : Var[R₂; P] = σ₂ ^ 2)
    (hc : cov[R₁, R₂; P] = ρ * σ₁ * σ₂) (w : ℝ) :
    portfolioVarTwo σ₁ σ₂ ρ w = Var[w • R₁ + (1 - w) • R₂; P] := by
  have hR (i : Fin 2) : MemLp (![R₁, R₂] i) 2 P := by
    fin_cases i
    · exact h₁
    · exact h₂
  have h := dotProduct_mulVec_covariance_eq_variance ![w, 1 - w] ![R₁, R₂] hR
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hcovTwo : covTwo σ₁ σ₂ ρ = Matrix.of fun i j ↦ cov[(![R₁, R₂] : Fin 2 → Ω → ℝ) i,
      (![R₁, R₂] : Fin 2 → Ω → ℝ) j; P] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [covTwo, covariance_self h₁.aestronglyMeasurable.aemeasurable,
        covariance_self h₂.aestronglyMeasurable.aemeasurable, covariance_comm R₂ R₁, hv₁, hv₂,
        hc]
  rw [portfolioVarTwo_eq_dotProduct, hcovTwo]
  exact h

/-- At the closed-form stationary weight, both entries of `Σw` equal the value
of the quadratic form. This is a minimum when the denominator is positive.
For an actual covariance matrix the entries are asset–portfolio covariances. -/
theorem covTwo_mulVec_minVarWeightTwo {σ₁ σ₂ ρ : ℝ} (hD : minVarDenom σ₁ σ₂ ρ ≠ 0)
    (i : Fin 2) :
    (covTwo σ₁ σ₂ ρ *ᵥ ![minVarWeightTwo σ₁ σ₂ ρ, 1 - minVarWeightTwo σ₁ σ₂ ρ]) i =
      minPortfolioVarTwo σ₁ σ₂ ρ := by
  have hw : minVarWeightTwo σ₁ σ₂ ρ * minVarDenom σ₁ σ₂ ρ = σ₂ ^ 2 - ρ * σ₁ * σ₂ :=
    div_mul_cancel₀ _ hD
  have hV : minPortfolioVarTwo σ₁ σ₂ ρ * minVarDenom σ₁ σ₂ ρ =
      σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) :=
    div_mul_cancel₀ _ hD
  have hDdef : minVarDenom σ₁ σ₂ ρ = σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 := rfl
  fin_cases i
  · simp only [mulVec, dotProduct, covTwo, Fin.zero_eta, Fin.isValue, of_apply,
      cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one]
    refine mul_right_cancel₀ hD ?_
    linear_combination (σ₁ ^ 2 - ρ * σ₁ * σ₂) * hw + ρ * σ₁ * σ₂ * hDdef - hV
  · simp only [mulVec, dotProduct, covTwo, Fin.mk_one, Fin.isValue, of_apply,
      cons_val', cons_val_fin_one, cons_val_one, Fin.sum_univ_two, cons_val_zero]
    refine mul_right_cancel₀ hD ?_
    linear_combination (ρ * σ₁ * σ₂ - σ₂ ^ 2) * hw + σ₂ ^ 2 * hDdef - hV

/-- For actual two-asset returns, both asset covariances with the minimum-variance
portfolio equal the variance of the portfolio itself. -/
theorem covariance_minVarWeightTwo_eq_variance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (R : Fin 2 → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P) {σ₁ σ₂ ρ : ℝ}
    (hCov : covTwo σ₁ σ₂ ρ = Matrix.of (fun i j ↦ cov[R i, R j; P]))
    (hD : minVarDenom σ₁ σ₂ ρ ≠ 0) (i : Fin 2) :
    let u := minVarWeightTwo σ₁ σ₂ ρ
    let L := ∑ j, ![u, 1 - u] j • R j
    cov[R i, L; P] = Var[L; P] := by
  intro u L
  unfold L
  rw [← mulVec_covariance_eq_covariance R hR, ← dotProduct_mulVec_covariance_eq_variance _ R hR,
    ← hCov]
  simp only [dotProduct, Fin.sum_univ_two, covTwo_mulVec_minVarWeightTwo hD,
    Matrix.cons_val_zero, Matrix.cons_val_one, u]
  ring

/-- **The two-asset minimum-variance weight satisfies the Lagrangian FOC** with budget
multiplier `V_min` (and no return constraint, `μ = 0`), so it is a critical point of the
variance under the budget constraint (`isCriticalPoint_of_lagrangian_FOC`). -/
theorem isConstrainedVarianceCriticalPoint_minVarWeightTwo {σ₁ σ₂ ρ : ℝ}
    (hD : minVarDenom σ₁ σ₂ ρ ≠ 0) :
    IsConstrainedVarianceCriticalPoint (covTwo σ₁ σ₂ ρ) 0
      ![minVarWeightTwo σ₁ σ₂ ρ, 1 - minVarWeightTwo σ₁ σ₂ ρ] :=
  isCriticalPoint_of_lagrangian_FOC _ 0 _ (minPortfolioVarTwo σ₁ σ₂ ρ) 0 fun i ↦ by
    rw [covTwo_mulVec_minVarWeightTwo hD, zero_mul, add_zero]

/-- **The closed-form two-asset weight minimises the portfolio variance.** When
`D = σ₁² − 2ρσ₁σ₂ + σ₂² > 0`, the weights `(w*, 1 − w*)` have the least variance
`w ⬝ᵥ (covTwo *ᵥ w)` among all two-asset budgets `(w, 1 − w)`. -/
theorem dotProduct_mulVec_minVarWeightTwo_le {σ₁ σ₂ ρ : ℝ} (hD : 0 < minVarDenom σ₁ σ₂ ρ)
    (w : ℝ) :
    ![minVarWeightTwo σ₁ σ₂ ρ, 1 - minVarWeightTwo σ₁ σ₂ ρ] ⬝ᵥ
        (covTwo σ₁ σ₂ ρ *ᵥ ![minVarWeightTwo σ₁ σ₂ ρ, 1 - minVarWeightTwo σ₁ σ₂ ρ]) ≤
      ![w, 1 - w] ⬝ᵥ (covTwo σ₁ σ₂ ρ *ᵥ ![w, 1 - w]) := by
  rw [← portfolioVarTwo_eq_dotProduct, ← portfolioVarTwo_eq_dotProduct,
    portfolioVarTwo_at_minVarWeight hD.ne']
  exact portfolioVarTwo_ge_min hD w

/-- The Markowitz closed-form weight minimizes the variance of the actual two-asset return
over all fully invested portfolios when the denominator is positive. It attains
`minPortfolioVarTwo`. -/
theorem isMinOn_variance_two_asset_and_eq_minPortfolioVarTwo
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {R₁ R₂ : Ω → ℝ} (h₁ : MemLp R₁ 2 P) (h₂ : MemLp R₂ 2 P)
    {σ₁ σ₂ ρ : ℝ} (hv₁ : Var[R₁; P] = σ₁ ^ 2) (hv₂ : Var[R₂; P] = σ₂ ^ 2)
    (hc : cov[R₁, R₂; P] = ρ * σ₁ * σ₂) (hD : 0 < minVarDenom σ₁ σ₂ ρ) :
    let V := fun w : ℝ ↦ Var[w • R₁ + (1 - w) • R₂; P]
    let w₀ := minVarWeightTwo σ₁ σ₂ ρ
    IsMinOn V Set.univ w₀ ∧ V w₀ = minPortfolioVarTwo σ₁ σ₂ ρ := by
  dsimp only
  simp_rw [← portfolioVarTwo_eq_variance h₁ h₂ hv₁ hv₂ hc]
  exact ⟨isMinOn_iff.2 fun w _ ↦ (portfolioVarTwo_at_minVarWeight hD.ne').le.trans
    (portfolioVarTwo_ge_min hD w), portfolioVarTwo_at_minVarWeight hD.ne'⟩

/-- With positive volatilities and perfect anticorrelation, the fully invested
minimum-variance combination of two square-integrable returns has variance zero. -/
theorem variance_two_asset_min_eq_zero_of_perfect_anticorr
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {R₁ R₂ : Ω → ℝ} (h₁ : MemLp R₁ 2 P) (h₂ : MemLp R₂ 2 P)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hv₁ : Var[R₁; P] = σ₁ ^ 2) (hv₂ : Var[R₂; P] = σ₂ ^ 2)
    (hc : cov[R₁, R₂; P] = (-1) * σ₁ * σ₂) :
    let w₀ := minVarWeightTwo σ₁ σ₂ (-1)
    Var[w₀ • R₁ + (1 - w₀) • R₂; P] = 0 := by
  have hD := minVarDenom_pos_of_perfect_anticorr hσ₁ hσ₂
  exact (isMinOn_variance_two_asset_and_eq_minPortfolioVarTwo h₁ h₂ hv₁ hv₂ hc hD).2.trans
    (minPortfolioVarTwo_perfect_anticorr σ₁ σ₂)
end TwoAsset

open MeasureTheory ProbabilityTheory in
/-- A portfolio whose covariances with the assets are proportional, with a positive factor, to the
excess returns attains the maximal Sharpe ratio. -/
theorem sharpe_le_of_covariance_proportional {κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] (R : κ → Ω → ℝ)
    (hR : ∀ i, MemLp (R i) 2 P) {μ w v : κ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ i, ((Matrix.of fun i j ↦ cov[R i, R j; P]) *ᵥ w) i = lam * μ i)
    (hw : 0 < Var[∑ i, w i • R i; P]) (hv : 0 < Var[∑ i, v i • R i; P]) :
    sharpeRatio (v ⬝ᵥ μ) 0 √(Var[∑ i, v i • R i; P])
      ≤ sharpeRatio (w ⬝ᵥ μ) 0 √(Var[∑ i, w i • R i; P]) := by
  simp only [sharpeRatio, sub_zero]
  have hmem (u : κ → ℝ) : MemLp (∑ i, u i • R i) 2 P :=
    memLp_finsetSum' _ fun i _ ↦ (hR i).const_smul (u i)
  have hcov (u : κ → ℝ) :
      cov[∑ i, u i • R i, ∑ i, w i • R i; P] = lam * (u ⬝ᵥ μ) := by
    rw [covariance_sum_left' (fun i _ ↦ (hR i).const_smul (u i)) (hmem w)]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_smul_left, ← mulVec_covariance_eq_covariance R hR w i, h i]
    ring
  have hVw : Var[∑ i, w i • R i; P] = lam * (w ⬝ᵥ μ) := by
    rw [← covariance_self (hmem w).aemeasurable, hcov w]
  have hwμ : 0 < w ⬝ᵥ μ := pos_of_mul_pos_right (hVw ▸ hw) hlam.le
  have hcs := covariance_sq_le_variance_mul (hmem v) (hmem w)
  rw [hcov v, hVw] at hcs
  have h1 : lam * (v ⬝ᵥ μ) ^ 2 ≤ Var[∑ i, v i • R i; P] * (w ⬝ᵥ μ) :=
    le_of_mul_le_mul_left (by linear_combination hcs) hlam
  have h2 : (v ⬝ᵥ μ * Real.sqrt Var[∑ i, w i • R i; P]) ^ 2
      ≤ (w ⬝ᵥ μ * Real.sqrt Var[∑ i, v i • R i; P]) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (variance_nonneg _ _),
      Real.sq_sqrt (variance_nonneg _ _), hVw]
    nlinarith [mul_le_mul_of_nonneg_right h1 hwμ.le]
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hv) (Real.sqrt_pos.2 hw)]
  exact (le_abs_self _).trans
    ((sq_le_sq.1 h2).trans_eq (abs_of_nonneg (mul_nonneg hwμ.le (Real.sqrt_nonneg _))))

end MathFinLib
