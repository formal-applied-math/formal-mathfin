/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.MarkowitzNAsset
public import MathFinLib.Choice.Portfolio.CovariancePSD
public import MathFinLib.Choice.Portfolio.RiskParityFOC
public import MathFinLib.Risk.GaussianRiskMarkowitz

/-!
# Component and marginal Value-at-Risk (the Euler allocation)

For a zero-mean Gaussian portfolio loss with positions `x : ι → ℝ` and covariance kernel `σ`, the
parametric VaR is `VaR = α · √(x'Σx)` for a quantile multiplier `α` (e.g. `α = Φ⁻¹(level)`, as in
`Risk/Gaussian.lean`). Here `portfolioVaRN` is *defined* as that expression. The
Gaussian quantile identity behind it is `valueAtRisk_portfolio_gaussian_eq_portfolioVaRN`: for a
Gaussian vector `X` of risk-factor changes, `VaR_α(∑ wᵢXᵢ)` is the mean `∑ wᵢ E Xᵢ` plus
`portfolioVaRN` at the multiplier `Φ⁻¹(α)` and the covariance kernel of `X`
(`valueAtRisk_portfolio_gaussian`, `Risk/GaussianRiskMarkowitz.lean`). Since
`x ↦ √(x'Σx)` is positively homogeneous of degree 1, Euler's theorem predicts
`∑ᵢ xᵢ · ∂VaR/∂xᵢ = VaR`. Here the marginal VaR is *defined* by the textbook
closed form `α(Σx)ᵢ/√(x'Σx)`. For symmetric `σ` and positive portfolio variance these are the
partial derivatives of `portfolioVaRN`: its derivative along any direction `d` is
`∑ᵢ dᵢ · marginalVaRᵢ` (`hasDerivAt_portfolioVaRN`). With this definition the component VaR
`xᵢ · marginalVaRᵢ` is `α/√(x'Σx)` times the risk contribution `xᵢ(Σx)ᵢ` of
`Choice/Portfolio/RiskParityFOC.lean`, and the Euler identity reduces to
`sum_riskContribution_eq_variance`. On a finite index type the marginal VaRs are the gradient of
`portfolioVaRN` in the Fréchet sense (`hasFDerivAt_portfolioVaRN`), not only its derivative along
each line.

## Main definitions

* `portfolioVaRN`: the parametric portfolio VaR `α · √(x'Σx)`, with `x'Σx` the portfolio variance
  `x ⬝ᵥ (σ *ᵥ x)` of positions `x` against the covariance matrix `σ`.
* `marginalVaR`: the marginal VaR `α (Σx)ᵢ / √(x'Σx)`, defined as this closed form.
* `componentVaR`: the component VaR `xᵢ · marginalVaR i`.

## Main results

* `sum_componentVaR_eq_portfolioVaRN`: the Euler allocation `∑ᵢ CVaRᵢ = VaR`, stated for
  `0 < x'Σx` (strictly positive portfolio variance).
* `hasDerivAt_portfolioVaRN`: for symmetric `σ` and `0 < x'Σx`, the derivative of `portfolioVaRN`
  along any direction `d` is `∑ᵢ dᵢ · marginalVaRᵢ`.
* `hasFDerivAt_portfolioVaRN`: for symmetric `σ` and `0 < x'Σx` on a finite index type,
  `portfolioVaRN` is Fréchet differentiable with derivative `d ↦ ∑ᵢ dᵢ · marginalVaRᵢ`.
* `hasFDerivAt_valueAtRisk_portfolio_gaussian`: the gradient for the Gaussian portfolio VaR
  includes each factor's mean as well as its marginal centered VaR.
* `isRiskParity_iff_componentVaR_eq`: equal variance contributions are equivalent to equal
  centered component VaRs when the portfolio variance is positive and the multiplier is nonzero.
* `valueAtRisk_portfolio_gaussian_eq_portfolioVaRN`: the VaR of a Gaussian portfolio loss is its
  mean plus `portfolioVaRN` at `Φ⁻¹(α)`.
* `sum_componentVaR_eq_valueAtRisk_sub`: the component VaRs at `Φ⁻¹(α)` allocate the VaR of a
  Gaussian portfolio loss in excess of its mean.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Corollary 8.43
* [D. Tasche, *Capital allocation to business units and sub-portfolios: the Euler
  principle*][Tasche2008]

## Tags

component VaR, marginal VaR, Euler allocation, parametric VaR, risk contribution, delta-normal VaR,
MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

section Euler

open Matrix

variable {ι : Type*} [Fintype ι] (x : ι → ℝ) (σ : Matrix ι ι ℝ) (α : ℝ)

/-- Parametric portfolio VaR `α · √(x'Σx)`, with `x'Σx` the N-asset portfolio variance of
`Choice/Portfolio/MarkowitzNAsset.lean`. -/
noncomputable def portfolioVaRN : ℝ := α * Real.sqrt (x ⬝ᵥ (σ *ᵥ x))

/-- **Marginal VaR**: *defined* as the textbook closed form `α·(Σx)ᵢ/√(x'Σx)`, with
`(Σx)ᵢ = (σ *ᵥ x) i`. For symmetric `σ` and positive portfolio variance it is the
partial derivative of `portfolioVaRN` in `xᵢ` (`hasDerivAt_portfolioVaRN`). -/
noncomputable def marginalVaR (i : ι) : ℝ :=
  α * (σ *ᵥ x) i / Real.sqrt (x ⬝ᵥ (σ *ᵥ x))

/-- **Component VaR**: `CVaRᵢ = xᵢ · marginalVaRᵢ`, i.e. `α/√(x'Σx)` times the risk contribution
`riskContribution σ x i = xᵢ(Σx)ᵢ`. -/
noncomputable def componentVaR (i : ι) : ℝ := x i * marginalVaR x σ α i

/-- Each centered component VaR is the corresponding variance contribution scaled by
the same quantile-to-standard-deviation ratio. -/
lemma componentVaR_eq_mul_riskContribution (i : ι) :
    componentVaR x σ α i = (α / √(x ⬝ᵥ (σ *ᵥ x))) * riskContribution σ x i := by
  unfold componentVaR marginalVaR riskContribution
  ring

/-- When the common scale factor is nonzero, variance risk parity is equivalent to
equality of the centered component VaRs. -/
theorem isRiskParity_iff_componentVaR_eq (hα : α ≠ 0) (hvar : 0 < x ⬝ᵥ (σ *ᵥ x)) :
    IsRiskParity σ x ↔ ∀ i j, componentVaR x σ α i = componentVaR x σ α j := by
  simp only [IsRiskParity, componentVaR_eq_mul_riskContribution,
    mul_right_inj' (div_ne_zero hα (Real.sqrt_pos.2 hvar).ne')]

/-- **Euler allocation of VaR**: the component VaRs sum to the portfolio VaR, `∑ᵢ CVaRᵢ = VaR`,
whenever the portfolio variance is (strictly) positive. This is the identity Euler's theorem
predicts for the degree-1-homogeneous map `x ↦ α√(x'Σx)`; since `marginalVaR` is defined by its
closed form, the proof is the algebra `∑ᵢ xᵢ(Σx)ᵢ = x'Σx` (`sum_riskContribution_eq_variance`). -/
theorem sum_componentVaR_eq_portfolioVaRN (hvar : 0 < x ⬝ᵥ (σ *ᵥ x)) :
    ∑ i, componentVaR x σ α i = portfolioVaRN x σ α := by
  have hsqrt : Real.sqrt (x ⬝ᵥ (σ *ᵥ x)) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  simp_rw [componentVaR_eq_mul_riskContribution]
  rw [← Finset.mul_sum, sum_riskContribution_eq_variance, portfolioVaRN,
    div_mul_eq_mul_div, div_eq_iff hsqrt, mul_assoc, Real.mul_self_sqrt hvar.le]

/-- For a symmetric kernel the linear part of the polarised quadratic form
`∑ᵢⱼ (dᵢxⱼ + xᵢdⱼ)σᵢⱼ` is twice `∑ᵢ dᵢ (Σx)ᵢ`. -/
lemma sum_sum_add_mul_eq_two_mul (hσ : ∀ i, ∀ j, σ i j = σ j i) (d : ι → ℝ) :
    ∑ i, ∑ j, (d i * x j + x i * d j) * σ i j =
      2 * ∑ i, d i * (σ *ᵥ x) i := by
  have h2 : ∑ i, ∑ j, x i * d j * σ i j = ∑ i, ∑ j, d i * x j * σ i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hσ j i]; ring
  calc ∑ i, ∑ j, (d i * x j + x i * d j) * σ i j
      = ∑ i, ∑ j, d i * x j * σ i j + ∑ i, ∑ j, x i * d j * σ i j := by
        simp only [add_mul, Finset.sum_add_distrib]
    _ = 2 * ∑ i, ∑ j, d i * x j * σ i j := by rw [h2, two_mul]
    _ = 2 * ∑ i, d i * (σ *ᵥ x) i := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          change ∑ j, d i * x j * σ i j = d i * ∑ j, σ i j * x j
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The marginal VaRs are the gradient of the parametric VaR**: for a symmetric kernel and a
positive portfolio variance, `y ↦ α √(y'Σy)` is Fréchet differentiable at `x` with derivative
`d ↦ ∑ᵢ dᵢ · marginalVaRᵢ`. The directional derivative `hasDerivAt_portfolioVaRN` is its
composition with a line; the quadratic form `y'Σy` has derivative `d ↦ 2 ∑ᵢ dᵢ (Σx)ᵢ` by the
product rule on the coordinates, and the square root composes with it. -/
theorem hasFDerivAt_portfolioVaRN (hσ : ∀ i j, σ i j = σ j i) (hvar : 0 < x ⬝ᵥ (σ *ᵥ x)) :
    HasFDerivAt (fun y : ι → ℝ ↦ portfolioVaRN y σ α)
      (∑ i, marginalVaR x σ α i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x := by
  have hs : Real.sqrt (x ⬝ᵥ (σ *ᵥ x)) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  have hV : HasFDerivAt (fun y : ι → ℝ ↦ y ⬝ᵥ (σ *ᵥ y))
      (∑ i, (2 * (σ *ᵥ x) i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x := by
    have hc (i : ι) : HasFDerivAt (fun y : ι → ℝ ↦ y i)
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply i x
    have hp (i j : ι) : HasFDerivAt (fun y : ι → ℝ ↦ y i * y j * σ i j)
        (σ i j • (x i • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ) +
          x j • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))) x :=
      ((hc i).fun_mul (hc j)).mul_const (σ i j)
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hp i j
    rw [show (fun y : ι → ℝ ↦ y ⬝ᵥ (σ *ᵥ y)) = fun y ↦ ∑ i, ∑ j, y i * y j * σ i j from
      funext fun y ↦ dotProduct_mulVec_eq_sum σ y]
    refine h.congr_fderiv ?_
    ext d
    simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    calc _ = ∑ i, ∑ j, (d i * x j + x i * d j) * σ i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * ∑ i, d i * (σ *ᵥ x) i := sum_sum_add_mul_eq_two_mul x σ hσ d
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ((hV.sqrt hvar.ne').const_mul α).congr_fderiv ?_
  ext d
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, marginalVaR]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp

/-- **The marginal VaRs are the partial derivatives of the parametric VaR**: for a symmetric
kernel and a positive portfolio variance, the derivative of `portfolioVaRN` at `x` along any
direction `d` is `∑ᵢ dᵢ · marginalVaRᵢ`. It is the gradient `hasFDerivAt_portfolioVaRN` composed
with the line `t ↦ x + t d`. -/
theorem hasDerivAt_portfolioVaRN (hσ : ∀ i, ∀ j, σ i j = σ j i)
    (hvar : 0 < x ⬝ᵥ (σ *ᵥ x)) (d : ι → ℝ) :
    HasDerivAt (fun t ↦ portfolioVaRN (fun k ↦ x k + t * d k) σ α)
      (∑ i, d i * marginalVaR x σ α i) 0 := by
  have hL : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  refine ((hasFDerivAt_portfolioVaRN x σ α hσ hvar).comp_hasDerivAt_of_eq (0 : ℝ) hL
    (by simp)).congr_deriv ?_
  simp [mul_comm]

end Euler

/-! ### Gaussian portfolio losses -/

section Gaussian

open MeasureTheory ProbabilityTheory Set Matrix

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ} {α : ℝ}

/-- **The parametric VaR is the VaR of a Gaussian portfolio loss above its mean**: for a
Gaussian vector `X` of risk-factor changes and `α ∈ (0, 1)`,
`VaR_α(∑ wᵢXᵢ) = ∑ wᵢ E Xᵢ + portfolioVaRN` at the multiplier `Φ⁻¹(α)` and the covariance kernel
of `X`. -/
theorem valueAtRisk_portfolio_gaussian_eq_portfolioVaRN
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ) (hα : α ∈ Ioo 0 1) :
    valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α =
      ∑ i, w i * P[X i] +
        portfolioVaRN w (Matrix.of fun i j ↦ cov[X i, X j; P]) (PhiInv α) := by
  rw [valueAtRisk_portfolio_gaussian hX w hα, portfolioVaRN, mul_comm (PhiInv α)]

/-- Each component of the gradient of Gaussian portfolio VaR is the factor's mean plus
its marginal centered VaR. The portfolio has strictly positive variance. -/
theorem hasFDerivAt_valueAtRisk_portfolio_gaussian
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ) (hα : α ∈ Ioo 0 1)
    (hvar : 0 < w ⬝ᵥ ((Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ w)) :
    HasFDerivAt (fun y : ι → ℝ ↦ valueAtRisk (fun ω ↦ ∑ i, y i * X i ω) P α)
      (∑ i, (P[X i] + marginalVaR w (Matrix.of fun j k ↦ cov[X j, X k; P]) (PhiInv α) i) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) w := by
  let σ : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[X i, X j; P]
  have hsymm (i j : ι) : σ i j = σ j i := covariance_comm _ _
  have hmean : HasFDerivAt (fun y : ι → ℝ ↦ ∑ i, y i * P[X i])
      (∑ i, P[X i] • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) w :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hasFDerivAt_apply i w).mul_const (P[X i])
  simp_rw [valueAtRisk_portfolio_gaussian_eq_portfolioVaRN hX _ hα, add_smul,
    Finset.sum_add_distrib]
  exact hmean.add (hasFDerivAt_portfolioVaRN w σ (PhiInv α) hsymm hvar)

/-- **Euler allocation of a Gaussian VaR**: for a Gaussian vector `X`, weights `w` with positive
portfolio variance and `α ∈ (0, 1)`, the component VaRs at the multiplier `Φ⁻¹(α)` sum to the VaR
of the portfolio loss in excess of its mean: `∑ᵢ CVaRᵢ = VaR_α(∑ wᵢXᵢ) − ∑ wᵢ E Xᵢ`. -/
theorem sum_componentVaR_eq_valueAtRisk_sub
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (w : ι → ℝ) (hα : α ∈ Ioo 0 1)
    (hvar : 0 < w ⬝ᵥ ((Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ w)) :
    ∑ i, componentVaR w (Matrix.of fun i j ↦ cov[X i, X j; P]) (PhiInv α) i =
      valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α - ∑ i, w i * P[X i] := by
  rw [sum_componentVaR_eq_portfolioVaRN _ _ _ hvar,
    valueAtRisk_portfolio_gaussian_eq_portfolioVaRN hX w hα, add_sub_cancel_left]

end Gaussian

end MathFinLib
