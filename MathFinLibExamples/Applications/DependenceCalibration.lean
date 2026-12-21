/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Using the library: dependence calibration for a three-asset portfolio

A risk desk checks illustrative dependence quotes. Two quoted correlations of `4/5` restrict
the missing third quote to `[7/25, 1]` if the matrix is to give nonnegative portfolio variance.
A Kendall tau of `1/6` identifies an FGM copula with parameter `3/4`, and `1/4` exceeds that
family's range.

For two positive lognormal volatilities, the endpoint bounds give a positive argument for the
logarithm in the Gaussian inverse and put the recovered parameter in `[-1, 1]`. With all
volatilities set to `√(log 2)`, the Gaussian coupling fits the Pearson targets `0` and `3/4`
separately. Together the three quotes `(0, 3/4, 3/4)` would force a negative determinant for
the covariance matrix of unit-variance returns. The quote `-3/4` for an individual pair is also
impossible with these margins. Its logarithm argument is positive and its inverse parameter
is `-2`.

## Main results

* `missing_portfolio_quote_range` and `missing_quote_at_singular_boundary` certify the portfolio
  variance range and the lower endpoint's singularity.
* `fgm_tau_quote` fits `1/6` uniquely and rejects `1/4` in the FGM family.
* `gaussian_lognormal_calibration_iff` gives the feasible quote interval and the unique inverse
  for a Gaussian coupling with positive lognormal volatilities.
* `sample_lognormal_pair_quotes` calibrates each of the two distinct targets in the sample.
  `sample_joint_quotes_infeasible` rules out their proposed arrangement across three assets.
* `sample_negative_quote_rejected` checks the failed pair quote against the bound for every
  coupling of its margins.

## References

The volatilities and quotes are chosen for these examples. Yang Ye proved the correlation
matrix, covariance, Kendall tau and lognormal results used below in MathFinLib PR #858.

* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Ch. 18, Theorem 18.2,
  equations (18.3)–(18.4), and Calculation 18.7.
* [Embrechts, McNeil and Straumann (2002)][EmbrechtsMcNeilStraumann2002], §§5–6.
* [Nelsen, *An Introduction to Copulas*][Nelsen2006], §5.1.

## Tags

correlation matrix, Gaussian coupling, lognormal, Kendall's tau, FGM copula, portfolio variance,
MSC 62H05, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib.Examples.DependenceCalibration

open Matrix MeasureTheory ProbabilityTheory

local notation "pearson[" X ", " Y "; " P "]" =>
  cov[X, Y; P] / Real.sqrt (Var[X; P] * Var[Y; P])

local notation "lognormalCorr[" s ", " t "; " P "]" =>
  pearson[fun q : ℝ × ℝ ↦ Real.exp (s * Prod.fst q),
    fun q : ℝ × ℝ ↦ Real.exp (t * Prod.snd q); P]

/-- If assets 1 and 2 each have correlation `4/5` with asset 3, the portfolio variance
quadratic form is nonnegative for all weights exactly when their mutual quote is in
`[7/25, 1]`. The determinant is the square of the radius `9/25` minus the squared
distance from the center `16/25`. -/
theorem missing_portfolio_quote_range (r : ℝ) :
    (∀ w : Fin 3 → ℝ, 0 ≤ w ⬝ᵥ (correlationTriple r (4 / 5) (4 / 5) *ᵥ w)) ↔
      r ∈ Set.Icc (7 / 25) 1 := by
  rw [dotProduct_mulVec_correlationTriple_iff (by norm_num) (by norm_num)]
  rw [show 1 - r ^ 2 - (4 / 5 : ℝ) ^ 2 - (4 / 5) ^ 2 + 2 * r * (4 / 5) * (4 / 5) =
    (9 / 25 : ℝ) ^ 2 - (r - 16 / 25) ^ 2 by ring,
    sub_nonneg, sq_le_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 25), abs_le]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- The lower endpoint `7/25` passes the variance check and gives a singular matrix. -/
theorem missing_quote_at_singular_boundary :
    (∀ w : Fin 3 → ℝ, 0 ≤ w ⬝ᵥ (correlationTriple (7 / 25) (4 / 5) (4 / 5) *ᵥ w)) ∧
      (correlationTriple (7 / 25) (4 / 5) (4 / 5)).det = 0 := by
  refine ⟨(missing_portfolio_quote_range _).2 ⟨le_rfl, by norm_num⟩, ?_⟩
  rw [det_correlationTriple]
  norm_num

/-- The quote `τ = 1/6` has exactly one FGM parameter in `[-1, 1]`, namely `3/4`.
The quote `τ = 1/4` is unattainable within the admissible FGM family. -/
theorem fgm_tau_quote :
    IsCopula (fgmCopula (3 / 4)) ∧
    kendallTau (fgmCopula (3 / 4)) = 1 / 6 ∧
    (∀ θ : ℝ, |θ| ≤ 1 → kendallTau (fgmCopula θ) = 1 / 6 → θ = 3 / 4) ∧
    (∀ θ : ℝ, |θ| ≤ 1 → kendallTau (fgmCopula θ) ≠ 1 / 4) := by
  have hθ : |(3 / 4 : ℝ)| ≤ 1 := by norm_num
  refine ⟨isCopula_fgmCopula hθ, ?_, ?_, ?_⟩
  · rw [kendallTau_fgmCopula hθ]
    norm_num
  · intro θ hθ hτ
    rw [kendallTau_fgmCopula hθ] at hτ
    linarith
  · intro θ hθ hτ
    rw [kendallTau_fgmCopula hθ] at hτ
    linarith [(abs_le.1 hθ).2]

/-- For positive volatilities the lognormal quote interval characterizes Gaussian calibration.
The inverse has a positive logarithm argument, its parameter satisfies `r² ≤ 1`, and it is the
unique valid Gaussian parameter realizing the target. The endpoint bounds also apply to any
coupling with the same standard normal margins. -/
theorem gaussian_lognormal_calibration_iff {σ₁ σ₂ u : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let D := Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1))
    let r := Real.log (1 + u * D) / (σ₁ * σ₂)
    u ∈ Set.Icc ((Real.exp (-(σ₁ * σ₂)) - 1) / D) ((Real.exp (σ₁ * σ₂) - 1) / D) ↔
      0 < 1 + u * D ∧ r ^ 2 ≤ 1 ∧ lognormalCorr[σ₁, σ₂; bivariateNormalLaw r] = u ∧
        ∀ s : ℝ, s ^ 2 ≤ 1 → lognormalCorr[σ₁, σ₂; bivariateNormalLaw s] = u → s = r := by
  dsimp only
  set D := Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1))
  set x := 1 + u * D
  set r := Real.log x / (σ₁ * σ₂)
  have hσ := mul_pos hσ₁ hσ₂
  have hexp_sub (σ : ℝ) (hσ : 0 < σ) : 0 < Real.exp (σ ^ 2) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (sq_pos_of_ne_zero hσ.ne'))
  have hD : 0 < D := Real.sqrt_pos.2 (mul_pos (hexp_sub σ₁ hσ₁) (hexp_sub σ₂ hσ₂))
  constructor
  · rintro ⟨hu₁, hu₂⟩
    have hlo : Real.exp (-(σ₁ * σ₂)) ≤ x := by
      dsimp [x]
      linarith [(div_le_iff₀ hD).1 hu₁]
    have hhi : x ≤ Real.exp (σ₁ * σ₂) := by
      dsimp [x]
      linarith [(le_div_iff₀ hD).1 hu₂]
    have hx := (Real.exp_pos _).trans_le hlo
    have hexp : Real.exp (r * σ₁ * σ₂) = x := by
      rw [mul_assoc, show r * (σ₁ * σ₂) = Real.log x from div_mul_cancel₀ _ hσ.ne',
        Real.exp_log hx]
    have hr : r ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor
      · apply (mul_le_mul_iff_left₀ hσ).1
        rwa [neg_one_mul, ← mul_assoc, ← Real.exp_le_exp, hexp]
      · apply (mul_le_mul_iff_left₀ hσ).1
        rwa [one_mul, ← mul_assoc, ← Real.exp_le_exp, hexp]
    refine ⟨hx, hr, ?_, ?_⟩
    · rw [corr_lognormal_gaussianCoupling hr hσ₁.ne' hσ₂.ne', hexp]
      change (x - 1) / D = u
      exact (div_eq_iff hD.ne').2 (by dsimp [x]; ring)
    · intro s hs hquote
      rw [corr_lognormal_gaussianCoupling hs hσ₁.ne' hσ₂.ne'] at hquote
      change (Real.exp (s * σ₁ * σ₂) - 1) / D = u at hquote
      have hfit : Real.exp (s * σ₁ * σ₂) = x := by
        dsimp [x]
        linarith [(div_eq_iff hD.ne').1 hquote]
      have hprod := Real.exp_injective (hfit.trans hexp.symm)
      exact mul_right_cancel₀ hσ₁.ne' (mul_right_cancel₀ hσ₂.ne' hprod)
  · rintro ⟨-, hr, hquote, -⟩
    have hb := corr_exp_stdNormalPair_bounds
      (map_fst_bivariateNormalLaw hr) (map_snd_bivariateNormalLaw r) hσ₁ hσ₂
    rwa [hquote] at hb

/-- The illustrative common positive lognormal volatility gives `exp (σ²) = 2`. -/
noncomputable def sampleLogVolatility : ℝ := Real.sqrt (Real.log 2)

private theorem sampleLogVolatility_pos : 0 < sampleLogVolatility :=
  Real.sqrt_pos.2 (Real.log_pos (by norm_num))

private theorem sampleVolatility_mul_self :
    sampleLogVolatility * sampleLogVolatility = Real.log 2 :=
  Real.mul_self_sqrt (Real.log_nonneg (by norm_num))

private theorem sample_correlation_denominator :
    Real.sqrt ((Real.exp (sampleLogVolatility ^ 2) - 1) *
      (Real.exp (sampleLogVolatility ^ 2) - 1)) = 1 := by
  rw [pow_two, sampleVolatility_mul_self, Real.exp_log (by norm_num)]
  norm_num

/-- At the common volatility `√(log 2)` the target `0` fits at parameter `0` and the
target `3/4` fits at the valid Gaussian parameter `log (7/4) / log 2`. -/
theorem sample_lognormal_pair_quotes :
    lognormalCorr[sampleLogVolatility, sampleLogVolatility; bivariateNormalLaw 0] = 0 ∧
    let r := Real.log (7 / 4) / Real.log 2
    r ^ 2 ≤ 1 ∧
      lognormalCorr[sampleLogVolatility, sampleLogVolatility; bivariateNormalLaw r] = 3 / 4 := by
  have fit (u : ℝ) (hlo : -1 / 2 ≤ u) (hhi : u ≤ 1) :
      let r := Real.log (1 + u) / Real.log 2
      r ^ 2 ≤ 1 ∧
        lognormalCorr[sampleLogVolatility, sampleLogVolatility; bivariateNormalLaw r] = u := by
    have hs := gaussian_lognormal_calibration_iff (u := u)
      sampleLogVolatility_pos sampleLogVolatility_pos
    dsimp only at hs
    rw [sample_correlation_denominator, sampleVolatility_mul_self,
      mul_one, Real.exp_neg, Real.exp_log (by norm_num)] at hs
    have hab : u ∈ Set.Icc ((2 : ℝ)⁻¹ - 1) (2 - 1) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨-, hr, hfit, -⟩ := hs.1 (by simpa only [div_one] using hab)
    exact ⟨hr, hfit⟩
  constructor
  · simpa using (fit 0 (by norm_num) (by norm_num)).2
  · simpa only [show (1 : ℝ) + 3 / 4 = 7 / 4 by norm_num] using
      fit (3 / 4) (by norm_num) (by norm_num)

/-- At `√(log 2)` the target `-3/4` is below the lower correlation bound `-1/2` for every
coupling of the standard normal margins. The inverse's logarithm argument is positive and the
parameter it would produce is `-2`, outside `[-1, 1]`. -/
theorem sample_negative_quote_rejected {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h₁ : P.map Prod.fst = gaussianReal 0 1) (h₂ : P.map Prod.snd = gaussianReal 0 1) :
    0 < (1 : ℝ) - 3 / 4 ∧ Real.log (1 - 3 / 4) / Real.log 2 = -2 ∧
      lognormalCorr[sampleLogVolatility, sampleLogVolatility; P] ≠ -(3 / 4) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hexp : Real.exp (-2 * Real.log 2) = 1 - 3 / 4 := by
      rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg,
        Real.exp_add, Real.exp_log (by norm_num)]
      norm_num
    rw [← hexp, Real.log_exp, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  · intro hquote
    have hb := (corr_exp_stdNormalPair_bounds h₁ h₂
      sampleLogVolatility_pos sampleLogVolatility_pos).1
    rw [sampleVolatility_mul_self, sample_correlation_denominator, hquote, Real.exp_neg,
      Real.exp_log (by norm_num)] at hb
    norm_num at hb

/-- The separate Gaussian fits in `sample_lognormal_pair_quotes` cannot coexist as the Pearson
quotes `(0, 3/4, 3/4)` of three square-integrable returns with positive variances under a common
probability law. Scaling by standard deviations gives unit variances and would force the
covariance determinant to be `-1/8`. -/
theorem sample_joint_quotes_infeasible {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R : Fin 3 → Ω → ℝ}
    (hR : ∀ i, MemLp (R i) 2 μ) (hvar : ∀ i, 0 < Var[R i; μ])
    (h₁₂ : pearson[R 0, R 1; μ] = 0) (h₁₃ : pearson[R 0, R 2; μ] = 3 / 4)
    (h₂₃ : pearson[R 1, R 2; μ] = 3 / 4) : False := by
  let S (i : Fin 3) : Ω → ℝ := (Real.sqrt (Var[R i; μ]))⁻¹ • R i
  have hS (i : Fin 3) : MemLp (S i) 2 μ := (hR i).const_smul _
  have hnorm (i j : Fin 3) : cov[S i, S j; μ] = pearson[R i, R j; μ] := by
    dsimp only [S]
    rw [covariance_smul_left, covariance_smul_right, Real.sqrt_mul (hvar i).le]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hdiag (i : Fin 3) : cov[S i, S i; μ] = 1 := by
    rw [hnorm, covariance_self (hR i).aemeasurable, Real.sqrt_mul_self (hvar i).le,
      div_self (hvar i).ne']
  have hs₁₂ := (hnorm 0 1).trans h₁₂
  have hs₁₃ := (hnorm 0 2).trans h₁₃
  have hs₂₃ := (hnorm 1 2).trans h₂₃
  have hcov : (Matrix.of fun i j ↦ cov[S i, S j; μ]) = correlationTriple 0 (3 / 4) (3 / 4) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [correlationTriple, hdiag, hs₁₂, hs₁₃, hs₂₃, covariance_comm (S 1) (S 0),
        covariance_comm (S 2) (S 0), covariance_comm (S 2) (S 1)]
  have hdet := det_condition_of_covariance_eq_correlationTriple hS hcov
  norm_num at hdet

end MathFinLib.Examples.DependenceCalibration
