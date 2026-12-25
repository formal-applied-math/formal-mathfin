/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp

/-!
# Capital Asset Pricing Model (CAPM)

The CAPM uses the same return moments as Markowitz portfolio theory. This file defines
beta and the security market line in terms of those moments. The beta identities for
square-integrable random returns follow from linearity of covariance.

## Main definitions

* `beta`: the CAPM beta `Cov(R, R_M) / Var(R_M)`, defined as a ratio of its two inputs.
* `securityMarketLine`: `R_f + β (E[R_M] − R_f)`.
* `jensenAlpha`: the excess of the expected return over the security market line,
  `E[R] − (R_f + β (E[R_M] − R_f))`.

## Main results

* `jensenAlpha_eq_zero_iff`: the CAPM pricing identity `E[R_i] = SML` ⟺ `α_i = 0`
  (Mathlib's `sub_eq_zero`).
* `beta_linearity_two` / `beta_linearity_finset`: a portfolio's beta is the
  weighted sum of its components' betas when the portfolio covariance is
  given as a weighted sum.
* `beta_covariance_two` / `beta_covariance_finset`: the same for portfolios
  of square-integrable random returns, by linearity of covariance.
* `beta_market`: the market's beta is `1` (for nonzero market variance).
* `beta_of_riskFree`: the risk-free asset's beta is `0` (zero covariance with the market).
* `sum_mul_beta_eq_one`: the weighted average beta of a portfolio's assets against it is `1`.
* `beta_cash_mix`: mixing a return with cash at weight `lam` scales its beta by `lam`.

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], Ch 9.3
* [Sharpe, *Capital asset prices*][Sharpe1964]

## Tags

capital asset pricing model, security market line, beta, Jensen's alpha, systematic risk, MSC 91G10,
JEL G12
-/

@[expose] public section

namespace MathFinLib

/-- CAPM beta: `β = Cov(R, R_M) / Var(R_M)`. Defined algebraically as a ratio. -/
noncomputable def beta (covRRm varRm : ℝ) : ℝ := covRRm / varRm

/-- Security Market Line: the CAPM equilibrium expected return as a function of beta. -/
noncomputable def securityMarketLine (rf β eRm : ℝ) : ℝ := rf + β * (eRm - rf)

/-- **Jensen's alpha**: the excess of the expected return over the SML
prediction, `α = E[R] − (R_f + β (E[R_M] − R_f))`. The CAPM pricing
identity is precisely `α = 0`. -/
noncomputable def jensenAlpha (eR rf β eRm : ℝ) : ℝ :=
  eR - securityMarketLine rf β eRm

/-- The CAPM pricing identity `E[R] = R_f + β (E[R_M] − R_f)` holds iff
Jensen's alpha vanishes — Mathlib's `sub_eq_zero` through the `jensenAlpha`
definition. -/
lemma jensenAlpha_eq_zero_iff (eR rf β eRm : ℝ) :
    jensenAlpha eR rf β eRm = 0 ↔ eR = securityMarketLine rf β eRm :=
  sub_eq_zero

/-- A risk-free asset (zero covariance with the market) has beta zero. -/
lemma beta_of_riskFree (varRm : ℝ) :
    beta 0 varRm = 0 := by
  unfold beta
  exact zero_div varRm

/-- The market portfolio's beta is one: when `R_i = R_M`, `Cov(R_M, R_M) = Var(R_M)`
so `β_M = 1`. -/
lemma beta_market {varRm : ℝ} (hVar : varRm ≠ 0) :
    beta varRm varRm = 1 := by
  unfold beta
  exact div_self hVar

/-- **Beta linearity** for a two-asset portfolio: the portfolio's beta is the
weight-sum of the component betas.

For a portfolio `R_p = w_1 R_1 + w_2 R_2`, bilinearity of covariance gives
`Cov(R_p, R_M) = w_1 Cov(R_1, R_M) + w_2 Cov(R_2, R_M)`, so dividing by
`Var(R_M)` yields the result. -/
lemma beta_linearity_two
    {varRm : ℝ} (hVar : varRm ≠ 0)
    (w₁ w₂ covR₁Rm covR₂Rm : ℝ) :
    beta (w₁ * covR₁Rm + w₂ * covR₂Rm) varRm =
      w₁ * beta covR₁Rm varRm + w₂ * beta covR₂Rm varRm := by
  unfold beta
  field_simp

/-- **Beta linearity** for a finite-index portfolio: the portfolio's beta is the
weight-sum of the component betas.

For weights `w : ι → ℝ` and component covariances `c : ι → ℝ`, bilinearity of
covariance gives `Cov(∑ w_i R_i, R_M) = ∑ w_i Cov(R_i, R_M)`. -/
lemma beta_linearity_finset
    {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (varRm : ℝ) :
    beta (∑ i ∈ s, w i * c i) varRm = ∑ i ∈ s, w i * beta (c i) varRm := by
  unfold beta
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_div_assoc]

section RandomReturns

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- The beta of a weighted sum of two square-integrable returns is the weighted sum
of their betas against the same market return of nonzero variance. -/
lemma beta_covariance_two {R₁ R₂ RM : Ω → ℝ} (h₁ : MemLp R₁ 2 P) (h₂ : MemLp R₂ 2 P)
    (hM : MemLp RM 2 P) (hVar : Var[RM; P] ≠ 0) (w₁ w₂ : ℝ) :
    beta cov[w₁ • R₁ + w₂ • R₂, RM; P] Var[RM; P] =
      w₁ * beta cov[R₁, RM; P] Var[RM; P] + w₂ * beta cov[R₂, RM; P] Var[RM; P] := by
  rw [covariance_add_left (h₁.const_smul w₁) (h₂.const_smul w₂) hM]
  simpa only [covariance_smul_left] using
    beta_linearity_two hVar w₁ w₂ cov[R₁, RM; P] cov[R₂, RM; P]

/-- The beta of a finite portfolio of square-integrable returns is the weighted sum
of the component betas. The algebraic identity also holds at zero market variance
with Lean's totalised division. -/
lemma beta_covariance_finset {ι : Type*} (s : Finset ι) (w : ι → ℝ) (R : ι → Ω → ℝ)
    {RM : Ω → ℝ} (hR : ∀ i ∈ s, MemLp (R i) 2 P) (hM : MemLp RM 2 P) :
    beta cov[∑ i ∈ s, w i • R i, RM; P] Var[RM; P] =
      ∑ i ∈ s, w i * beta cov[R i, RM; P] Var[RM; P] := by
  rw [covariance_sum_left' (fun i hi ↦ (hR i hi).const_smul (w i)) hM]
  simpa only [covariance_smul_left] using
    beta_linearity_finset s w (fun i ↦ cov[R i, RM; P]) Var[RM; P]

/-- The weighted average of the betas of a portfolio's assets against the portfolio is `1`. -/
theorem sum_mul_beta_eq_one {ι : Type*} (s : Finset ι) (w : ι → ℝ) (R : ι → Ω → ℝ)
    (hR : ∀ i ∈ s, MemLp (R i) 2 P) (hVar : Var[∑ j ∈ s, w j • R j; P] ≠ 0) :
    ∑ i ∈ s, w i * beta cov[R i, ∑ j ∈ s, w j • R j; P] Var[∑ j ∈ s, w j • R j; P] = 1 := by
  have hM : MemLp (∑ j ∈ s, w j • R j) 2 P :=
    memLp_finsetSum' s fun j hj ↦ (hR j hj).const_smul (w j)
  rw [← beta_covariance_finset s w R hR hM, covariance_self hM.aemeasurable, beta_market hVar]

end RandomReturns

/-- Mixing a return with cash at weight `lam` scales its beta by `lam`. -/
theorem beta_cash_mix {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {R RM : Ω → ℝ} (hR : MeasureTheory.Integrable R P)
    (rf lam : ℝ) :
    beta (ProbabilityTheory.covariance (fun ω ↦ (1 - lam) * rf + lam * R ω) RM P)
        (ProbabilityTheory.variance RM P)
      = lam * beta (ProbabilityTheory.covariance R RM P) (ProbabilityTheory.variance RM P) := by
  rw [ProbabilityTheory.covariance_const_add_left (hR.const_mul lam),
    ProbabilityTheory.covariance_const_mul_left]
  unfold beta
  exact mul_div_assoc _ _ _

end MathFinLib
