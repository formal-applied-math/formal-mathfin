/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Performance.Ratios
public import Mathlib.Probability.Moments.Variance

/-!
# The Capital Market Line of a risky fund and cash

In the presence of a risk-free asset with rate `r_f` and a risky fund with mean
`μ_t` and standard deviation `σ_t > 0`, the blend `α · fund + (1 − α) · risk-free`
has these properties for `α ≥ 0`. For a tangent fund these describe the Capital Market Line.

* **CML equation**: `μ_combined = r_f + α · σ_t · Sharpe_t`, i.e. the (mean, std)
  pairs trace the line `μ = r_f + Sharpe_t · σ` through `(0, r_f)`.
* **Sharpe invariance**: the Sharpe ratio of any CML portfolio equals the
  tangent Sharpe ratio (for `α > 0`, `σ_t > 0`).
* **Decomposition**: any `(μ_p, σ_p)` lying on the CML decomposes uniquely as
  `α = σ_p / σ_t` units of the tangent fund plus `1 − α` units of risk-free.

The results describe blends of the given fund and cash. The fund's optimality is an input
when interpreting the blends as efficient portfolios. That the minimum-variance portfolios of risky
assets are themselves the mixes of two funds is `isMinOn_variance_iff_eq_two_fund`
(`Choice/Portfolio/MarkowitzLagrangian.lean`).

## Main definitions

* `cmlMean`: the expected return `α μ_t + (1 − α) r_f` of the mix of the tangent portfolio at
  weight `α` and the risk-free asset.
* `cmlStdev`: the signed scaling `α σ_t`, which is the standard deviation when `α ≥ 0`.

## Main results

* `cml_equation`: `μ_combined = r_f + Sharpe_t · σ_combined` on the CML.
* `cml_sharpeRatio_invariant`: Sharpe is preserved along the CML.
* `cml_weight_recovers_stdev` / `cml_weight_unique`: the weight
  `α = σ_p / σ_t` reproduces `σ_p`, and any weight attaining `σ_p` equals
  it — existence and uniqueness of the decomposition weight.
* `cml_mean_at_stdev`: mean recovery `μ_p = r_f + σ_p · Sharpe_t` at that weight.
* `existsUnique_cml_mix`: for a square-integrable risky return with positive variance and a
  nonnegative target standard deviation, exactly one nonnegative risky weight attains the target
  and the associated CML mean.

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], Ch 9.2
* [Tobin (1958)][Tobin1958]

## Tags

capital market line, two-fund separation, Tobin separation, tangent portfolio, risk-free asset,
Sharpe ratio, MSC 91G10, JEL G11, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Real

/-- CML portfolio expected return at tangent weight `α`. -/
noncomputable def cmlMean (μ_t r_f α : ℝ) : ℝ := α * μ_t + (1 - α) * r_f

/-- Signed scaling of volatility, which gives the standard deviation at a nonnegative weight `α`. -/
noncomputable def cmlStdev (σ_t α : ℝ) : ℝ := α * σ_t

/-- **CML equation**: `μ_combined = r_f + σ_combined · Sharpe_t`. -/
lemma cml_equation (μ_t σ_t r_f α : ℝ) (hσ_t : σ_t ≠ 0) :
    cmlMean μ_t r_f α =
      r_f + cmlStdev σ_t α * sharpeRatio μ_t r_f σ_t := by
  unfold cmlMean cmlStdev sharpeRatio
  field_simp
  ring

/-- With signed scaling `α · σ_t`, the ratio is invariant for nonzero `α` and `σ_t`.
For `α > 0` and `σ_t > 0`, this is the Sharpe ratio of the CML portfolio. -/
lemma cml_sharpeRatio_invariant (μ_t σ_t r_f α : ℝ)
    (hα : α ≠ 0) (hσ_t : σ_t ≠ 0) :
    sharpeRatio (cmlMean μ_t r_f α) r_f (cmlStdev σ_t α) =
      sharpeRatio μ_t r_f σ_t := by
  unfold cmlMean cmlStdev sharpeRatio
  have hασt_ne : α * σ_t ≠ 0 := mul_ne_zero hα hσ_t
  field_simp
  ring

/-- **CML decomposition — weight recovery**: the tangent-fund weight
`α = σ_p / σ_t` reproduces the target standard deviation,
`cmlStdev σ_t (σ_p/σ_t) = σ_p`: the weight is read off the target standard
deviation. Uniqueness is `cml_weight_unique`. -/
lemma cml_weight_recovers_stdev (σ_t σ_p : ℝ) (hσ_t : σ_t ≠ 0) :
    cmlStdev σ_t (σ_p / σ_t) = σ_p := by
  unfold cmlStdev
  field_simp

/-- **CML decomposition — weight uniqueness**: any weight attaining the
target stdev is the canonical one, `cmlStdev σ_t α = σ_p ⟹ α = σ_p / σ_t`
(Mathlib's `eq_div_iff`). Together with `cml_weight_recovers_stdev` this is
the full unique-weight statement of the decomposition. -/
lemma cml_weight_unique (σ_t α σ_p : ℝ) (hσ_t : σ_t ≠ 0)
    (h : cmlStdev σ_t α = σ_p) : α = σ_p / σ_t :=
  (eq_div_iff hσ_t).mpr h

/-- **Mean recovery on the CML**: a portfolio with std deviation `σ_p` on the
CML through `r_f` with tangent slope `Sharpe_t` has expected return
`μ_p = r_f + σ_p · Sharpe_t`. -/
lemma cml_mean_at_stdev (μ_t σ_t r_f σ_p : ℝ) (hσ_t : σ_t ≠ 0) :
    cmlMean μ_t r_f (σ_p / σ_t) = r_f + σ_p * sharpeRatio μ_t r_f σ_t := by
  rw [cml_equation _ _ _ _ hσ_t, cml_weight_recovers_stdev _ _ hσ_t]

section RandomReturns

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {R : Ω → ℝ}

/-- The mean of a risky return blended with a constant risk-free rate. -/
lemma integral_risky_riskFree_mix (hR : Integrable R P) (rf α : ℝ) :
    (∫ ω, (α * R ω + (1 - α) * rf) ∂P) = cmlMean (∫ ω, R ω ∂P) rf α := by
  rw [integral_add (hR.const_mul α) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, cmlMean]

/-- The volatility of a risky return blended with cash scales by the absolute risky weight. -/
lemma sqrt_variance_risky_riskFree_mix (hR : MemLp R 2 P) (rf α : ℝ) :
    √(Var[fun ω ↦ α * R ω + (1 - α) * rf; P]) = |α| * √(Var[R; P]) := by
  rw [variance_add_const (hR.const_mul α).aestronglyMeasurable, variance_const_mul,
    sqrt_mul (sq_nonneg α), sqrt_sq_eq_abs]

/-- **A unique risky and risk-free blend at each CML volatility.** If the given fund's
return `R` is square-integrable with positive variance, each target volatility `σ ≥ 0`
is attained by exactly one blend with nonnegative weight `α` in the fund. Its mean is
`rf + σ · sharpeRatio (E[R]) rf (√Var[R])`. -/
theorem existsUnique_cml_mix (hR : MemLp R 2 P) (hVar : 0 < Var[R; P]) (rf : ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    let mix (α : ℝ) (ω : Ω) := α * R ω + (1 - α) * rf
    ∃! α : ℝ, 0 ≤ α ∧ √(Var[mix α; P]) = σ ∧
      (∫ ω, mix α ω ∂P) = rf + σ * sharpeRatio (∫ ω, R ω ∂P) rf (√(Var[R; P])) := by
  dsimp only
  have hσt := sqrt_pos.mpr hVar
  have hα := div_nonneg hσ hσt.le
  refine ⟨σ / √(Var[R; P]), ⟨hα, ?_, ?_⟩, ?_⟩
  · rw [sqrt_variance_risky_riskFree_mix hR, abs_of_nonneg hα]
    exact cml_weight_recovers_stdev _ _ hσt.ne'
  · rw [integral_risky_riskFree_mix (hR.integrable one_le_two)]
    exact cml_mean_at_stdev _ _ _ _ hσt.ne'
  · intro α h
    have hv := h.2.1
    rw [sqrt_variance_risky_riskFree_mix hR, abs_of_nonneg h.1] at hv
    exact cml_weight_unique _ _ _ hσt.ne' hv

end RandomReturns

end MathFinLib
