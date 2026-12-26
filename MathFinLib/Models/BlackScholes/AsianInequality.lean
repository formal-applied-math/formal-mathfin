/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.AsianGeometricN
public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Models.BlackScholes.PDE

/-!
# Geometric vs arithmetic Asian options

The geometric Asian option's payoff is bounded above by the arithmetic Asian
option's payoff at every state, because the geometric mean of positive numbers
is at most their arithmetic mean (AM-GM).

For prices `S_{t_1}, …, S_{t_n} ≥ 0`:

  `(∏ S_{t_i})^{1/n} ≤ (1/n) ∑ S_{t_i}`.

Since `x ↦ max(x − K, 0)` is monotone non-decreasing:

  `max(geomMean − K, 0) ≤ max(arithMean − K, 0)`.

Integrating over the pricing measure preserves this pointwise inequality. In the
Black–Scholes model with a Brownian driver the geometric Asian price has a closed
form, the Black–Scholes call `bsCallFormula` at an effective spot and volatility
(`geomAsianN_call_price`, `Models/BlackScholes/AsianGeometricN.lean`), so the arithmetic Asian
call, which has no closed form, is bounded below by that `bsCallFormula` value.

## Main results

* `asian_payoff_geom_le_arith_n`: the geometric Asian payoff is bounded above by the arithmetic
  Asian payoff over `n` dates (Mathlib's `Real.geom_mean_le_arith_mean_weighted` at weights
  `1/n`).
* `geomAsianN_bsCallFormula_le_arith`: the price-level bound — the closed-form geometric-Asian
  price `bsCallFormula K r σ_G Ŝ₀ T` is at most the discounted expected arithmetic-Asian payoff
  of the Black–Scholes GBM sampled at the same dates.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], Ch 26.13
* [A. G. Z. Kemna and A. C. F. Vorst, *A pricing method for options based on average asset
  values*][KemnaVorst1990]

## Tags

Asian option, arithmetic average, geometric average, AM–GM inequality, price bound,
average price option, MSC 91G20, MSC 60E15, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Real

/-- **n-date geometric vs arithmetic Asian payoff**: the geometric-mean Asian
call payoff is bounded above by the arithmetic-mean one, for any number `n` of
averaging dates, by AM-GM at equal weights `1/n`. -/
lemma asian_payoff_geom_le_arith_n {n : ℕ} (S : Fin n → ℝ)
    (h_nn : ∀ i, 0 ≤ S i) (hn : 0 < n) (K : ℝ) :
    max ((∏ i, S i ^ ((n : ℝ)⁻¹)) - K) 0 ≤ max ((∑ i, S i) / n - K) 0 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n ↦ (n : ℝ)⁻¹) S
    (fun _ _ ↦ by positivity) (by simp [hn.ne']) fun i _ ↦ h_nn i
  rw [← Finset.mul_sum, inv_mul_eq_div] at h
  exact max_le_max (sub_le_sub_right h K) le_rfl

/-! ### The price-level bound in the Black–Scholes model -/

section PriceBound

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Integrability of an individual fixing, including the initial date. -/
lemma integrable_gbm_fixing (hB : IsPreBrownianReal B μ) (t : ℝ≥0) (S₀ r σ : ℝ) :
    Integrable (fun ω ↦ S₀ * Real.exp ((r - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) μ := by
  have h : Integrable (fun ω ↦ Real.exp (σ * B t ω)) μ := by
    rw [show (fun ω ↦ Real.exp (σ * B t ω)) = (fun x ↦ Real.exp (σ * x)) ∘ B t
      from rfl]
    refine Integrable.comp_aemeasurable ?_ (hB.aemeasurable _)
    rw [(hB.hasLaw_eval t).map_eq]
    exact integrable_exp_mul_gaussianReal σ
  refine (h.const_mul (S₀ * Real.exp ((r - σ ^ 2 / 2) * (t : ℝ)))).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.exp_add]
  ring

/-- The arithmetic-average Asian call payoff of a Black–Scholes GBM sampled at dates `τ` is
integrable: it is the positive part of a finite sum of lognormals minus a constant. -/
lemma integrable_arithAsian_payoff (hB : IsPreBrownianReal B μ) {n : ℕ} (τ : Fin n → ℝ≥0)
    (S₀ K r σ : ℝ) :
    Integrable (fun ω ↦ max ((∑ i, S₀ * Real.exp ((r - σ ^ 2 / 2) * (τ i : ℝ) + σ * B (τ i) ω))
      / n - K) 0) μ := by
  have hi := integrable_finsetSum Finset.univ fun i _ ↦ integrable_gbm_fixing hB (τ i) S₀ r σ
  exact ((hi.div_const _).sub'
    (integrable_const K)).pos_part

/-- **The geometric-Asian closed form bounds the arithmetic Asian call from below.** For a
Black–Scholes GBM `S_u = S₀·exp((r − σ²/2)u + σB_u)` sampled at dates `τ : Fin n → ℝ≥0`
(all `≤ T`, non-degenerate log-driver variance), the Black–Scholes call at the geometric
average's effective spot `Ŝ₀` and volatility `σ_G` — which is the geometric-Asian price,
`geomAsianN_call_price` — is at most the discounted expected arithmetic-Asian call payoff
`e^{−rT}·𝔼[max((1/n)∑ᵢ S_{τᵢ} − K, 0)]`. The proof integrates the pointwise AM–GM payoff
bound `asian_payoff_geom_le_arith_n`. -/
theorem geomAsianN_bsCallFormula_le_arith (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ≥0) (hτT : ∀ i, τ i ≤ T)
    (S₀ K r σ Tmat : ℝ) (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hTmat : 0 < Tmat)
    (hV : 0 < geomAsianVar τ) :
    bsCallFormula K r (geomAsianEffVol σ Tmat τ) (geomAsianEffSpot S₀ r σ Tmat τ) Tmat ≤
      ∫ ω, Real.exp (-r * Tmat) *
        max ((∑ i, S₀ * Real.exp ((r - σ ^ 2 / 2) * (τ i : ℝ) + σ * B (τ i) ω)) / n - K) 0
        ∂μ := by
  calc bsCallFormula K r (geomAsianEffVol σ Tmat τ) (geomAsianEffSpot S₀ r σ Tmat τ) Tmat
      = ∫ ω, Real.exp (-r * Tmat) *
          max ((∏ i, (S₀ * Real.exp ((r - σ ^ 2 / 2) * (τ i : ℝ) + σ * B (τ i) ω))
            ^ ((n : ℝ)⁻¹)) - K) 0 ∂μ := by
        rw [geomAsianN_call_price hB T hn τ hτT S₀ K r σ Tmat hS₀ hK hσ hTmat hV, bsCallFormula,
          neg_mul]
    _ ≤ _ := integral_mono_of_nonneg
        (ae_of_all _ fun ω ↦ mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
        ((integrable_arithAsian_payoff hB τ S₀ K r σ).const_mul _)
        (ae_of_all _ fun ω ↦ mul_le_mul_of_nonneg_left
          (asian_payoff_geom_le_arith_n _ (fun i ↦ by positivity) hn K) (Real.exp_pos _).le)

/-- The lower bound on the arithmetic Asian call written in the canonical vanilla price. -/
theorem geomAsianN_bsCallPrice_le_arith (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ≥0) (hτT : ∀ i, τ i ≤ T)
    (S₀ K r σ Tmat : ℝ) (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hTmat : 0 < Tmat)
    (hV : 0 < geomAsianVar τ) :
    bsCallPrice K r (geomAsianEffVol σ Tmat τ) (geomAsianEffSpot S₀ r σ Tmat τ) Tmat ≤
      ∫ ω, Real.exp (-r * Tmat) *
        max ((∑ i, S₀ * Real.exp ((r - σ ^ 2 / 2) * (τ i : ℝ) + σ * B (τ i) ω)) / n - K) 0
        ∂μ := by
  have hS : 0 < geomAsianEffSpot S₀ r σ Tmat τ := mul_pos hS₀ (Real.exp_pos _)
  have hvol : 0 < geomAsianEffVol σ Tmat τ := mul_pos hσ (Real.sqrt_pos.2 (div_pos hV hTmat))
  rw [bsCallPrice_eq_formula hS hK hvol hTmat]
  exact geomAsianN_bsCallFormula_le_arith hB T hn τ hτT S₀ K r σ Tmat hS₀ hK hσ hTmat hV

end PriceBound

end MathFinLib
