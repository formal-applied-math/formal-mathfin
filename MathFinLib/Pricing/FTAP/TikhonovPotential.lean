/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAPOnePeriodVector

/-!
# The Tikhonov-regularised softplus potential

The one-period softplus potential `θ ↦ ∫ softplus ⟪θ, x⟫ ∂ρ` of `FTAPOnePeriodVector.lean`, here for
a law `ρ` on a finite-dimensional space `F`, plus the quadratic term `ε/2 ‖θ‖²`. The quadratic term
makes it coercive with no arbitrage hypothesis, so a minimiser `θ_ε` always exists, and it keeps
`θ_ε` in the orthogonal complement of the redundant directions. The first-order condition is
`∫ σ⟪θ_ε, x⟫ • x ∂ρ = -ε • θ_ε` with `σ` the logistic function, from which two bounds follow with
no arbitrage:

* `ε ‖θ_ε‖² ≤ 1`, so the right-hand side of the first-order condition tends to `0` with `ε`;
* `∫ ⟪θ_ε, x⟫⁺ ∂ρ ≤ 2`, so a direction `θ_ε / ‖θ_ε‖` of an escaping minimiser has gain
  positive part at most `2 / ‖θ_ε‖`.

This is the fibre analysis of the conditional one-period theorem
(`ConditionalOnePeriod.lean`): applied to the regular conditional law of a one-period gain given
`𝓕 t`, a no-arbitrage market keeps `θ_ε` bounded as `ε → 0`, and a cluster point of `θ_ε` solves
the first-order condition with `ε = 0`.

## Main definitions

* `tikhonovPotential ρ ε`: the potential `θ ↦ ∫ softplus ⟪θ, x⟫ ∂ρ + ε / 2 * ‖θ‖ ^ 2`.

## Main results

* `continuous_tikhonovPotential`, `tendsto_tikhonovPotential_cocompact`: continuity and
  coercivity.
* `integral_logistic_smul_add_smul_eq_zero`: the first-order condition at a minimiser.
* `mul_norm_sq_le_one`: `ε ‖θ_ε‖² ≤ 1`.
* `integral_posPart_inner_le_two`: `∫ ⟪θ_ε, x⟫⁺ ∂ρ ≤ 2`.
* `inner_eq_zero_of_inner_ae_eq_zero`: a minimiser is orthogonal to the redundant directions.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2

## Tags

fundamental theorem of asset pricing, softplus potential, Tikhonov regularisation,
conditional one-period market, JEL G13, MSC 91G20, MSC 90C25
-/

@[expose] public section

namespace MathFinLib.OnePeriodVector

open MeasureTheory Filter Topology

section Pointwise

/-- `σ(u) u ≥ -1`: the logistic weight cannot push a negative gain below `-1`. -/
lemma neg_one_le_logistic_mul (u : ℝ) : -1 ≤ logistic u * u := by
  rcases le_or_gt 0 u with hu | hu
  · exact (neg_one_lt_zero.le).trans (mul_nonneg (logistic_pos u).le hu)
  · have he := Real.exp_pos u
    have h1 := Real.add_one_le_exp (-u)
    have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    rw [logistic, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos he (Real.exp_pos (-u))]

/-- `u⁺ ≤ 2 (σ(u) u + 1)`: a positive gain is paid for by the logistic weight at least half. -/
lemma max_le_two_mul_logistic_mul_add_one (u : ℝ) : max u 0 ≤ 2 * (logistic u * u + 1) := by
  rcases le_or_gt 0 u with hu | hu
  · have hσ : 1 / 2 ≤ logistic u := by
      rw [logistic, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.one_le_exp hu]
    rw [max_eq_left hu]
    nlinarith [neg_one_le_logistic_mul u, mul_le_mul_of_nonneg_right hσ hu]
  · rw [max_eq_right hu.le]
    linarith [neg_one_le_logistic_mul u]

end Pointwise

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (ρ : Measure F) [IsProbabilityMeasure ρ]

/-- The **Tikhonov-regularised softplus potential** of a law `ρ`:
`θ ↦ ∫ softplus ⟪θ, x⟫ ∂ρ + ε / 2 * ‖θ‖ ^ 2`. -/
noncomputable def tikhonovPotential (ε : ℝ) (θ : F) : ℝ :=
  potential ρ (fun x : F ↦ x) θ + ε / 2 * ‖θ‖ ^ 2

variable {ρ}

omit [FiniteDimensional ℝ F] [BorelSpace F] in
lemma continuous_tikhonovPotential (hρ : Integrable (fun x : F ↦ x) ρ) (ε : ℝ) :
    Continuous (tikhonovPotential ρ ε) :=
  (continuous_potential ρ (fun x : F ↦ x) hρ).add (continuous_const.mul (continuous_norm.pow 2))

omit [BorelSpace F] [IsProbabilityMeasure ρ] in
/-- **Coercivity**: for `ε > 0` the regularised potential tends to `∞` at infinity, whatever the
law. -/
lemma tendsto_tikhonovPotential_cocompact {ε : ℝ} (hε : 0 < ε) :
    Tendsto (tikhonovPotential ρ ε) (cocompact F) atTop := by
  have h1 : Tendsto (fun θ : F ↦ ε / 2 * ‖θ‖ ^ 2) (cocompact F) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop
      (by positivity)
  exact tendsto_atTop_mono (fun θ ↦ le_add_of_nonneg_left
    (by unfold potential; exact integral_nonneg fun x ↦ softplus_nonneg _)) h1

lemma hasDerivAt_tikhonovPotential_dir (hρ : Integrable (fun x : F ↦ x) ρ) (ε : ℝ) (θ u : F) :
    HasDerivAt (fun t : ℝ ↦ tikhonovPotential ρ ε (θ + t • u))
      ((∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ) + ε * inner ℝ θ u) 0 := by
  have hq : HasDerivAt (fun t : ℝ ↦ ε / 2 * ‖θ + t • u‖ ^ 2) (ε * inner ℝ θ u) 0 := by
    have hfun : (fun t : ℝ ↦ ε / 2 * ‖θ + t • u‖ ^ 2) =
        fun t : ℝ ↦ ε / 2 * (‖θ‖ ^ 2 + 2 * inner ℝ θ u * t + ‖u‖ ^ 2 * t ^ 2) := by
      funext t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * inner ℝ θ u * t) (2 * inner ℝ θ u) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ θ u)
    have h2 : HasDerivAt (fun t : ℝ ↦ ‖u‖ ^ 2 * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖u‖ ^ 2)
    have h3 := (((hasDerivAt_const (0 : ℝ) (‖θ‖ ^ 2)).add h1).add h2).const_mul (ε / 2)
    convert h3 using 1
    ring
  exact (hasDerivAt_potential_dir ρ (fun x : F ↦ x) measurable_id hρ θ u).add hq

/-- **First-order condition** at a minimiser of the regularised potential, scalar form: for every
direction `u`, `∫ σ⟪θ, x⟫ ⟪u, x⟫ ∂ρ + ε ⟪θ, u⟫ = 0`. -/
lemma integral_logistic_mul_inner_add_eq_zero (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') (u : F) :
    (∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ) + ε * inner ℝ θ u = 0 := by
  have hmin0 : IsLocalMin (fun t : ℝ ↦ tikhonovPotential ρ ε (θ + t • u)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simp only [zero_smul, add_zero]; exact hmin _
  exact hmin0.hasDerivAt_eq_zero (hasDerivAt_tikhonovPotential_dir hρ ε θ u)

omit [FiniteDimensional ℝ F] [BorelSpace F] [IsProbabilityMeasure ρ] in
lemma integrable_logistic_smul (hρ : Integrable (fun x : F ↦ x) ρ) (θ : F) :
    Integrable (fun x : F ↦ logistic (inner ℝ θ x) • x) ρ := by
  refine Integrable.mono' hρ.norm
    ((continuous_logistic.comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
        hρ.aestronglyMeasurable)).smul hρ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (logistic_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (logistic_lt_one _).le

omit [FiniteDimensional ℝ F] [BorelSpace F] [IsProbabilityMeasure ρ] in
lemma integrable_logistic_mul_inner (hρ : Integrable (fun x : F ↦ x) ρ) (θ u : F) :
    Integrable (fun x : F ↦ logistic (inner ℝ θ x) * inner ℝ u x) ρ := by
  have hm : AEStronglyMeasurable (fun x : F ↦ inner ℝ u x) ρ :=
    (continuous_const.inner continuous_id).comp_aestronglyMeasurable hρ.aestronglyMeasurable
  refine Integrable.mono' (hρ.norm.const_mul ‖u‖)
    ((continuous_logistic.comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
        hρ.aestronglyMeasurable)).mul hm)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (logistic_pos _)]
  calc logistic (inner ℝ θ x) * |inner ℝ u x| ≤ 1 * (‖u‖ * ‖x‖) :=
        mul_le_mul (logistic_lt_one _).le (abs_real_inner_le_norm u x) (abs_nonneg _) zero_le_one
    _ = ‖u‖ * ‖x‖ := one_mul _

/-- **First-order condition** at a minimiser of the regularised potential, vector form:
`∫ σ⟪θ, x⟫ • x ∂ρ + ε • θ = 0`. -/
theorem integral_logistic_smul_add_smul_eq_zero (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') :
    ∫ x, logistic (inner ℝ θ x) • x ∂ρ + ε • θ = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  have hG := integrable_logistic_smul hρ θ
  have hu (u : F) : inner ℝ (∫ x, logistic (inner ℝ θ x) • x ∂ρ + ε • θ) u = 0 := by
    have h1 : inner ℝ (∫ x, logistic (inner ℝ θ x) • x ∂ρ) u =
        ∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ := by
      rw [real_inner_comm u, ← integral_inner (𝕜 := ℝ) hG u]
      simp_rw [real_inner_smul_right]
    rw [inner_add_left, h1, real_inner_smul_left]
    exact integral_logistic_mul_inner_add_eq_zero hρ hmin u
  exact hu _

/-- **`ε ‖θ_ε‖² ≤ 1`** at a minimiser: the regularisation weight times the squared norm of the
minimiser stays bounded, so `ε θ_ε → 0` with `ε`, with no arbitrage hypothesis. -/
theorem mul_norm_sq_le_one (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') :
    ε * ‖θ‖ ^ 2 ≤ 1 := by
  have h := integral_logistic_mul_inner_add_eq_zero hρ hmin θ
  rw [real_inner_self_eq_norm_sq] at h
  have hint := integrable_logistic_mul_inner hρ θ θ
  have : -1 ≤ ∫ x, logistic (inner ℝ θ x) * inner ℝ θ x ∂ρ := by
    calc (-1 : ℝ) = ∫ _ : F, (-1 : ℝ) ∂ρ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint fun x ↦ neg_one_le_logistic_mul _
  linarith

/-- **The gain of an escaping minimiser has bounded positive part**: `∫ ⟪θ_ε, x⟫⁺ ∂ρ ≤ 2`. -/
theorem integral_posPart_inner_le_two (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ} (hε : 0 ≤ ε)
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') :
    ∫ x, max (inner ℝ θ x) 0 ∂ρ ≤ 2 := by
  have h := integral_logistic_mul_inner_add_eq_zero hρ hmin θ
  rw [real_inner_self_eq_norm_sq] at h
  have hint := integrable_logistic_mul_inner hρ θ θ
  have hle : ∫ x, max (inner ℝ θ x) 0 ∂ρ ≤
      ∫ x, 2 * (logistic (inner ℝ θ x) * inner ℝ θ x + 1) ∂ρ :=
    integral_mono (integrable_posPart_inner ρ (fun x : F ↦ x) hρ θ)
      ((hint.add (integrable_const _)).const_mul 2) fun x ↦ max_le_two_mul_logistic_mul_add_one _
  rw [integral_const_mul, integral_add hint (integrable_const _)] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  nlinarith [mul_nonneg hε (sq_nonneg ‖θ‖)]

/-- **A minimiser is orthogonal to the redundant directions**: if `⟪u, x⟫ = 0` `ρ`-almost surely
then `⟪θ_ε, u⟫ = 0`, so `θ_ε` lies in the orthogonal complement of the gains kernel. -/
theorem inner_eq_zero_of_inner_ae_eq_zero (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    (hε : 0 < ε) {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ')
    {u : F} (hu : ∀ᵐ x ∂ρ, inner ℝ u x = (0 : ℝ)) : inner ℝ θ u = 0 := by
  have h := integral_logistic_mul_inner_add_eq_zero hρ hmin u
  have h0 : ∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hu] with x hx; simp [hx])
  rw [h0, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hε.ne'

end MathFinLib.OnePeriodVector
