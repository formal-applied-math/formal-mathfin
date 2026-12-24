/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Gaussian.BivariateGaussian
public import Mathlib.Tactic.Positivity.Basic  -- shake: keep (positivity extensions)
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring.RingNF

/-!
# Black-Litterman one-dimensional Bayesian update

The Gaussian model starts with a prior `μ ~ N(π, τΣ)` and views `Q = P μ + ε` with
independent noise `ε ~ N(0, Ω)`. For one asset and one direct view we identify the
conditional mean by Gaussian regression. We take the scalar posterior variance formula
as given and verify its precision form.

  `posterior_mean = (s1sq π + s0sq Q) / (s0sq + s1sq)`,
  `posterior_var  = s0sq s1sq / (s0sq + s1sq)`,

where `s0sq` is the prior variance and `s1sq` is the variance of the view's observation
noise. The scalar results verify the equivalence of these formulas to additive precision
and precision weighting.

## Main definitions

* `posteriorMean1d`: the one-dimensional Black-Litterman posterior mean
  `(s1sq·π + s0sq·Q) / (s0sq + s1sq)`.
* `posteriorVariance1d`: the posterior variance `s0sq·s1sq / (s0sq + s1sq)`.

## Main results

* `condExp_eq_posteriorMean1d`: conditioning on the sum of the prior and the centered
  noise gives the scalar posterior mean for a jointly Gaussian uncorrelated pair.
* `blackLitterman_mean_eq_precision_weighted`: for positive variances, equivalence of the
  precision-weighted form with the symmetric form.
* `blackLitterman_var_eq_inv_sum_precision`: for positive variances, equivalence with the
  inverse-sum-of-precisions form.

## References

* [Black and Litterman, *Global portfolio optimization*][BlackLitterman1992]

## Tags

Black-Litterman model, Bayesian update, posterior mean, investor views, precision weighting,
Gaussian conjugate, MSC 91G10, MSC 62F10, JEL G11
-/

@[expose] public section

namespace MathFinLib

/-- One-dimensional Black-Litterman posterior mean. -/
noncomputable def posteriorMean1d (π Q s0sq s1sq : ℝ) : ℝ :=
  (s1sq * π + s0sq * Q) / (s0sq + s1sq)

/-- One-dimensional Black-Litterman posterior variance. -/
noncomputable def posteriorVariance1d (s0sq s1sq : ℝ) : ℝ :=
  s0sq * s1sq / (s0sq + s1sq)

/-- **Posterior variance is the inverse sum of precisions**: equivalence
`s0sqs1sq/(s0sq+s1sq) = 1/(1/s0sq + 1/s1sq)`, i.e. precision is additive. -/
theorem blackLitterman_var_eq_inv_sum_precision
    (s0sq s1sq : ℝ) (h₀ : 0 < s0sq) (h₁ : 0 < s1sq) :
    posteriorVariance1d s0sq s1sq = 1 / (1 / s0sq + 1 / s1sq) := by
  unfold posteriorVariance1d
  have h₀_ne : s0sq ≠ 0 := h₀.ne'
  have h₁_ne : s1sq ≠ 0 := h₁.ne'
  field_simp
  ring

/-- **Posterior mean is precision-weighted**: the symmetric formula is the posterior
variance times the sum of the prior and view means weighted by their precisions. The
posterior variance is the inverse of the sum of the precisions. -/
theorem blackLitterman_mean_eq_precision_weighted
    (π Q s0sq s1sq : ℝ) (h₀ : 0 < s0sq) (h₁ : 0 < s1sq) :
    posteriorMean1d π Q s0sq s1sq =
      (π / s0sq + Q / s1sq) / (1 / s0sq + 1 / s1sq) := by
  calc
    posteriorMean1d π Q s0sq s1sq = posteriorVariance1d s0sq s1sq * (π / s0sq + Q / s1sq) := by
      unfold posteriorMean1d posteriorVariance1d
      field_simp [h₀.ne', h₁.ne', (add_pos h₀ h₁).ne']
    _ = _ := by
      rw [blackLitterman_var_eq_inv_sum_precision s0sq s1sq h₀ h₁]
      simp [div_eq_mul_inv, mul_comm]

/-- The posterior mean is an affine combination of the prior and the view, with
weight `s0sq / (s0sq + s1sq)` on the view. For nonnegative variance inputs the
weights form a convex combination. The identity only needs a nonzero sum. -/
theorem blackLitterman_mean_convex_combination
    (π Q s0sq s1sq : ℝ) (h_sum : s0sq + s1sq ≠ 0) :
    posteriorMean1d π Q s0sq s1sq =
      (1 - s0sq / (s0sq + s1sq)) * π + (s0sq / (s0sq + s1sq)) * Q := by
  unfold posteriorMean1d
  field_simp
  ring

open MeasureTheory ProbabilityTheory

/-- **A single noisy view.** If the prior and centered view noise are jointly Gaussian
and uncorrelated, the conditional mean of the prior given their sum is the scalar
Black–Litterman update. Both variances are positive. -/
theorem condExp_eq_posteriorMean1d {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X ε : Ω → ℝ}
    (h : HasGaussianLaw (fun ω ↦ (X ω, ε ω)) P) (hX : Measurable X) (hε : Measurable ε)
    (hm : P[ε] = 0) (hc : cov[X, ε; P] = 0) (hx : 0 < Var[X; P]) (he : 0 < Var[ε; P]) :
    P[X | MeasurableSpace.comap (X + ε) inferInstance] =ᵐ[P]
      fun ω ↦ posteriorMean1d P[X] (X ω + ε ω) Var[X; P] Var[ε; P] := by
  let s := √Var[X; P]
  let t := √(Var[X; P] + Var[ε; P])
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have ht : 0 < t := Real.sqrt_pos.2 (add_pos hx he)
  have ht2 : t ^ 2 = Var[X; P] + Var[ε; P] := Real.sq_sqrt (add_pos hx he).le
  have hst : s ^ 2 = Var[X; P] := Real.sq_sqrt hx.le
  have hxy : BivariateGaussianHyp P X (X + ε) P[X] P[X] s t (s / t) := by
    refine ⟨hs, ht, hX, hX.add hε, ?_, ?_, ?_, ?_, ?_⟩
    · let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
      let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
      simpa [fst, snd, Pi.add_def] using h.map_fun (fst.prod (fst + snd))
    · rfl
    · rw [integral_add' h.fst.integrable h.snd.integrable, hm, add_zero]
    · rw [variance_add h.fst.memLp_two h.snd.memLp_two, hc, ht2, mul_zero, add_zero]
    · rw [covariance_add_right h.fst.memLp_two h.fst.memLp_two h.snd.memLp_two,
        hc, add_zero, covariance_self h.fst.aemeasurable, ← hst]
      field_simp
  have hβ : s / t * s / t = Var[X; P] / (Var[X; P] + Var[ε; P]) := by
    rw [← ht2, ← hst]
    field_simp
  filter_upwards [hxy.conditional_expectation_formula] with ω hω
  rw [hω, hβ, Pi.add_apply, posteriorMean1d]
  field_simp
  ring

end MathFinLib
