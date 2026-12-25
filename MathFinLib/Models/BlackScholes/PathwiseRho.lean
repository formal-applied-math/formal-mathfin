/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.PayoffFlow
public import MathFinLib.Models.BlackScholes.PriceGreeks
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Rho from the payoff

The Black–Scholes price of a Lipschitz payoff `f` is differentiable in the rate, and its
derivative is an expectation of the payoff and its slope:

`∂_r [e^{−rτ} 𝔼 f(S_T)] = e^{−rτ} τ 𝔼[f'(S_T) S_T − f(S_T)]`.

The rate moves the terminal price, `∂_r S_T = τ S_T`, which gives the first term, and the
discount, which gives the second. No formula for the price is used. A Lipschitz function is
differentiable almost everywhere (Mathlib's `LipschitzWith.ae_differentiableAt_real`), and the
terminal price does not charge the null set of the other points because `z ↦ S_T(z)` has a
differentiable inverse on `(0, ∞)`. The Lipschitz constant times `τ S_T`, at a larger
rate, dominates the difference quotients, so the derivative passes under the integral.

For the call the pathwise derivative has the value `K τ e^{−rτ} Φ(d₂)` of the closed form.
The delta of the same price is `hasDerivAt_discounted_integral_bsTerminal_S`
(`MalliavinDelta.lean`).

## Main results

* `ae_differentiableAt_bsTerminal`: a Lipschitz payoff is differentiable at almost every
  terminal price.
* `hasDerivAt_discounted_integral_bsTerminal_r`: the pathwise rho of a Lipschitz payoff.
* `pathwiseRho_call`: for the call it equals the closed-form rho of `hasDerivAt_bsCallPrice_r`.

## References

* [S. Burgos and M. B. Giles, *The computation of Greeks with multilevel Monte
  Carlo*][BurgosGiles2010], §1.2, for the chain rule under the integral for a Lipschitz payoff.
  The source also asks for a piecewise differentiable payoff; here Lipschitz is enough.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], Ch. 19, for the rho of the call

## Tags

Black–Scholes, rho, pathwise derivative, differentiation under the integral, Lipschitz payoff,
Greeks, MSC 91G20, MSC 91G60, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {f : ℝ → ℝ} {L : ℝ≥0} {S K r σ τ : ℝ}

/-- The terminal price moves with the rate at speed `τ S_T`. -/
private lemma hasDerivAt_bsTerminal_r (S r σ τ z : ℝ) :
    HasDerivAt (fun r' ↦ bsTerminal S r' σ τ z) (τ * bsTerminal S r σ τ z) r := by
  have h := ((((hasDerivAt_id' r).sub_const (σ ^ 2 / 2)).mul_const τ).add_const
    (σ * √τ * z)).exp.const_mul S
  exact h.congr_deriv (by rw [bsTerminal]; ring)

/-- **A Lipschitz payoff is differentiable at almost every terminal price.** The samples whose
terminal price is a point of non-differentiability are the image of a null set under the
differentiable inverse `x ↦ (log (x / S) − (r − σ²/2)τ) / (σ√τ)` of the terminal price. -/
lemma ae_differentiableAt_bsTerminal (hf : LipschitzWith L f) (hS : 0 < S) (hσ : 0 < σ)
    (hτ : 0 < τ) (r : ℝ) :
    ∀ᵐ z ∂gaussianReal 0 1, DifferentiableAt ℝ f (bsTerminal S r σ τ z) := by
  refine (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le ?_
  let g (x : ℝ) := (Real.log (x / S) - (r - σ ^ 2 / 2) * τ) / (σ * √τ)
  have hg : DifferentiableOn ℝ g ({x | ¬DifferentiableAt ℝ f x} ∩ Ioi 0) := fun x hx ↦
    (((((differentiableAt_id.div_const S).log (div_pos hx.2 hS).ne').sub_const _).div_const
      _)).differentiableWithinAt
  refine measure_mono_null (t := g '' ({x | ¬DifferentiableAt ℝ f x} ∩ Ioi 0))
    (fun z hz ↦ ⟨bsTerminal S r σ τ z, ⟨hz, ?_⟩, ?_⟩)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg
      (measure_mono_null inter_subset_left hf.ae_differentiableAt_real))
  · exact mul_pos hS (Real.exp_pos _)
  · have : σ * √τ ≠ 0 := (mul_pos hσ (Real.sqrt_pos.2 hτ)).ne'
    simp only [g, bsTerminal, mul_div_cancel_left₀ _ hS.ne', Real.log_exp]
    field_simp
    ring

/-- **Rho from the payoff.** For a Lipschitz payoff `f`, the discounted expected payoff is
differentiable in the rate, with derivative `e^{−rτ} τ 𝔼[f'(S_T) S_T − f(S_T)]`: the first term
is the move of the terminal price, the second the move of the discount. -/
theorem hasDerivAt_discounted_integral_bsTerminal_r (hf : LipschitzWith L f)
    (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun r ↦ Real.exp (-r * τ) * ∫ z, f (bsTerminal S r σ τ z) ∂gaussianReal 0 1)
      (Real.exp (-r * τ) * τ * ∫ z, (deriv f (bsTerminal S r σ τ z) * bsTerminal S r σ τ z
        - f (bsTerminal S r σ τ z)) ∂gaussianReal 0 1) r := by
  have hmeas (r : ℝ) : Measurable (bsTerminal S r σ τ) := by unfold bsTerminal; fun_prop
  have hpos (r z : ℝ) : 0 < bsTerminal S r σ τ z := mul_pos hS (Real.exp_pos _)
  have hint : Integrable (fun z ↦ f (bsTerminal S r σ τ z)) (gaussianReal 0 1) := by
    refine (((integrable_bsTerminal_gaussianReal S r σ τ).norm.const_mul (L : ℝ)).add
      (integrable_const ‖f 0‖)).mono' (hf.continuous.measurable.comp (hmeas r)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    have := hf.dist_le_mul (bsTerminal S r σ τ z) 0
    rw [dist_eq_norm, dist_zero_right] at this
    exact (norm_le_norm_sub_add _ (f 0)).trans (by simpa using this)
  have hlip (z : ℝ) : LipschitzOnWith (Real.nnabs (L * (τ * bsTerminal S (r + 1) σ τ z)))
      (fun r' ↦ f (bsTerminal S r' σ τ z)) (Metric.ball r 1) := by
    have hu : LipschitzOnWith (Real.nnabs (τ * bsTerminal S (r + 1) σ τ z))
        (fun r' ↦ bsTerminal S r' σ τ z) (Metric.ball r 1) := by
      refine (convex_ball r 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x _ ↦ (hasDerivAt_bsTerminal_r S x σ τ z).hasDerivWithinAt) fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_nnabs,
        abs_of_pos (mul_pos hτ (hpos _ _)), abs_of_pos (mul_pos hτ (hpos _ _))]
      have hx' : x ≤ r + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        linarith [(abs_lt.1 hx).2]
      unfold bsTerminal
      gcongr
    simpa [map_mul, Function.comp_def] using hf.comp_lipschitzOnWith hu
  obtain ⟨hint', hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun r' z ↦ f (bsTerminal S r' σ τ z))
    (F' := fun z ↦ deriv f (bsTerminal S r σ τ z) * (τ * bsTerminal S r σ τ z))
    (Metric.ball_mem_nhds r one_pos)
    (.of_forall fun r' ↦ (hf.continuous.measurable.comp (hmeas r')).aestronglyMeasurable) hint
    (((measurable_deriv f).comp (hmeas r)).mul
      ((hmeas r).const_mul τ)).aestronglyMeasurable
    (.of_forall hlip)
    (((integrable_bsTerminal_gaussianReal S (r + 1) σ τ).const_mul τ).const_mul (L : ℝ))
    ((ae_differentiableAt_bsTerminal hf hS hσ hτ r).mono fun z hz ↦
      hz.hasDerivAt.comp r (hasDerivAt_bsTerminal_r S r σ τ z))
  have hdisc : HasDerivAt (fun r' : ℝ ↦ Real.exp (-r' * τ)) (Real.exp (-r * τ) * (-1 * τ)) r :=
    ((hasDerivAt_id' r).neg.mul_const τ).exp
  refine (hdisc.mul hderiv).congr_deriv ?_
  have hsplit : ∫ z, (deriv f (bsTerminal S r σ τ z) * bsTerminal S r σ τ z
        - f (bsTerminal S r σ τ z)) ∂gaussianReal 0 1
      = τ⁻¹ * (∫ z, deriv f (bsTerminal S r σ τ z) * (τ * bsTerminal S r σ τ z)
          ∂gaussianReal 0 1) - ∫ z, f (bsTerminal S r σ τ z) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul, ← integral_sub (hint'.const_mul _) hint]
    congr with z
    field_simp
  rw [hsplit]
  field_simp
  ring

/-- **The pathwise rho of the call is the closed-form rho** `K τ e^{−rτ} Φ(d₂)`
(`hasDerivAt_bsCallPrice_r`): both are the derivative of the call price in the rate. -/
theorem pathwiseRho_call (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    Real.exp (-r * τ) * τ * ∫ z, (deriv (fun x ↦ max (x - K) 0) (bsTerminal S r σ τ z)
        * bsTerminal S r σ τ z - max (bsTerminal S r σ τ z - K) 0) ∂gaussianReal 0 1
      = K * τ * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ) := by
  have hf : LipschitzWith 1 fun x : ℝ ↦ max (x - K) 0 :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by simp).max_const 0
  refine (hasDerivAt_discounted_integral_bsTerminal_r hf hS hσ hτ).unique
    ((hasDerivAt_bsCallPrice_r hK hσ hτ hS r).congr_of_eventuallyEq (.of_forall fun r' ↦ ?_))
  simp only [bsCallPrice_eq_formula hS hK hσ hτ, bsCallFormula_eq_exp_mul_integral hS hK hσ hτ,
    neg_mul]

end MathFinLib
