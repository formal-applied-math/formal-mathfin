/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Probability.Brownian.Malliavin.BrownianDerivative
public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Malliavin derivative of the Black–Scholes stock: one delta weight for every Lipschitz payoff

The stock price `S_t = S₀ e^{(r − σ²/2)t + σB_t}` is a functional of the Brownian path up to `t`,
and its Malliavin derivative is `D_s S_t = σ S_t` for `s ≤ t`. For a Lipschitz payoff `φ` the chain
rule gives `D_s φ(S_T) = φ'(S_T) σ S_T`, and the pairing with the constant function `1` is
integration by parts: `σT 𝔼[φ'(S_T) S_T] = 𝔼[φ(S_T) B_T]`.

So the delta of the payoff is a mean of the payoff itself,
`∂_{S₀} 𝔼[e^{−rT} φ(S_T)] = 𝔼[e^{−rT} φ(S_T) B_T / (S₀σT)]`. The weight `B_T / (S₀σT)` does not
depend on `φ`. For the call it is the weight in the likelihood-ratio estimator
`likelihoodRatioDeltaPayoff`. The derivative of the price is taken under the integral. That needs
`φ` to be differentiable at almost every value of `S_T`, which holds because the law of `S_T` has a
density: the derivative of `S_T` does not vanish. `ae_differentiableAt_bsTerminal`
(`PathwiseRho.lean`) has the same almost-everywhere differentiability for `S, σ > 0`, from the
inverse of the terminal price.

The payoff depends on the price at one date. For such a payoff, integration by parts in one normal
variable would give the same weight. A payoff that jumps, such as a digital, is not Lipschitz and is
not covered.

## Main results

* `hasMalliavinDeriv_gbmValue`: the Malliavin derivative of the stock price at a date `t ≤ T`.
* `integral_deriv_mul_pathAssets`: `σT 𝔼[φ'(S_T) S_T] = 𝔼[φ(S_T) B_T]` for a Lipschitz payoff `φ`.
* `map_pathAssets_absolutelyContinuous`: the law of `S_T` has a density.
* `hasDerivAt_integral_discounted_pathAssets`: the delta of a Lipschitz payoff as the mean of the
  discounted payoff times the weight.
* `hasDerivAt_discounted_integral_bsTerminal_S`: the same delta for the price written as an integral
  over the standard normal law, the form of the rho in `PathwiseRho.lean`.

## References

* [E. Fournié, J.-M. Lasry, J. Lebuchoux, P.-L. Lions and N. Touzi, *Applications of Malliavin
  calculus to Monte Carlo methods in finance*][FournieLasryLebuchouxLionsTouzi1999], for weights
  of this kind; the article was not read

## Tags

Black–Scholes, geometric Brownian motion, Malliavin derivative, delta, Malliavin weight,
likelihood ratio, Greeks, Lipschitz payoff, MSC 60H07, MSC 91G20, MSC 91G60, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open FilteredIto.CommonNoise
open Contracts.BlackScholes (pathAssets pathAssets_eq_gbmValue pathAssets_eq_bsTerminal)
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {S r σ : ℝ} {φ : ℝ → ℝ} {c : ℝ≥0}

/-- **The Malliavin derivative of the stock price** `S_t = S e^{(r − σ²/2)t + σB_t}` at a date
`t ≤ T`: `D_s S_t = σ S_t` for `s ≤ t`, and `0` for `s > t`. The path `pathAssets S r σ B () t` is
the same function (`pathAssets_eq_gbmValue`). -/
theorem hasMalliavinDeriv_gbmValue (h : IsBrownianFamily (fun _ : Unit ↦ B) ℱ Q) (S r σ : ℝ)
    {t : ℝ≥0} (ht : t ≤ T) :
    HasMalliavinDeriv (wienerIsometry h T) (fun ω ↦ gbmValue S r σ t (B t ω))
      fun ω ↦ (σ * gbmValue S r σ t (B t ω)) • PiLp.single 2 () (timeIndicator T 0 t) := by
  have h1 := (hasMalliavinDeriv_exp (isIsonormal_wienerIsometry h T)
    (σ • PiLp.single 2 () (timeIndicator T 0 t))).const_smul (S * Real.exp ((r - σ ^ 2 / 2) * t))
  have h2 : ∀ᵐ ω ∂Q, (S * Real.exp ((r - σ ^ 2 / 2) * t)) *
      Real.exp (wienerIsometry h T (σ • PiLp.single 2 () (timeIndicator T 0 t)) ω)
        = gbmValue S r σ t (B t ω) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul σ (wienerIsometry h T (PiLp.single 2 () (timeIndicator T 0 t))),
      wienerIsometry_single_timeIndicator_zero h () ht] with ω h3 h4
    rw [h3, Pi.smul_apply, h4, gbmValue, Real.exp_add, smul_eq_mul, mul_assoc]
  refine h1.congr h2 (h2.mono fun ω hω ↦ ?_)
  dsimp only
  rw [Pi.smul_apply, smul_smul, smul_smul, ← hω]
  congr 1
  ring

/-- **Integration by parts for a payoff**: `σ T 𝔼[φ'(S_T) S_T] = 𝔼[φ(S_T) B_T]` for every Lipschitz
function `φ`. The derivative of the payoff is on the left side only. -/
theorem integral_deriv_mul_pathAssets (hB : IsPreBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    (hφ : LipschitzWith c φ) (S r σ : ℝ) (T : ℝ≥0) :
    σ * T * ∫ ω, deriv φ (pathAssets S r σ B () T ω) * pathAssets S r σ B () T ω ∂Q
      = ∫ ω, φ (pathAssets S r σ B () T ω) * B T ω ∂Q := by
  have h := isBrownianFamily_natFiltration hB hBm
  have hW := isIsonormal_wienerIsometry h T
  have h1 := ((hasMalliavinDeriv_gbmValue h S r σ le_rfl).comp_lipschitz hW hφ).integral_inner_eq hW
    (PiLp.single 2 () (timeIndicator T 0 T))
  simp only [real_inner_smul_left, inner_single_timeIndicator_self _ le_rfl] at h1
  simp only [pathAssets_eq_gbmValue]
  rw [← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (h1.trans (integral_congr_ae ?_))
  · ring
  · filter_upwards [wienerIsometry_single_timeIndicator_zero h () le_rfl] with ω h2
    rw [h2]

/-- **The law of the terminal price has a density**, because its Malliavin derivative does not
vanish. -/
theorem map_pathAssets_absolutelyContinuous (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hS : S ≠ 0) (hσ : σ ≠ 0) (hT : 0 < T) :
    Q.map (pathAssets S r σ B () T) ≪ volume := by
  have h := isBrownianFamily_natFiltration hB hBm
  refine (hasMalliavinDeriv_gbmValue h S r σ le_rfl).map_absolutelyContinuous
    (isIsonormal_wienerIsometry h T) (ae_of_all _ fun ω ↦ smul_ne_zero ?_ fun h0 ↦ ?_)
  · exact mul_ne_zero hσ (mul_ne_zero hS (Real.exp_pos _).ne')
  · have := inner_single_timeIndicator_self () (le_refl T)
    rw [h0, inner_zero_left] at this
    exact hT.ne' (by exact_mod_cast this.symm)

/-- **The delta of a Lipschitz payoff without its derivative.** The price `𝔼[e^{−rT} φ(S_T)]` of a
Lipschitz payoff `φ` is differentiable in the spot `S`, and the delta is
`𝔼[e^{−rT} φ(S_T) B_T / (S σ T)]`. The weight `B_T / (S σ T)` is the same for every `φ`. -/
theorem hasDerivAt_integral_discounted_pathAssets (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hS : S ≠ 0) (hσ : σ ≠ 0) (hT : 0 < T) (hφ : LipschitzWith c φ) :
    HasDerivAt (fun s ↦ ∫ ω, Real.exp (-r * T) * φ (pathAssets s r σ B () T ω) ∂Q)
      (∫ ω, Real.exp (-r * T) * φ (pathAssets S r σ B () T ω) * (B T ω / (S * σ * T)) ∂Q) S := by
  -- the final price for the spot `1`
  let A (ω : Ω) : ℝ := pathAssets 1 r σ B () T ω
  have hA (s : ℝ) (ω : Ω) : pathAssets s r σ B () T ω = s * A ω := by simp [A, pathAssets]
  have hAm : Measurable A := by
    have := hBm T
    unfold A pathAssets
    fun_prop
  have h := isBrownianFamily_natFiltration hB hBm
  have hAi : Integrable A Q :=
    (hasMalliavinDeriv_gbmValue h 1 r σ (le_refl T)).memLp.integrable one_le_two
  have hi (s : ℝ) : Integrable (fun ω ↦ φ (s * A ω)) Q := by
    have h1 : Integrable (fun ω ↦ φ (pathAssets s r σ B () T ω)) Q :=
      ((hasMalliavinDeriv_gbmValue h s r σ (le_refl T)).comp_lipschitz
        (isIsonormal_wienerIsometry h T) hφ).memLp.integrable one_le_two
    simpa only [hA] using h1
  have hd : ∀ᵐ ω ∂Q, DifferentiableAt ℝ φ (S * A ω) := by
    have h1 := (map_pathAssets_absolutelyContinuous (r := r) hB hBm hS hσ hT).ae_le
      hφ.ae_differentiableAt_real
    have h2 := ae_of_ae_map (by simp only [funext (hA S)]; exact (hAm.const_mul S).aemeasurable) h1
    simpa only [hA] using h2
  have key := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := Q) (x₀ := S) (s := Set.univ)
    (F := fun s ω ↦ φ (s * A ω)) (F' := fun ω ↦ deriv φ (S * A ω) * A ω)
    (bound := fun ω ↦ c * A ω) Filter.univ_mem (.of_forall fun s ↦ (hi s).aestronglyMeasurable)
    (hi S) (((measurable_deriv φ).comp (hAm.const_mul S)).mul hAm).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ .of_dist_le_mul fun x _ y _ ↦ ?_) (hAi.const_mul _)
    (hd.mono fun ω hω ↦ ?_)).2
  · have h3 := key.const_mul (Real.exp (-r * T))
    simp only [hA, integral_const_mul, mul_assoc] at h3 ⊢
    refine h3.congr_deriv ?_
    have h4 := integral_deriv_mul_pathAssets hB hBm hφ S r σ T
    simp only [hA] at h4
    have h5 : ∫ ω, deriv φ (S * A ω) * (S * A ω) ∂Q = S * ∫ ω, deriv φ (S * A ω) * A ω ∂Q := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have h6 : ∫ ω, φ (S * A ω) * (B T ω / (S * (σ * T))) ∂Q
        = (∫ ω, φ (S * A ω) * B T ω ∂Q) / (S * (σ * T)) := by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [h6, ← h4, h5]
    field_simp
  · have h7 : 0 < A ω := by simp only [A, pathAssets]; positivity
    refine (hφ.dist_le_mul _ _).trans_eq ?_
    have h8 : |c * A ω| = c * A ω := abs_of_nonneg (mul_nonneg c.2 h7.le)
    rw [Real.coe_nnabs, h8, Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos h7]
    ring
  · exact hω.hasDerivAt.comp S (by simpa using (hasDerivAt_id S).mul_const (A ω))

/-- **The delta from the payoff, over the standard normal law**:
`∂_S [e^{−rτ} ∫ φ(S_τ(z)) dγ(z)] = e^{−rτ} ∫ φ(S_τ(z)) z / (S σ √τ) dγ(z)` for a Lipschitz payoff
`φ`, where `S_τ(z)` is `bsTerminal S r σ τ z`. It is
`hasDerivAt_integral_discounted_pathAssets` for the constructed Brownian motion. -/
theorem hasDerivAt_discounted_integral_bsTerminal_S (hφ : LipschitzWith c φ) (hS : S ≠ 0)
    (hσ : σ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ Real.exp (-r * τ) * ∫ z, φ (bsTerminal s r σ τ z) ∂gaussianReal 0 1)
      (Real.exp (-r * τ) * ∫ z, φ (bsTerminal S r σ τ z) * (z / (S * σ * Real.sqrt τ))
        ∂gaussianReal 0 1) S := by
  obtain ⟨T, rfl⟩ : ∃ T : ℝ≥0, (T : ℝ) = τ := ⟨⟨τ, hτ.le⟩, rfl⟩
  have hT : 0 < T := by exact_mod_cast hτ
  have hB := isBrownianReal_brownian.toIsPreBrownianReal
  have hZ : HasLaw (fun ω ↦ brownian T ω / Real.sqrt T) (gaussianReal 0 1) gaussianLimit := by
    simpa using scaled_isPreBrownian_eval_law brownian hB hτ
  have hI (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ ω, g (brownian T ω / Real.sqrt T) ∂gaussianLimit = ∫ z, g z ∂gaussianReal 0 1 :=
    hZ.integral_comp hg.aestronglyMeasurable
  have hP (s : ℝ) (ω : ℝ≥0 → ℝ) : pathAssets s r σ brownian () T ω
      = bsTerminal s r σ T (brownian T ω / Real.sqrt T) :=
    pathAssets_eq_bsTerminal brownian hτ s r σ ω
  have hm (s : ℝ) : Measurable fun z ↦ φ (bsTerminal s r σ T z) :=
    hφ.continuous.measurable.comp (by unfold bsTerminal; fun_prop)
  refine ((hasDerivAt_integral_discounted_pathAssets (r := r) hB measurable_brownian hS hσ hT
    hφ).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [← hI _ (hm s), ← integral_const_mul]
    simp only [hP]
  · have h1 : Real.sqrt T * (S * σ * Real.sqrt T) = S * σ * T := by
      rw [mul_left_comm, Real.mul_self_sqrt T.coe_nonneg]
    rw [← hI (fun z ↦ φ (bsTerminal S r σ T z) * (z / (S * σ * Real.sqrt T)))
      ((hm S).mul (measurable_id.div_const _)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [hP]
    rw [mul_assoc, div_div, h1]

end MathFinLib
