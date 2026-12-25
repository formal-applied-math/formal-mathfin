/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# One weight for the delta of every Lipschitz payoff

A desk computes the delta of an option by simulation in the Black–Scholes model. For a call it can
differentiate the payoff on every path, or it can leave the payoff alone and multiply it by the
weight `B_T / (S₀ σ T)`. The library proves for the call that both estimators have the mean `Φ(d₁)`,
by one Gaussian integral for each of them. Why do they agree, and what does the desk do with another
payoff?

Integration by parts on Brownian paths answers both questions. The Malliavin derivative of the stock
price is `D_t S_T = σ S_T` for `t ≤ T`. So `σ T φ'(S_T) S_T` is the pairing of `D φ(S_T)` with the
constant function `1`, and its mean is the mean of `φ(S_T) B_T`. The weight does not depend on the
payoff `φ`.

* `integral_pathwiseDeltaPayoff_eq`: the two estimators of the call, `pathwiseDeltaPayoff` and
  `likelihoodRatioDeltaPayoff`, have the same mean. No Gaussian integral is computed.
* `hasDerivAt_straddle`: the delta of a straddle with the same weight. The payoff has a kink at the
  strike, and it is not differentiated.

## What the library supplies

* `hasMalliavinDeriv_gbmValue`: the Malliavin derivative of the stock price.
* `HasMalliavinDeriv.setIntegral_inner_eq_integral_posPart_mul`: integration by parts for a call
  payoff `(F - K)⁺`.
* `hasDerivAt_integral_discounted_pathAssets`: the delta of a Lipschitz payoff with the weight.

## What it does not supply

The payoff depends on the price at one date and is Lipschitz. A digital option is not covered: its
payoff jumps, and the chain rule used here is for Lipschitz functions. For one date the same weight
follows from integration by parts in one normal variable; the paths are used here, but not needed.
Only the means are compared. The variances of the two estimators, which decide which one to use, are
not treated.

## Source

E. Fournié, J.-M. Lasry, J. Lebuchoux, P.-L. Lions and N. Touzi, *Applications of Malliavin calculus
to Monte Carlo methods in finance* (1999), for weights of this kind. The contracts are illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.DeltaWeight

open MathFinLib MathFinLib.FilteredIto.CommonNoise
open MathFinLib.BlackScholes.AmericanPut.Stopping (bsTerminal_eq_gbmValue)
open MathFinLib.Contracts.BlackScholes (pathAssets)
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {S r σ K : ℝ}

/-- **The two delta estimators of a call have the same mean**, the pathwise one and the one with
the weight. The library computes both means (`pathwiseDeltaPayoff_mean`,
`likelihoodRatioDeltaPayoff_mean`); here the equality follows from integration by parts. -/
theorem integral_pathwiseDeltaPayoff_eq (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    ∫ ω, pathwiseDeltaPayoff S K r σ T (B T ω / √T) ∂μ
      = ∫ ω, likelihoodRatioDeltaPayoff S K r σ T (B T ω / √T) ∂μ := by
  have h := isBrownianFamily_natFiltration hB hBm
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hsq : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hT').ne'
  have hterm (ω : Ω) : bsTerminal S r σ T (B T ω / √T) = gbmValue S r σ T (B T ω) := by
    rw [bsTerminal_eq_gbmValue, mul_div_cancel₀ _ hsq]
  -- integration by parts for the payoff `(S_T - K)⁺` in the direction of the constant `1`
  have key := (hasMalliavinDeriv_gbmValue h S r σ le_rfl).setIntegral_inner_eq_integral_posPart_mul
    (isIsonormal_wienerIsometry h T) K (PiLp.single 2 () (timeIndicator T 0 T))
  simp only [real_inner_smul_left, inner_single_timeIndicator_self _ le_rfl] at key
  have hm : MeasurableSet {ω | K < gbmValue S r σ T (B T ω)} := by
    have := hBm T
    unfold gbmValue
    exact measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator hm] at key
  have e1 (ω : Ω) : pathwiseDeltaPayoff S K r σ T (B T ω / √T)
      = Real.exp (-r * T) / (S * σ * T) * {ω | K < gbmValue S r σ T (B T ω)}.indicator
        (fun ω ↦ σ * gbmValue S r σ T (B T ω) * T) ω := by
    rw [pathwiseDeltaPayoff, hterm]
    by_cases hω : K < gbmValue S r σ T (B T ω)
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hω), Set.indicator_of_mem (by exact hω), id]
      field_simp
    · rw [Set.indicator_of_notMem (by simpa using hω), Set.indicator_of_notMem (by simpa using hω)]
      simp
  have e2 : ∀ᵐ ω ∂μ, likelihoodRatioDeltaPayoff S K r σ T (B T ω / √T)
      = Real.exp (-r * T) / (S * σ * T) * (max (gbmValue S r σ T (B T ω) - K) 0 *
        wienerIsometry h T (PiLp.single 2 () (timeIndicator T 0 T)) ω) := by
    filter_upwards [wienerIsometry_single_timeIndicator_zero h () (le_refl T)] with ω h2
    have hcut := bsTerminal_gt_K_iff (r := r) hS hK hσ hT' (B T ω / √T)
    have hlog : bsLogReturn r σ T (B T ω / √T) - (r - σ ^ 2 / 2) * T = σ * B T ω := by
      rw [bsLogReturn]
      field_simp
      ring
    rw [likelihoodRatioDeltaPayoff, h2]
    rw [hterm] at hcut
    by_cases hω : K < gbmValue S r σ T (B T ω)
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 (hcut.1 hω)), hlog, hterm,
        max_eq_left (sub_nonneg.2 hω.le)]
      field_simp
    · rw [Set.indicator_of_notMem fun h3 ↦ hω (hcut.2 h3),
        max_eq_right (sub_nonpos.2 (not_lt.1 hω))]
      simp
  rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae e2, integral_const_mul,
    integral_const_mul, key]

/-- **The delta of a straddle**, a call and a put with the same strike: the mean of the discounted
payoff `|S_T - K|` times the weight. -/
theorem hasDerivAt_straddle (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hS : S ≠ 0) (hσ : σ ≠ 0) (hT : 0 < T) (K : ℝ) :
    HasDerivAt (fun s ↦ ∫ ω, Real.exp (-r * T) * |pathAssets s r σ B () T ω - K| ∂μ)
      (∫ ω, Real.exp (-r * T) * |pathAssets S r σ B () T ω - K| * (B T ω / (S * σ * T)) ∂μ) S :=
  hasDerivAt_integral_discounted_pathAssets (φ := fun x ↦ |x - K|) (c := 1) hB hBm hS hσ hT
    (.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_sub_sub_cancel_right x y K]
      exact abs_abs_sub_abs_le_abs_sub _ _)

end MathFinLib.Examples.DeltaWeight
