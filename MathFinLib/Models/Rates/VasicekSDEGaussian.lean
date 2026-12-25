/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Rates.VasicekSDE
public import MathFinLib.Probability.Brownian.Wiener.OUKernel

/-!
# Vasicek terminal distribution of the Ornstein–Uhlenbeck solution (Itô→pricing bridge)

`Models/Rates/VasicekSDE.lean` *posited* the terminal law of the Vasicek short
rate `r_t ~ N(mean, var)` as closed-form `def`s, in the `BSCallHyp` style.

This file **derives** that law for the short rate in its Wiener representation. The Vasicek
SDE `dr_t = κ(θ − r_t)dt + σ dB_t` has the solution (`isScalarSDESolution_gaussRatePath` and
`shortRate_ae_eq_gaussRatePath`, in `Models/Rates/GaussianShortRateSDE.lean`)

  `r_t = r₀ e^{−κt} + θ(1 − e^{−κt}) + σ ∫₀ᵗ e^{−κ(t−s)} dB_s`,

whose stochastic term is the Wiener integral of the **deterministic** integrand
`e^{−κ(t−s)}`. By `wienerIntegralLp_hasLaw_gaussian`
(`Probability/Brownian/Wiener/WienerIntegralGaussian.lean`) that integral is Gaussian, centred,
with variance its `L²`-norm `∫₀ᵗ e^{−2κ(t−s)} ds = (1 − e^{−2κt})/(2κ)` — exactly
`vasicekSDEVariance σ κ t / σ²`. The affine map `x ↦ mean + σ x` then sends the
law to `gaussianReal (vasicekSDEMean) (vasicekSDEVariance)`.

This is the **first consumer of the deterministic-integrand Itô tower in the
FixedIncome layer** — the analytic Wiener/Itô machinery becomes load-bearing in
a pricing module, closing the two-tower gap for the Vasicek short rate.

## Main definitions

* `vasicekDiffusionTerm`: the Vasicek diffusion term `σ ∫₀ᵀ e^{−κ(T−s)} dB_s`.

## Main results

* `ouKernelLp_integral_sq`: the kernel's `L²`-element square integral is the
  unit-volatility short-rate variance, `∫₀ᵀ (e^{−κ(T−s)})² ds = vasicekSDEVariance 1 κ T`.
* `norm_ouKernelLp_sq`: the same fact as the `L²`-norm square of the kernel element.
* `vasicekShortRate_hasLaw_gaussian`: the genuine terminal short rate
  `mean + σ ∫₀ᵀ e^{−κ(T−s)} dB_s` has law `N(vasicekSDEMean, vasicekSDEVariance)`.

## References

* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]

## Tags

Vasicek model, Ornstein–Uhlenbeck, Wiener integral, Gaussian law, short rate,
Itô integral of deterministic integrand, MSC 60H10, MSC 91G30, MSC 60G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### The variance of the short rate is the `L²`-norm of the kernel -/

/-- `∫₀ᵀ (e^{−κ(T−s)})² ds = vasicekSDEVariance 1 κ T` for the `L²` element of the kernel. -/
theorem ouKernelLp_integral_sq {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) :
    ∫ u in Set.Ioc (0 : ℝ) (T : ℝ), (ouKernelLp κ hκ.le T u) ^ 2
      = vasicekSDEVariance 1 κ T := by
  rw [vasicekSDEVariance, one_pow, one_mul, ← ouKernel_integral_sq κ hκ.ne' T]
  exact (ouKernel_memLp κ hκ.le T).integral_sq_toLp

/-- The `L²`-norm square of the Vasicek kernel element is the unit-volatility short-rate
variance: `‖e^{−κ(T−·)}‖²₂ = vasicekSDEVariance 1 κ T`, the variance the kernel's Wiener
integral carries. -/
theorem norm_ouKernelLp_sq {κ : ℝ} (hκ : 0 < κ) (t : ℝ≥0) :
    ‖(ouKernelLp κ hκ.le t : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) ((t : ℝ)))))‖ ^ 2
      = vasicekSDEVariance 1 κ (t : ℝ) :=
  lp_two_norm_sq _ ▸ ouKernelLp_integral_sq hκ t

/-! ### The genuine terminal short rate and its derived Gaussian law -/

/-- The genuine Vasicek diffusion term `σ ∫₀ᵀ e^{−κ(T−s)} dB_s`. -/
noncomputable def vasicekDiffusionTerm (hB : IsPreBrownianReal B μ) (κ σ : ℝ)
    (hκ : 0 ≤ κ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  σ * (wienerIntegralLp B hB T (ouKernelLp κ hκ T) ω)

/-- **Vasicek terminal law, derived.** The short rate in its Wiener representation
`r_T = vasicekSDEMean + σ ∫₀ᵀ e^{−κ(T−s)} dB_s` (the solution of the Vasicek SDE:
`isScalarSDESolution_gaussRatePath`, in `GaussianShortRateSDE.lean`) has the
Gaussian law `N(vasicekSDEMean, vasicekSDEVariance)` — the closed form `VasicekSDE.lean`
posited is now a theorem. -/
theorem vasicekShortRate_hasLaw_gaussian (hB : IsPreBrownianReal B μ)
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) :
    HasLaw (fun ω ↦ vasicekSDEMean r₀ θ κ (T : ℝ)
        + σ * (wienerIntegralLp B hB T (ouKernelLp κ hκ.le T) ω))
      (gaussianReal (vasicekSDEMean r₀ θ κ (T : ℝ)) (vasicekSDEVariance σ κ (T : ℝ)).toNNReal)
          μ := by
  -- The Wiener integral of the kernel is Gaussian, centred, variance = ∫ kernel².
  have hW := wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB T (ouKernelLp κ hκ.le T)
    ((ouKernel_memLp κ hκ.le T).integral_sq_toLp.trans
      (ouKernel_integral_sq κ hκ.ne' T))
  -- Scale by σ then shift by the mean; the affine map sends N(0, ∫kernel²) to N(mean, σ²·∫kernel²).
  have hkernel_nonneg : (0 : ℝ) ≤ (1 - Real.exp (-(2 * κ * (T : ℝ)))) / (2 * κ) := by
    simpa [vasicekSDEVariance] using vasicekSDEVariance_nonneg 1 hκ (NNReal.coe_nonneg T)
  have hvar_nonneg : (0 : ℝ) ≤ vasicekSDEVariance σ κ (T : ℝ) :=
    vasicekSDEVariance_nonneg σ hκ (NNReal.coe_nonneg T)
  have hShift := gaussianReal_const_add (gaussianReal_const_mul hW σ)
    (vasicekSDEMean r₀ θ κ (T : ℝ))
  convert hShift using 2
  · ring
  · refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ hvar_nonneg, NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal _ hkernel_nonneg]
    unfold vasicekSDEVariance
    ring

end MathFinLib
