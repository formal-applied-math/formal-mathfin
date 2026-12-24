/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.OUHermite
public import MathFinLib.Models.Rates.VasicekSDEGaussian

/-!
# The OU Hermite modes decay at their eigenvalues under the Vasicek law

`Probability/Brownian/SDE/OUSpectral.lean` proves, as polynomial algebra, that the scaled Hermite
polynomials `q_n(x) = He_n(x/s)` are eigenfunctions of the OU generator
`L p = −κx·p' + (σ²/2)·p''` at the stationary scale `2κs² = σ²`, with eigenvalue `−nκ`
(`ouGen_scaledHermite`); no process appears there. The semigroup statement that the eigenvalue
predicts is `𝔼[q_n(X_T)] = e^{−nκT}·q_n(x₀)` for the OU process `X` started at `x₀`.

This file checks that statement against the library's OU process: the centred Vasicek short rate
`X_T = r_T − θ`, with `r_T` in the Wiener representation whose Gaussian law
`N(vasicekSDEMean, vasicekSDEVariance)` is derived in `vasicekShortRate_hasLaw_gaussian`
(`Models/Rates/VasicekSDEGaussian.lean`), started at `x₀ = r₀ − θ`. For every degree `n`, the
expectation of `q_n(r_T − θ)` is `e^{−nκT}·q_n(r₀ − θ)`. The variance `s²(1 − e^{−2κT})` supplies
exactly the stationary scaling in `integral_hermiteReal_affine`. This argument uses
the transition law directly. It does not identify the domain of the infinitesimal generator.

## Main results

* `integral_scaledHermite_vasicekShortRate` — `𝔼[q_n(r_T − θ)] = e^{−nκT}·q_n(r₀ − θ)` for
  every `n`, `κ > 0`, `s ≠ 0`, `2κs² = σ²`.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], §4.4
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]

## Tags

Ornstein–Uhlenbeck, Hermite polynomials, Vasicek model, generator eigenfunctions, mean reversion,
MSC 91G30, MSC 60J60, JEL E43
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Polynomial OUSpectral
open scoped NNReal
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The diffusion part `σ ∫₀ᵀ e^{−κ(T−u)} dB_u` of the Vasicek short rate has law
`N(0, vasicekSDEVariance σ κ T)`: `vasicekShortRate_hasLaw_gaussian` shifted by its mean. -/
private theorem vasicekNoise_hasLaw (hB : IsPreBrownianReal B μ) (σ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (T : ℝ≥0) :
    HasLaw (fun ω ↦ σ * wienerIntegralLp B hB T (vasicekKernelLp κ hκ.le T) ω)
      (gaussianReal 0 (vasicekSDEVariance σ κ T).toNNReal) μ := by
  have h := gaussianReal_sub_const (vasicekShortRate_hasLaw_gaussian hB 0 0 σ hκ T)
    (vasicekSDEMean 0 0 κ T)
  rw [sub_self] at h
  convert h using 1
  funext ω
  ring

/-- **The OU Hermite modes decay at their eigenvalues under the Vasicek law**. For the
Vasicek short rate `r_T` started at `r₀`, in its Wiener representation, and the stationary scale
`s` (`2κs² = σ²`, `s ≠ 0`), the scaled Hermite mode `q_n(x) = He_n(x/s)` of the centred rate
satisfies `𝔼[q_n(r_T − θ)] = e^{−nκT}·q_n(r₀ − θ)` for every `n`: the semigroup form of the
eigenidentity `ouGen κ σ q_n = −nκ·q_n` (`ouGen_scaledHermite`). -/
theorem integral_scaledHermite_vasicekShortRate (hB : IsPreBrownianReal B μ) (r₀ θ σ : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) {s : ℝ} (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (n : ℕ) :
    ∫ ω, (scaledHermite s n).eval
        (vasicekSDEMean r₀ θ κ T + σ * wienerIntegralLp B hB T (vasicekKernelLp κ hκ.le T) ω - θ)
        ∂μ
      = Real.exp (-(n * κ * T)) * (scaledHermite s n).eval (r₀ - θ) := by
  have hcomp := (vasicekNoise_hasLaw hB σ hκ T).integral_comp
    (f := fun x ↦ (scaledHermite s n).eval (vasicekSDEMean r₀ θ κ T - θ + x))
    (by fun_prop : Continuous fun x : ℝ ↦
      (scaledHermite s n).eval (vasicekSDEMean r₀ θ κ T - θ + x)).aestronglyMeasurable
  simp only [Function.comp_def] at hcomp
  simp only [add_sub_right_comm _ _ θ]
  rw [hcomp]
  have hc : vasicekSDEMean r₀ θ κ T - θ = (r₀ - θ) * Real.exp (-(κ * T)) := by
    unfold vasicekSDEMean
    ring
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hV : ((vasicekSDEVariance σ κ T).toNNReal : ℝ) = s ^ 2 * (1 - Real.exp (-(2 * κ * T))) := by
    rw [Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ hκ T.coe_nonneg), vasicekSDEVariance, ← h]
    field_simp
  have hE : Real.exp (-(2 * κ * T)) = Real.exp (-(κ * T)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE] at hV
  have hv : ((vasicekSDEVariance σ κ T).toNNReal : ℝ) * (s⁻¹) ^ 2 =
      1 - Real.exp (-(κ * T)) ^ 2 := by
    rw [hV]
    field_simp
  have he : Real.exp (-(n * κ * T)) = Real.exp (-(κ * T)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [scaledHermite_eval, hc, he]
  have harg : ∀ x : ℝ, ((r₀ - θ) * Real.exp (-(κ * T)) + x) / s =
      Real.exp (-(κ * T)) * ((r₀ - θ) / s) + s⁻¹ * x := fun x ↦ by ring
  simp_rw [harg]
  exact integral_hermiteReal_affine _ _ _ _ hv n

end MathFinLib
