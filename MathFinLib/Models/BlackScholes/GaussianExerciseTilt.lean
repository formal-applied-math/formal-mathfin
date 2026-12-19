/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise

/-!
# Exercise probability under a Gaussian exponential tilt

Take independent standard normals `Z`, `Z'`. Tilting their joint law by the normalized exponential
of `σ₂√T(ρZ + √(1−ρ²)Z')` changes the mean of the first coordinate by `σ₂ρ√T`.
The weighted Black–Scholes exercise probability is `Φ(bsd2 + σ₂ρ√T)`.

The weight is a static density on two Gaussian coordinates. In a T-forward interpretation it
would have to come from a normalized stochastic discount factor. The bond maturing at `T` pays
one at `T`.

## Main definitions

* `gaussianExerciseWeight`: the normalized exponential weight for the two Gaussian drivers.
* `bsd2GaussianTilt`: the Black–Scholes exercise threshold shifted by `σ₂ρ√T`.

## Main results

* `gaussianExerciseWeight_integral`: the weight integrates to one under the stated law.
* `gaussianTilt_exercise_probability`: the weighted exercise indicator integrates to the
  standard normal CDF at the shifted threshold.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 6 §6.2
* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §3.4 for correlated factors
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 14 for Brownian drivers

## Tags

Gaussian exponential tilt, exercise probability, static Esscher transform, correlated drivers,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open FilteredIto.CommonNoise
open scoped NNReal

/-- The normalized exponential tilt of the rotated Gaussian driver at time `T`. -/
noncomputable def gaussianExerciseWeight (σ₂ ρ T z z' : ℝ) : ℝ :=
  Real.exp (-(σ₂ ^ 2 * T / 2) + σ₂ * ρ * Real.sqrt T * z
    + σ₂ * orthogonalWeight ρ * Real.sqrt T * z')

/-- The argument of the standard normal CDF after the Gaussian tilt. -/
noncomputable def bsd2GaussianTilt (S_0 K r σ σ₂ ρ T : ℝ) : ℝ :=
  bsd2 S_0 K r σ T + σ₂ * ρ * Real.sqrt T

/-- The normalizing exponent equals half the squared length of the two loadings. -/
private lemma gaussianExercise_loadings_sq (σ₂ ρ T : ℝ) (hT : 0 ≤ T) (hρ : ρ ^ 2 ≤ 1) :
    (σ₂ * ρ * Real.sqrt T) ^ 2 + (σ₂ * orthogonalWeight ρ * Real.sqrt T) ^ 2 = σ₂ ^ 2 * T := by
  calc
    _ = σ₂ ^ 2 * (ρ ^ 2 + orthogonalWeight ρ ^ 2) * T := by
      simp only [mul_pow, Real.sq_sqrt hT]
      ring
    _ = _ := by rw [sq_add_orthogonalWeight_sq ((sq_le_one_iff_abs_le_one ρ).1 hρ), mul_one]

/-- The **tilted tail integral over an independent standard pair**: the weight
`exp(c + aZ + bZ')` on the half-line `Z > cut` integrates to
`e^{c + (a²+b²)/2}·Φ(a − cut)`. The inner integral against `Z'` is the full
exponential moment (`integral_exp_mul_stdNormal`), the outer one the
completing-the-square tail (`integral_exp_mul_gaussianPDFReal_Ioi`), and the two
split by the independence of `Z` and `Z'`. This is the one Gaussian computation
of the file. -/
private lemma integral_indicator_tilt_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z Z' : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (hZ' : HasLaw Z' (gaussianReal 0 1) μ)
    (hindep : IndepFun Z Z' μ) (c a b cut : ℝ) :
    ∫ ω, (Set.Ioi cut).indicator (fun z ↦ Real.exp (c + a * z + b * Z' ω)) (Z ω) ∂μ
      = Real.exp (c + (a ^ 2 + b ^ 2) / 2) * Phi (a - cut) := by
  have hsplit : (fun ω ↦ (Set.Ioi cut).indicator (fun z ↦ Real.exp (c + a * z + b * Z' ω)) (Z ω))
      = fun ω ↦ Real.exp c *
          ((Set.Ioi cut).indicator (fun z ↦ Real.exp (a * z)) (Z ω) * Real.exp (b * Z' ω)) := by
    funext ω
    by_cases h : Z ω ∈ Set.Ioi cut
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← Real.exp_add, ← Real.exp_add,
        add_assoc]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul, mul_zero]
  have hind : (fun ω ↦ (Set.Ioi cut).indicator (fun z ↦ Real.exp (a * z)) (Z ω)) ⟂ᵢ[μ]
      fun ω ↦ Real.exp (b * Z' ω) :=
    hindep.comp
      (φ := fun z : ℝ ↦ (Set.Ioi cut).indicator (fun z' ↦ Real.exp (a * z')) z)
      (ψ := fun z : ℝ ↦ Real.exp (b * z))
      (((measurable_id.const_mul a).exp).indicator measurableSet_Ioi)
      ((measurable_id.const_mul b).exp)
  have hXaes : AEStronglyMeasurable
      (fun ω ↦ (Set.Ioi cut).indicator (fun z ↦ Real.exp (a * z)) (Z ω)) μ :=
    (((measurable_id.const_mul a).exp).indicator
      measurableSet_Ioi).comp_aemeasurable hZ.aemeasurable |>.aestronglyMeasurable
  have hYaes : AEStronglyMeasurable (fun ω ↦ Real.exp (b * Z' ω)) μ :=
    ((measurable_id.const_mul b).exp).comp_aemeasurable hZ'.aemeasurable
      |>.aestronglyMeasurable
  have hint₁ : ∫ ω, (Set.Ioi cut).indicator (fun z ↦ Real.exp (a * z)) (Z ω) ∂μ
      = Real.exp (a ^ 2 / 2) * Phi (a - cut) := by
    have hindmeas : AEStronglyMeasurable
        (fun z ↦ (Set.Ioi cut).indicator (fun z' ↦ Real.exp (a * z')) z) (gaussianReal 0 1) :=
      (((measurable_id.const_mul a).exp).indicator
        measurableSet_Ioi).aestronglyMeasurable
    rw [show (fun ω ↦ (Set.Ioi cut).indicator (fun z ↦ Real.exp (a * z)) (Z ω))
          = (fun z ↦ (Set.Ioi cut).indicator (fun z' ↦ Real.exp (a * z')) z) ∘ Z from rfl,
      hZ.integral_comp hindmeas,
      integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    rw [show (fun z ↦ gaussianPDFReal 0 1 z •
          (Set.Ioi cut).indicator (fun z' ↦ Real.exp (a * z')) z)
        = (Set.Ioi cut).indicator
            (fun z ↦ gaussianPDFReal 0 1 z * Real.exp (a * z)) from
      funext fun z ↦ by
        by_cases h : z ∈ Set.Ioi cut
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]]
    rw [integral_indicator measurableSet_Ioi]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun z _ ↦
      show gaussianPDFReal 0 1 z * Real.exp (a * z)
        = Real.exp (a * z) * gaussianPDFReal 0 1 z from mul_comm _ _)]
    rw [integral_exp_mul_gaussianPDFReal_Ioi]
  have hprod : ∫ ω, (Set.Ioi cut).indicator (fun z ↦ Real.exp (a * z)) (Z ω)
        * Real.exp (b * Z' ω) ∂μ
      = (∫ ω, (Set.Ioi cut).indicator (fun z ↦ Real.exp (a * z)) (Z ω) ∂μ)
        * (∫ ω, Real.exp (b * Z' ω) ∂μ) :=
    hind.integral_mul_eq_mul_integral hXaes hYaes
  rw [hsplit, integral_const_mul, hprod, hint₁, integral_exp_mul_stdNormal hZ' b,
    Real.exp_add c ((a ^ 2 + b ^ 2) / 2),
    show (a ^ 2 + b ^ 2) / 2 = a ^ 2 / 2 + b ^ 2 / 2 from by ring,
    show Real.exp c * (Real.exp (a ^ 2 / 2) * Phi (a - cut) * Real.exp (b ^ 2 / 2))
      = Real.exp c * (Real.exp (a ^ 2 / 2) * Real.exp (b ^ 2 / 2) * Phi (a - cut)) from by ring,
    ← Real.exp_add (a ^ 2 / 2) (b ^ 2 / 2)]
  ring

/-- The normalized exponential weight has integral one under the independent Gaussian pair. -/
theorem gaussianExerciseWeight_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z Z' : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (hZ' : HasLaw Z' (gaussianReal 0 1) μ)
    (hZm : Measurable Z) (hZ'm : Measurable Z') (hindep : IndepFun Z Z' μ)
    (σ₂ ρ T : ℝ) (hT : 0 ≤ T) (hρ : ρ ^ 2 ≤ 1) :
    ∫ ω, gaussianExerciseWeight σ₂ ρ T (Z ω) (Z' ω) ∂μ = 1 := by
  have hnorm := gaussianExercise_loadings_sq σ₂ ρ T hT hρ
  have hex : -(σ₂ ^ 2 * T / 2) + (σ₂ * ρ * Real.sqrt T) ^ 2 / 2
      + (σ₂ * orthogonalWeight ρ * Real.sqrt T) ^ 2 / 2 = 0 := by linarith
  simp only [gaussianExerciseWeight]
  rw [integral_exp_affine_indep hZ hZ' hZm hZ'm hindep
    (-(σ₂ ^ 2 * T / 2)) (σ₂ * ρ * Real.sqrt T)
    (σ₂ * orthogonalWeight ρ * Real.sqrt T), hex, Real.exp_zero]

/-- An exponential tilt of the Gaussian exercise indicator adds `σ₂ρ√T` to `bsd2`. -/
theorem gaussianTilt_exercise_probability
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {Z Z' : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (hZ' : HasLaw Z' (gaussianReal 0 1) μ)
    (hindep : IndepFun Z Z' μ)
    (S_0 K r σ σ₂ ρ T : ℝ) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hρ : ρ ^ 2 ≤ 1) :
    ∫ ω, Set.indicator {ν : Ω | bsTerminal S_0 r σ T (Z ν) > K}
        (fun ν ↦ gaussianExerciseWeight σ₂ ρ T (Z ν) (Z' ν)) ω ∂μ
      = Phi (bsd2GaussianTilt S_0 K r σ σ₂ ρ T) := by
  have hregion : ∀ ω : Ω, Set.indicator {ν : Ω | bsTerminal S_0 r σ T (Z ν) > K}
        (fun ν : Ω ↦ gaussianExerciseWeight σ₂ ρ T (Z ν) (Z' ν)) ω
      = (Set.Ioi (-bsd2 S_0 K r σ T)).indicator
          (fun z ↦ gaussianExerciseWeight σ₂ ρ T z (Z' ω)) (Z ω) := by
    intro ω
    by_cases h : bsTerminal S_0 r σ T (Z ω) > K
    · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem (Set.mem_Ioi.mpr ((bsTerminal_gt_K_iff hS_0 hK hσ hT (Z ω)).mp h))]
    · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem
        (fun hz : Z ω ∈ Set.Ioi (-bsd2 S_0 K r σ T) ↦
          h ((bsTerminal_gt_K_iff hS_0 hK hσ hT (Z ω)).mpr (Set.mem_Ioi.mp hz)))]
  simp_rw [hregion, gaussianExerciseWeight]
  have hnorm := gaussianExercise_loadings_sq σ₂ ρ T hT.le hρ
  have hex : -(σ₂ ^ 2 * T / 2) + ((σ₂ * ρ * Real.sqrt T) ^ 2
      + (σ₂ * orthogonalWeight ρ * Real.sqrt T) ^ 2) / 2 = 0 := by linarith
  rw [integral_indicator_tilt_indep hZ hZ' hindep (-(σ₂ ^ 2 * T / 2))
    (σ₂ * ρ * Real.sqrt T) (σ₂ * orthogonalWeight ρ * Real.sqrt T)
    (-bsd2 S_0 K r σ T), hex, Real.exp_zero, one_mul]
  congr 1
  rw [bsd2GaussianTilt]
  ring

end MathFinLib
