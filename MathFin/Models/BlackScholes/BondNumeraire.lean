/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.Call
public import MathFin.Probability.Brownian.BrownianMartingale

/-!
# The T-forward exercise probability under a lognormal bond numeraire

Under the two-driver Gaussian model behind the Black formula with a lognormal bond,
the exercise event `{S_T > K}` has a probability under each numeraire, and the two
probabilities are the two Φ of the formula. The stock-numeraire half is
`stockNumeraire_exercise_probability` (`Φ(d₁)`; the lognormal bond does not enter
it). This file proves the bond-numeraire half: with the T-maturity discount bond's
terminal value lognormal with volatility `σ₂`, driven by
`ρ Z + √(1−ρ²) Z'` against the stock's driver `Z` (`Z`, `Z'` independent standard
normals, `ρ² ≤ 1`), the `e^{−rT}·B_T`-weighted integral of the exercise indicator
is `Φ(d₂)`, where

  `d₂ = (log(S₀/K) + (r + σσ₂ρ − σ²/2)T)/(σ√T) = bsd2 + σ₂ρ√T`,

so `d₁` and `d₂` carry the stock's volatility `σ` alone; the bond volatility `σ₂`
and the correlation `ρ` enter only through the covariance drift `σσ₂ρ` in `d₂`
(Bagaria, Example 6.3, eq. (6.14)–(6.16): the drift shifts are the covariations of
the stock driver with the two numeraires, `−σ dt` for the stock numeraire and
`−σ₂ρ dt` for the T-forward numeraire). At `σ₂ = 0` the bond is the money-market
account, the weight is `1`, and the statement is the ordinary risk-neutral exercise
probability (`riskNeutralProb_S_T_gt_K`) — the specialization the derivation
reduces to.

Scope: the two exercise probabilities are stated separately. The printed assembly
`V₀ = S₀Φ(d₁) − KB(0,T)Φ(d₂)` is not proved here: with the deterministic discount
factor `e^{−rT}` the T-forward measure coincides with the pricing measure, the
shift `σσ₂ρ` vanishes from the discount factor, and the assembly is the ordinary
Black–Scholes formula `bs_call_formula`; the shifted `d₂` prices the option under
a genuinely stochastic discount factor, which this file does not build.

## Main definitions

* `bsBondTerminal`: the terminal value `B_T = exp((r − σ₂²/2)T + σ₂√T(ρz + √(1−ρ²)z'))`
  of the lognormal bond, as a function of the two standard-normal samples.
* `bsd2Bond`: the T-forward `d₂`, `bsd2 + σ₂ρ√T`.

## Main results

* `bsBondTerminal_mean_one`: `𝔼[e^{−rT}·B_T] = 1` — the bond's drift under the
  money measure is the short rate, and `e^{−rT}·B_T` is a probability density.
* `bondNumeraire_exercise_probability`: the `e^{−rT}·B_T`-weighted exercise
  integral equals `Φ(d₂)`, the exercise probability under the numeraire measure
  with that density.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 6
  §6.2, Example 6.3, eq. (6.14)–(6.16) — the printed form of `d₁`, `d₂` and the
  two drift shifts, verified against the chapter PDF.
* [J. C. Hull, *Options, Futures, and Other Derivatives*, 11th ed.][Hull], ch. 14
  (correlated Wiener processes; the slide deck's text run carries no printed
  formulas — the printed forms above are taken from Bagaria).

## Tags

bond numeraire, T-forward measure, exercise probability, change of numeraire,
lognormal bond, correlated drivers, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-- The **terminal value of the lognormal bond**: `B_T = exp((r − σ₂²/2)T +
σ₂√T(ρz + √(1−ρ²)z'))`, as a function of the stock's standard-normal sample `z`
and the independent sample `z'` carrying the orthogonal share of the bond's
driver. The drift is `r` under the pricing measure: the bond worth `e^{−rT}` today
satisfies `𝔼[e^{−rT}·B_T] = 1` (`bsBondTerminal_mean_one`). -/
noncomputable def bsBondTerminal (r σ₂ ρ T z z' : ℝ) : ℝ :=
  Real.exp ((r - σ₂ ^ 2 / 2) * T + σ₂ * Real.sqrt T * (ρ * z + Real.sqrt (1 - ρ ^ 2) * z'))

/-- The **T-forward `d₂`**: the Black `d₂` shifted by the covariance drift
`σ₂ρ√T`, i.e. `(log(S₀/K) + (r + σσ₂ρ − σ²/2)T)/(σ√T)` — the argument of `Φ` in
the bond-numeraire exercise probability. It carries the stock's volatility `σ`
alone. -/
noncomputable def bsd2Bond (S_0 K r σ σ₂ ρ T : ℝ) : ℝ :=
  bsd2 S_0 K r σ T + σ₂ * ρ * Real.sqrt T

/-- The two loading squares of the bond's driver sum to the bond variance: with
`ρ² ≤ 1`, `(σ₂ρ√T)² + (σ₂√(1−ρ²)√T)² = σ₂²T` — the normalization that makes the
exponential tilt a probability density. -/
private lemma loading_sq {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {T : ℝ} (hT : 0 ≤ T) (σ₂ : ℝ) :
    (σ₂ * ρ * Real.sqrt T) ^ 2 + (σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T) ^ 2
      = σ₂ ^ 2 * T := by
  simp only [mul_pow, Real.sq_sqrt hT,
    Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ ^ 2)]
  ring

/-- The **tilted tail integral over an independent standard pair**: the weight
`exp(c + aZ + bZ')` on the half-line `Z > cut` integrates to
`e^{c + (a²+b²)/2}·Φ(a − cut)`. The inner integral against `Z'` is the full
exponential moment (`integral_exp_mul_stdNormal`), the outer one the
completing-the-square tail (`integral_exp_mul_gaussianPDFReal_Ioi`), and the two
split by the independence of `Z` and `Z'`. This is the one Gaussian computation
of the file. -/
private lemma integral_indicator_tilt_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z Z' : Ω → ℝ}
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

/-- **The lognormal bond's drift is the short rate**: `𝔼[e^{−rT}·B_T] = 1`, for
every real bond volatility `σ₂` — the exponential tilt `e^{−rT}·B_T` is a
probability density (`integral_exp_affine_indep` and `loading_sq`). -/
theorem bsBondTerminal_mean_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z Z' : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (hZ' : HasLaw Z' (gaussianReal 0 1) μ)
    (hZm : Measurable Z) (hZ'm : Measurable Z') (hindep : IndepFun Z Z' μ)
    (r σ₂ ρ T : ℝ) (hT : 0 < T) (hρ : ρ ^ 2 ≤ 1) :
    ∫ ω, Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T (Z ω) (Z' ω) ∂μ = 1 := by
  have hpt : (fun ω ↦ Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T (Z ω) (Z' ω))
      = fun ω ↦ Real.exp (-(σ₂ ^ 2 * T / 2) + σ₂ * ρ * Real.sqrt T * Z ω
          + σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T * Z' ω) := by
    funext ω
    have hexp : Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T (Z ω) (Z' ω)
        = Real.exp (-r * T + (r - σ₂ ^ 2 / 2) * T
            + σ₂ * Real.sqrt T * (ρ * Z ω + Real.sqrt (1 - ρ ^ 2) * Z' ω)) := by
      rw [bsBondTerminal, ← Real.exp_add, ← add_assoc]
    rw [hexp]
    rw [show -r * T + (r - σ₂ ^ 2 / 2) * T + σ₂ * Real.sqrt T * (ρ * Z ω
            + Real.sqrt (1 - ρ ^ 2) * Z' ω)
        = -(σ₂ ^ 2 * T / 2) + σ₂ * ρ * Real.sqrt T * Z ω
          + σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T * Z' ω from by ring]
  have hex : -(σ₂ ^ 2 * T / 2) + (σ₂ * ρ * Real.sqrt T) ^ 2 / 2
      + (σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T) ^ 2 / 2 = 0 := by
    have h2 : (σ₂ * ρ * Real.sqrt T) ^ 2 / 2
        + (σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T) ^ 2 / 2 = σ₂ ^ 2 * T / 2 := by
      rw [← add_div, loading_sq hρ hT.le σ₂]
    linarith
  rw [hpt, integral_exp_affine_indep hZ hZ' hZm hZ'm hindep
    (-(σ₂ ^ 2 * T / 2)) (σ₂ * ρ * Real.sqrt T)
    (σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T), hex, Real.exp_zero]

/-- **The T-forward exercise probability under the lognormal bond numeraire**:
the `e^{−rT}·B_T`-weighted integral of the exercise indicator equals `Φ(d₂)` with
`d₂ = bsd2Bond`, the shift `σ₂ρ√T` over the ordinary `d₂`. The weight is the
density of the numeraire measure of the lognormal bond (mean one,
`bsBondTerminal_mean_one`); the shift is the covariation of the stock's driver
with the bond's log-value. At `σ₂ = 0` the weight is `1` and the statement is the
ordinary risk-neutral exercise probability. The stock's volatility `σ` is the only
volatility in `d₂`: `σ₂` and `ρ` enter through the covariance drift alone
(Bagaria, Example 6.3, eq. (6.14)–(6.16)). -/
theorem bondNumeraire_exercise_probability
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z Z' : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (hZ' : HasLaw Z' (gaussianReal 0 1) μ)
    (hindep : IndepFun Z Z' μ)
    (S_0 K r σ σ₂ ρ T : ℝ) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hρ : ρ ^ 2 ≤ 1) :
    ∫ ω, Set.indicator {ν : Ω | bsTerminal S_0 r σ T (Z ν) > K}
        (fun ν : Ω ↦ Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T (Z ν) (Z' ν)) ω ∂μ
      = Phi (bsd2Bond S_0 K r σ σ₂ ρ T) := by
  have hpt : ∀ (ω : Ω) (z : ℝ), Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T z (Z' ω)
      = Real.exp (-(σ₂ ^ 2 * T / 2) + σ₂ * ρ * Real.sqrt T * z
          + σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T * Z' ω) := by
    intro ω z
    have hexp : Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T z (Z' ω)
        = Real.exp (-r * T + (r - σ₂ ^ 2 / 2) * T
            + σ₂ * Real.sqrt T * (ρ * z + Real.sqrt (1 - ρ ^ 2) * Z' ω)) := by
      rw [bsBondTerminal, ← Real.exp_add, ← add_assoc]
    rw [hexp]
    rw [show -r * T + (r - σ₂ ^ 2 / 2) * T + σ₂ * Real.sqrt T * (ρ * z
            + Real.sqrt (1 - ρ ^ 2) * Z' ω)
        = -(σ₂ ^ 2 * T / 2) + σ₂ * ρ * Real.sqrt T * z
          + σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T * Z' ω from by ring]
  have hregion : ∀ ω : Ω, Set.indicator {ν : Ω | bsTerminal S_0 r σ T (Z ν) > K}
        (fun ν : Ω ↦ Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T (Z ν) (Z' ν)) ω
      = (Set.Ioi (-bsd2 S_0 K r σ T)).indicator
          (fun z ↦ Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T z (Z' ω)) (Z ω) := by
    intro ω
    by_cases h : bsTerminal S_0 r σ T (Z ω) > K
    · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem (Set.mem_Ioi.mpr ((bsTerminal_gt_K_iff hS_0 hK hσ hT (Z ω)).mp h))]
    · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem
        (fun hz : Z ω ∈ Set.Ioi (-bsd2 S_0 K r σ T) ↦
          h ((bsTerminal_gt_K_iff hS_0 hK hσ hT (Z ω)).mpr (Set.mem_Ioi.mp hz)))]
  rw [show (fun ω ↦ Set.indicator {ν : Ω | bsTerminal S_0 r σ T (Z ν) > K}
        (fun ν : Ω ↦ Real.exp (-r * T) * bsBondTerminal r σ₂ ρ T (Z ν) (Z' ν)) ω)
      = fun ω ↦ (Set.Ioi (-bsd2 S_0 K r σ T)).indicator
          (fun z ↦ Real.exp (-(σ₂ ^ 2 * T / 2) + σ₂ * ρ * Real.sqrt T * z
            + σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T * Z' ω)) (Z ω) from
    funext fun ω ↦ by
      rw [hregion ω]
      by_cases h : Z ω ∈ Set.Ioi (-bsd2 S_0 K r σ T)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hpt ω]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]]
  rw [integral_indicator_tilt_indep hZ hZ' hindep (-(σ₂ ^ 2 * T / 2))
    (σ₂ * ρ * Real.sqrt T) (σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T)
    (-bsd2 S_0 K r σ T)]
  rw [show ((σ₂ * ρ * Real.sqrt T) ^ 2
        + (σ₂ * Real.sqrt (1 - ρ ^ 2) * Real.sqrt T) ^ 2) / 2 = σ₂ ^ 2 * T / 2 from
    by rw [← loading_sq hρ hT.le σ₂]]
  rw [show (-(σ₂ ^ 2 * T / 2) + σ₂ ^ 2 * T / 2) = 0 from by ring, Real.exp_zero, one_mul]
  congr 1
  rw [bsd2Bond]
  ring

end MathFin
