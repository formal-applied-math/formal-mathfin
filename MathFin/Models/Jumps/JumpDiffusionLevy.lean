/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.Jumps.JumpDiffusionProcess
public import MathFin.Probability.Jumps.CompoundPoissonLaw
public import MathFin.Probability.Jumps.CompoundPoissonMoments

/-!
# The jump-diffusion increment law as a Gaussian convolved with a compound-Poisson law

The log-return of a jump-diffusion over a period `τ` is a drift, a Gaussian part and a
compound-Poisson part, independent of each other. Its law is therefore the convolution of the two
laws (`jumpDiffusionIncrementLaw_eq_conv`):

  `jumpDiffusionIncrementLaw b σ Λ ν τ = N(bτ, σ²τ) ∗ compoundPoissonMeasure (Λτ) ν`.

Its characteristic function is `exp(τψ(t))` with the Lévy–Khintchine exponent
`ψ(t) = ibt − σ²t²/2 + Λ(φ_ν(t) − 1)` (`charFun_jumpDiffusionIncrementLaw`), so the laws over
different periods form a convolution semigroup,
`jumpDiffusionIncrementLaw … s ∗ jumpDiffusionIncrementLaw … t
= jumpDiffusionIncrementLaw … (s + t)` (`jumpDiffusionIncrementLaw_conv`): Mathlib's
`gaussianReal_conv_gaussianReal` for the diffusion and `compoundPoissonMeasure_conv` for the jumps.
This is the consistency a process with independent
increments of these laws needs.

## Main definitions

* `jumpDiffusionCharExponent b σ Λ ν t`: the exponent `ψ(t) = ibt − σ²t²/2 + Λ(φ_ν(t) − 1)`.

The mean needs only `𝔼|J| < ∞`: `𝔼[Y] = (b + Λ𝔼[J])τ` by Wald's identity
(`integral_id_jumpDiffusionIncrementLaw_of_integrable`), so `X_t − (b + Λ𝔼[J])t` is a martingale of
a jump-diffusion process (`JumpDiffusionProcess.martingale_sub_mean`): the compensated log-price,
and with `b = σ = 0` the compensated claims process of the Cramér–Lundberg model.

## Main results

* `jumpDiffusionIncrementLaw_eq_conv`: the increment law is `N(bτ, σ²τ) ∗ compoundPoissonMeasure
  (Λτ) ν`.
* `charFun_jumpDiffusionIncrementLaw`: its characteristic function is `exp(τψ(t))`.
* `jumpDiffusionIncrementLaw_conv`: the semigroup property over `s` and `t`.
* `integral_id_jumpDiffusionIncrementLaw_of_integrable`: the mean `(b + Λ𝔼[J])τ` of the increment
  law from `𝔼|J| < ∞`.
* `JumpDiffusionProcess.martingale_sub_mean`: `X_t − (b + Λ𝔼[J])t` is an `𝓕`-martingale.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004], Ch. 3-4
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump-diffusion, convolution semigroup, Lévy-Khintchine, characteristic function, compound Poisson,
MSC 60G51, MSC 60E07
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- **The Lévy–Khintchine exponent** `ψ(t) = ibt − σ²t²/2 + Λ(φ_ν(t) − 1)` of a jump-diffusion with
drift `b`, volatility `σ`, jump rate `Λ` and jump law `ν`, where `φ_ν` is the characteristic
function of `ν`. -/
noncomputable def jumpDiffusionCharExponent (b σ : ℝ) (Λ : ℝ≥0) (ν : Measure ℝ) (t : ℝ) : ℂ :=
  b * t * Complex.I - σ ^ 2 * t ^ 2 / 2 + Λ * (charFun ν t - 1)

variable (b σ : ℝ) (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The diffusion part of the log-return, `bτ + σ√τ·Z` with `Z ∼ N(0, 1)`, has law
`N(bτ, σ²τ)`. -/
lemma map_diffusionLogReturn (τ : ℝ≥0) :
    (gaussianReal 0 1).map (fun z ↦ b * τ + σ * Real.sqrt τ * z)
      = gaussianReal (b * τ) ((σ ^ 2).toNNReal * τ) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (σ * Real.sqrt τ)
  have h2 := gaussianReal_map_const_add (μ := (σ * Real.sqrt τ) * 0)
    (v := .mk ((σ * Real.sqrt τ) ^ 2) (sq_nonneg _) * 1) (b * τ)
  have hf : (fun z : ℝ ↦ b * τ + σ * Real.sqrt τ * z)
      = (fun x ↦ b * τ + x) ∘ (fun z ↦ σ * Real.sqrt τ * z) := rfl
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), h, h2]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt τ.coe_nonneg, mul_comm, Real.coe_toNNReal _ (sq_nonneg σ)]

/-- **The increment law is a Gaussian convolved with a compound-Poisson law**:
`jumpDiffusionIncrementLaw b σ Λ ν τ = N(bτ, σ²τ) ∗ compoundPoissonMeasure (Λτ) ν`. The log-return
`bτ + σ√τ·ω₁ + ∑_{i<ω₂} ω₃ᵢ` is the sum of the diffusion part and the jump part, which are
independent under the canonical model. -/
theorem jumpDiffusionIncrementLaw_eq_conv (τ : ℝ≥0) :
    jumpDiffusionIncrementLaw b σ Λ ν τ
      = gaussianReal (b * τ) ((σ ^ 2).toNNReal * τ) ∗ compoundPoissonMeasure (Λ * τ) ν := by
  rw [← map_diffusionLogReturn b σ τ, Measure.conv, compoundPoissonMeasure,
    Measure.map_prod_map _ _ (by fun_prop : Measurable fun z : ℝ ↦ b * τ + σ * Real.sqrt τ * z)
      measurable_sum_range_prod,
    Measure.map_map (by fun_prop) (((by fun_prop : Measurable fun z : ℝ ↦
      b * τ + σ * Real.sqrt τ * z).prodMap measurable_sum_range_prod)),
    jumpDiffusionIncrementLaw, jumpDiffusionMeasure]
  rfl

/-- **The characteristic function of the jump-diffusion increment law** is `exp(τψ(t))`, with `ψ`
the Lévy–Khintchine exponent `jumpDiffusionCharExponent`: the Gaussian factor
`exp(i t bτ − σ²τt²/2)` times the compound-Poisson factor `exp(Λτ(φ_ν(t) − 1))`
(`charFun_compoundPoissonMeasure`). -/
theorem charFun_jumpDiffusionIncrementLaw (τ : ℝ≥0) (t : ℝ) :
    charFun (jumpDiffusionIncrementLaw b σ Λ ν τ) t
      = Complex.exp (τ * jumpDiffusionCharExponent b σ Λ ν t) := by
  rw [jumpDiffusionIncrementLaw_eq_conv, charFun_conv, charFun_gaussianReal,
    charFun_compoundPoissonMeasure, ← Complex.exp_add, jumpDiffusionCharExponent]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  push_cast
  ring

/-- **The jump-diffusion increment laws form a convolution semigroup**: over consecutive periods
`s` and `t` the log-returns' laws convolve to the law over `s + t`. The characteristic functions
`exp(sψ)·exp(tψ) = exp((s + t)ψ)` multiply, and a law is determined by its characteristic function
(Mathlib's `gaussianReal_conv_gaussianReal` and `compoundPoissonMeasure_conv` for the two
parts). -/
theorem jumpDiffusionIncrementLaw_conv (s t : ℝ≥0) :
    jumpDiffusionIncrementLaw b σ Λ ν s ∗ jumpDiffusionIncrementLaw b σ Λ ν t
      = jumpDiffusionIncrementLaw b σ Λ ν (s + t) := by
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_conv, charFun_jumpDiffusionIncrementLaw, charFun_jumpDiffusionIncrementLaw,
    charFun_jumpDiffusionIncrementLaw, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- At time `0` the increment law is the point mass at `0`: `bτ + σ√τ·Z + ∑ = 0` for `τ = 0`. -/
theorem jumpDiffusionIncrementLaw_time_zero :
    jumpDiffusionIncrementLaw b σ Λ ν 0 = Measure.dirac 0 := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_jumpDiffusionIncrementLaw]
  simp

/-- The log-return is integrable on the canonical model when the jump law is. -/
lemma integrable_jumpDiffusionLogReturn (hν : Integrable id ν) (τ : ℝ≥0) :
    Integrable (jumpDiffusionLogReturn b σ τ) (jumpDiffusionMeasure (Λ * τ) ν) := by
  obtain ⟨hyp, hJ⟩ := jumpDiffusionHyp_canonical (Λ * τ) ν
  have hZ : Integrable (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ ω.1) (jumpDiffusionMeasure (Λ * τ) ν) :=
    hyp.Z_law.integrable (memLp_one_iff_integrable.1 (by
      simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 1))
  have hS := integrable_compoundPoisson hyp.isCompoundPoisson.identDistrib_X
    ((hJ 0).integrable hν) hyp.N_law hyp.N_indep_J
  exact ((integrable_const (b * τ)).add (hZ.const_mul (σ * Real.sqrt τ))).add hS

/-- The log-return law is integrable when the jump law is. -/
lemma integrable_id_jumpDiffusionIncrementLaw (hν : Integrable id ν) (τ : ℝ≥0) :
    Integrable id (jumpDiffusionIncrementLaw b σ Λ ν τ) :=
  (integrable_map_measure aestronglyMeasurable_id
    (measurable_jumpDiffusionLogReturn b σ τ).aemeasurable).2
    (integrable_jumpDiffusionLogReturn b σ Λ ν hν τ)

/-- **The mean of the jump-diffusion log-return from `𝔼|J| < ∞`**: `𝔼[Y] = (b + Λ𝔼[J])τ`. The
diffusion part has mean `bτ` and the compound-Poisson part `Λτ𝔼[J]` (Wald's identity,
`IsCompoundPoisson.integral_compoundSum`). Only a first moment of the jumps is needed: this
generalises `integral_id_jumpDiffusionIncrementLaw`, which asks for exponential moments near `0`. -/
theorem integral_id_jumpDiffusionIncrementLaw_of_integrable (hν : Integrable id ν) (τ : ℝ≥0) :
    ∫ y, y ∂(jumpDiffusionIncrementLaw b σ Λ ν τ) = (b + Λ * ∫ x, x ∂ν) * τ := by
  obtain ⟨hyp, hJ⟩ := jumpDiffusionHyp_canonical (Λ * τ) ν
  have hZ : Integrable (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ ω.1) (jumpDiffusionMeasure (Λ * τ) ν) :=
    hyp.Z_law.integrable (memLp_one_iff_integrable.1 (by
      simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 1))
  have hJ0 := (hJ 0).integrable hν
  have hZ0 : ∫ ω, ω.1 ∂(jumpDiffusionMeasure (Λ * τ) ν) = 0 := by
    simpa using hyp.Z_law.integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  have hS := hyp.isCompoundPoisson.integral_compoundSum hJ0
  have hJm : ∫ ω, ω.2.2 0 ∂(jumpDiffusionMeasure (Λ * τ) ν) = ∫ x, x ∂ν :=
    (hJ 0).integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [jumpDiffusionIncrementLaw]
  refine (integral_map (f := fun y : ℝ ↦ y) (measurable_jumpDiffusionLogReturn b σ τ).aemeasurable
    aestronglyMeasurable_id).trans ?_
  unfold jumpDiffusionLogReturn
  have hA : ∫ ω : ℝ × ℕ × (ℕ → ℝ), (b * τ + σ * Real.sqrt τ * ω.1)
      ∂(jumpDiffusionMeasure (Λ * τ) ν) = b * τ := by
    rw [integral_add (integrable_const _) (hZ.const_mul _), integral_const, integral_const_mul, hZ0]
    simp
  refine (integral_add (f := fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ b * τ + σ * Real.sqrt τ * ω.1)
    (g := fun ω ↦ compoundSum (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ ω.2.1) (fun i ω ↦ ω.2.2 i) ω)
    ((integrable_const (b * τ)).add (hZ.const_mul (σ * Real.sqrt τ)))
    (integrable_compoundPoisson hyp.isCompoundPoisson.identDistrib_X hJ0 hyp.N_law
      hyp.N_indep_J)).trans ?_
  rw [hA, hS, hJm]
  push_cast
  ring

/-! ### The compensated martingale -/

namespace JumpDiffusionProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **The compensated jump-diffusion is a martingale.** For a jump law with a first moment,
`t ↦ X_t − (b + Λ𝔼[J])t` is an `𝓕`-martingale: each increment is independent of the past with
mean `(b + Λ𝔼[J])(t − s)` (`integral_id_jumpDiffusionIncrementLaw_of_integrable`). With
`b = σ = 0` it is the compensated compound-Poisson process `S_t − Λ𝔼[J]t`. -/
theorem martingale_sub_mean (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν) (hν : Integrable id ν) :
    Martingale (fun (t : ℝ≥0) ω ↦ X t ω - (b + Λ * ∫ x, x ∂ν) * t) 𝓕 P := by
  have := h.isProbabilityMeasure
  refine martingale_sub_of_indep_increments (ψ := fun t : ℝ≥0 ↦ (b + Λ * ∫ x, x ∂ν) * t)
    h.adapted h.indep (fun t ↦ ?_) fun s t hst ↦ ?_
  · exact (h.hasLaw t).integrable (integrable_id_jumpDiffusionIncrementLaw b σ Λ ν hν t)
  · have h1 : ∫ ω, (X t ω - X s ω) ∂P = ∫ y, y ∂(jumpDiffusionIncrementLaw b σ Λ ν (t - s)) :=
      (h.law s t hst).integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [h1, integral_id_jumpDiffusionIncrementLaw_of_integrable b σ Λ ν hν, NNReal.coe_sub hst]
    ring

end JumpDiffusionProcess

end MathFin
