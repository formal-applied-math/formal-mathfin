/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionProcess
public import MathFinLib.Probability.Jumps.CompoundPoissonLaw
public import MathFinLib.Probability.Jumps.CompoundPoissonMoments
public import MathFinLib.Probability.Analysis.ConvolutionMoments
public import MathFinLib.Probability.Laws.ConvolutionSemigroup

/-!
# The jump-diffusion increment law as a Gaussian convolved with a compound-Poisson law

The log-return of a jump-diffusion over a period `τ` is a drift, a Gaussian part and a
compound-Poisson part, independent of each other. Its law is therefore the convolution of the two
laws (`jumpDiffusionIncrementLaw_eq_conv`):

  `jumpDiffusionIncrementLaw b σ Λ ν τ = N(bτ, σ²τ) ∗ compoundPoissonMeasure (Λτ) ν`.

Its transform at a complex argument `z` with `∫ e^{(Re z)x} dν < ∞` is
`exp(τ(bz + σ²z²/2 + Λ(∫ e^{zx} dν − 1)))` (`complexMGF_jumpDiffusionIncrementLaw`), the product of
the transforms of the two factors (`complexMGF_id_conv`). At `z = it` this is the characteristic
function `exp(τψ(t))` with the Lévy–Khintchine exponent
`ψ(t) = ibt − σ²t²/2 + Λ(φ_ν(t) − 1)` (`charFun_jumpDiffusionIncrementLaw`), so the laws over
different periods form a convolution semigroup,
`jumpDiffusionIncrementLaw … s ∗ jumpDiffusionIncrementLaw … t
= jumpDiffusionIncrementLaw … (s + t)` (`jumpDiffusionIncrementLaw_conv`): Mathlib's
`gaussianReal_conv_gaussianReal` for the diffusion and `compoundPoissonMeasure_conv` for the jumps.
This is the consistency a process with independent increments of these laws needs.

## Main definitions

* `jumpDiffusionCharExponent b σ Λ ν t`: the exponent `ψ(t) = ibt − σ²t²/2 + Λ(φ_ν(t) − 1)`.

The mean needs only `𝔼|J| < ∞` and the variance only `𝔼[J²] < ∞`: the moments of the two factors
add (`integral_id_conv`, `variance_id_conv`), so `𝔼[Y] = (b + Λ𝔼[J])τ`
(`integral_id_jumpDiffusionIncrementLaw_of_integrable`) and `Var[Y] = (σ² + Λ𝔼[J²])τ`
(`variance_id_jumpDiffusionIncrementLaw_of_memLp`), so `X_t − (b + Λ𝔼[J])t` is a martingale of
a jump-diffusion process (`JumpDiffusionProcess.martingale_sub_mean`): the compensated log-price,
and with `b = σ = 0` the compensated claims process of the Cramér–Lundberg model.

## Main results

* `jumpDiffusionIncrementLaw_eq_conv`: the increment law is `N(bτ, σ²τ) ∗ compoundPoissonMeasure
  (Λτ) ν`.
* `complexMGF_jumpDiffusionIncrementLaw`: its transform at a complex argument.
* `charFun_jumpDiffusionIncrementLaw`: its characteristic function is `exp(τψ(t))`.
* `jumpDiffusionIncrementLaw_conv`: the semigroup property over `s` and `t`.
* `integral_id_jumpDiffusionIncrementLaw_of_integrable`: the mean `(b + Λ𝔼[J])τ` of the increment
  law from `𝔼|J| < ∞`.
* `variance_id_jumpDiffusionIncrementLaw_of_memLp`: its variance `(σ² + Λ𝔼[J²])τ` from
  `𝔼[J²] < ∞`.
* `JumpDiffusionProcess.martingale_sub_mean`: `X_t − (b + Λ𝔼[J])t` is an `𝓕`-martingale.
* `exists_jumpDiffusionProcess`: a `JumpDiffusionProcess` exists for every jump rate, `Λ > 0`
  included: the Kolmogorov extension of the convolution semigroup
  (`isConvolutionSemigroup_jumpDiffusionIncrementLaw`, `exists_hasIndepIncrements`).

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004], Ch. 3-4
* [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*][Sato1999], Ch. 1
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump-diffusion, convolution semigroup, Lévy-Khintchine, characteristic function, compound Poisson,
MSC 60G51, MSC 60E07
-/

@[expose] public section

namespace MathFinLib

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

/-- **The complex exponential transform of the jump-diffusion increment law**: where the jump law
has the exponential moment `∫ e^{(Re z)x} dν < ∞`,
`∫ e^{zy} dμ_τ(y) = exp(τ(bz + σ²z²/2 + Λ(∫ e^{zx} dν − 1)))`, with `μ_τ` the log-return law over
`τ`: the Gaussian factor `exp(bτz + σ²τz²/2)` times the compound-Poisson factor
(`complexMGF_compoundPoissonMeasure`). -/
theorem complexMGF_jumpDiffusionIncrementLaw {z : ℂ}
    (hz : Integrable (fun x ↦ rexp (z.re * x)) ν) (τ : ℝ≥0) :
    complexMGF id (jumpDiffusionIncrementLaw b σ Λ ν τ) z
      = Complex.exp (τ * (b * z + σ ^ 2 * z ^ 2 / 2 + Λ * (complexMGF id ν z - 1))) := by
  rw [jumpDiffusionIncrementLaw_eq_conv, complexMGF_id_conv, complexMGF_id_gaussianReal,
    complexMGF_compoundPoissonMeasure _ _ hz, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  push_cast
  ring

/-- **The characteristic function of the jump-diffusion increment law** is `exp(τψ(t))`, with `ψ`
the Lévy–Khintchine exponent `jumpDiffusionCharExponent`: the transform
`complexMGF_jumpDiffusionIncrementLaw` at `z = it`, where no moment is needed. -/
theorem charFun_jumpDiffusionIncrementLaw (τ : ℝ≥0) (t : ℝ) :
    charFun (jumpDiffusionIncrementLaw b σ Λ ν τ) t
      = Complex.exp (τ * jumpDiffusionCharExponent b σ Λ ν t) := by
  rw [← complexMGF_id_mul_I, complexMGF_jumpDiffusionIncrementLaw b σ Λ ν (by simp) τ,
    complexMGF_id_mul_I, jumpDiffusionCharExponent, mul_pow, Complex.I_sq]
  congr 1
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

/-- The log-return law is integrable when the jump law is: a Gaussian convolved with a
compound-Poisson law, each with a first moment (`integrable_id_conv`). -/
lemma integrable_id_jumpDiffusionIncrementLaw (hν : Integrable id ν) (τ : ℝ≥0) :
    Integrable id (jumpDiffusionIncrementLaw b σ Λ ν τ) := by
  rw [jumpDiffusionIncrementLaw_eq_conv]
  exact integrable_id_conv ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
    (integrable_id_compoundPoissonMeasure _ ν hν)

/-- **The mean of the jump-diffusion log-return from `𝔼|J| < ∞`**: `𝔼[Y] = (b + Λ𝔼[J])τ`. The
means of the two factors of the increment law add (`integral_id_conv`): `bτ` for the Gaussian
(`integral_id_gaussianReal`) and `Λτ𝔼[J]` for the compound-Poisson law (Wald's identity,
`integral_id_compoundPoissonMeasure`). Only a first moment of the jumps is needed: this
generalises `integral_id_jumpDiffusionIncrementLaw`, which asks for exponential moments near `0`. -/
theorem integral_id_jumpDiffusionIncrementLaw_of_integrable (hν : Integrable id ν) (τ : ℝ≥0) :
    ∫ y, y ∂(jumpDiffusionIncrementLaw b σ Λ ν τ) = (b + Λ * ∫ x, x ∂ν) * τ := by
  rw [jumpDiffusionIncrementLaw_eq_conv, integral_id_conv
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
    (integrable_id_compoundPoissonMeasure _ ν hν), integral_id_gaussianReal,
    integral_id_compoundPoissonMeasure _ ν hν]
  simp only [NNReal.coe_mul]
  ring

/-- **The variance of the jump-diffusion log-return from `𝔼[J²] < ∞`**:
`Var[Y] = (σ² + Λ𝔼[J²])τ`. The variances of the two factors add (`variance_id_conv`): `σ²τ` for the
Gaussian (`variance_id_gaussianReal`) and `Λτ𝔼[J²]` for the compound-Poisson law
(`variance_id_compoundPoissonMeasure`). This generalises `variance_id_jumpDiffusionIncrementLaw`,
which asks for exponential moments near `0`. -/
theorem variance_id_jumpDiffusionIncrementLaw_of_memLp (hν : MemLp id 2 ν) (τ : ℝ≥0) :
    Var[id; jumpDiffusionIncrementLaw b σ Λ ν τ] = (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * τ := by
  rw [jumpDiffusionIncrementLaw_eq_conv, variance_id_conv (memLp_id_gaussianReal' 2 (by simp))
    (memLp_two_id_compoundPoissonMeasure _ ν hν), variance_id_gaussianReal,
    variance_id_compoundPoissonMeasure _ ν hν]
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg σ)]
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

/-- **The jump-diffusion increment laws are a convolution semigroup** in the sense of
`IsConvolutionSemigroup`: probability laws, the point mass at `0` at time `0`
(`jumpDiffusionIncrementLaw_time_zero`), convolving over consecutive periods
(`jumpDiffusionIncrementLaw_conv`). -/
theorem isConvolutionSemigroup_jumpDiffusionIncrementLaw :
    IsConvolutionSemigroup (jumpDiffusionIncrementLaw b σ Λ ν) where
  isProbabilityMeasure _ := inferInstance
  zero := jumpDiffusionIncrementLaw_time_zero b σ Λ ν
  conv := jumpDiffusionIncrementLaw_conv b σ Λ ν

/-- **A jump-diffusion with any jump rate exists.** For every drift `b`, volatility `σ`, jump rate
`Λ` (in particular `Λ > 0`) and jump law `ν` there is a probability space, a log-price process on
it and a filtration for which the process is a `JumpDiffusionProcess`. The space is the path space
`ℝ≥0 → ℝ` with the Kolmogorov extension of the finite-dimensional laws built from the convolution
semigroup `jumpDiffusionIncrementLaw` (`exists_hasIndepIncrements`), the process is the coordinate
process minus its value at `0`, and the filtration is its natural one
(`JumpDiffusionProcess.of_hasIndepIncrements`). It starts at `0` on every path. No path regularity
is claimed; a jump-diffusion with càdlàg paths comes from `exists_jumpDiffusionDrivers`
(`Models/Jumps/JumpDiffusionPrice.lean`). -/
theorem exists_jumpDiffusionProcess :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (𝓕 : Filtration ℝ≥0 inferInstance),
      IsProbabilityMeasure P ∧ JumpDiffusionProcess P 𝓕 X b σ Λ ν ∧ ∀ ω, X 0 ω = 0 := by
  obtain ⟨P, hP, hind, hlaw⟩ :=
    exists_hasIndepIncrements (isConvolutionSemigroup_jumpDiffusionIncrementLaw b σ Λ ν)
  have := hP
  have hX : ∀ t, Measurable fun ω : ℝ≥0 → ℝ ↦ ω t - ω 0 :=
    fun t ↦ by fun_prop
  refine ⟨P, _, _, hP, JumpDiffusionProcess.of_hasIndepIncrements hX
    (funext fun ω ↦ sub_self (ω 0)) hind fun s t hst ↦ ?_, fun ω ↦ sub_self (ω 0)⟩
  convert hlaw s t hst using 2
  ring

end MathFinLib
