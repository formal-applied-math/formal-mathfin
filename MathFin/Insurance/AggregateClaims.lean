/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Jumps.CompoundPoissonMGF
public import Mathlib.Probability.Moments.Tilted

/-!
# The first two moments of the aggregate claims

In the Cramér–Lundberg collective-risk model the aggregate claims over a period are the compound
sum `S = ∑_{i<N} Xᵢ` of i.i.d. claim sizes of a Poisson(`λ`) claim count `N` independent of the
claims. Where the claim-size moment generating function is finite near `0`, both classical
Lundberg moments are read off the compound-Poisson cumulant generating function
`θ ↦ λ(M(θ) − 1)` at the origin, the route of the jump-diffusion log-return moments:

* `integral_id_compoundPoisson`: `𝔼[S] = λ·𝔼[X₀]` — with `N` the count of a Poisson process of
  rate `λ` up to time `t`, i.e. `λ := λt`, the aggregate-claims mean `E[S_t] = λtμ₁`;
* `variance_id_compoundPoisson`: `Var[S] = λ·𝔼[X₀²]` — at a Poisson(`λt`) count, the second
  Lundberg moment `Var[S_t] = λtμ₂`, the premium-loading input to ruin theory.

The compensated claims process `S_t − λμ₁t` of the continuous-time model, a martingale in the
filtration of the count, is not formalized here: it needs the counting process's independent
increments, which the library does not yet have (`PoissonCounting.map_count_eq_poissonMeasure`
is the one-time marginal law only).

## Main results

* `integral_id_compoundPoisson`: the aggregate claims' mean is the intensity times the mean claim
  size.
* `variance_id_compoundPoisson`: the aggregate claims' variance is the intensity times the second
  claim moment.

## References

* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], Thm 9.3, the compound-Poisson
  generating function these moments are differentiated from (the locus the aggregate-loss MGF entry
  `MathFin/Probability/Jumps/CompoundPoissonMGF.lean` cites; the book itself was not consulted for
  this contribution)
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. I, the classical
  risk process and its first two moments (cited at chapter level)

## Tags

aggregate claims, compound Poisson, collective risk model, Cramér–Lundberg, mean and variance,
moment generating function, Lundberg moments, MSC 91G05, MSC 62P05, JEL G22
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → ℕ} (X : ℕ → Ω → ℝ) (lam : ℝ≥0)

omit [IsProbabilityMeasure μ] in
/-- The exponential moment of the compound sum: wherever `𝔼[e^{θ·X₀}]` is finite, so is
`𝔼[e^{θ·S}]`, and the integral is the compound-Poisson MGF `exp(λ(M(θ) − 1))`, hence nonzero
(the `integrable_exp_jumpPart` route). -/
private lemma integrable_exp_mul_compoundSum
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ)
    {θ : ℝ} (hθ : Integrable (fun ω ↦ rexp (θ * X 0 ω)) μ) :
    Integrable (fun ω ↦ rexp (θ * compoundSum N X ω)) μ :=
  Integrable.of_integral_ne_zero <| by
    have h := compoundPoisson_mgf_of_indepFun lam θ X hN hindep hident hNX hθ
    simp only [mgf] at h
    rw [h]
    exact (Real.exp_pos _).ne'

omit [IsProbabilityMeasure μ] in
/-- The claim sizes' exponential moments pass to the compound sum. -/
private lemma integrableExpSet_compoundSum_subset
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ) :
    integrableExpSet (X 0) μ ⊆ integrableExpSet (compoundSum N X) μ :=
  fun _θ hθ ↦ integrable_exp_mul_compoundSum X lam hN hindep hident hNX hθ

omit [IsProbabilityMeasure μ] in
/-- The claim sizes' exponential moments pass to the compound sum, so its cumulant generating
function is defined near `0`. -/
private lemma zero_mem_interior_integrableExpSet_compoundSum
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ)
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    0 ∈ interior (integrableExpSet (compoundSum N X) μ) :=
  interior_mono (integrableExpSet_compoundSum_subset X lam hN hindep hident hNX) hX

omit [IsProbabilityMeasure μ] in
/-- Near `0` the cumulant generating function of the aggregate claims is the compound-Poisson
exponent `λ(M(θ) − 1)`. -/
private lemma cgf_compoundSum_eventuallyEq
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ)
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    cgf (compoundSum N X) μ =ᶠ[𝓝 0] fun θ ↦ (lam : ℝ) * (mgf (X 0) μ θ - 1) := by
  filter_upwards [mem_interior_iff_mem_nhds.1 hX] with θ hθ
  rw [cgf, compoundPoisson_mgf_of_indepFun lam θ X hN hindep hident hNX hθ, Real.log_exp]

omit [IsProbabilityMeasure μ] in
/-- The first derivative of the compound-Poisson exponent at the origin is the intensity times the
mean claim size (Mathlib's `deriv_mgf_zero`). -/
private lemma deriv_compoundExponent_zero
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    deriv (fun θ ↦ (lam : ℝ) * (mgf (X 0) μ θ - 1)) 0 = (lam : ℝ) * ∫ ω, X 0 ω ∂μ := by
  have hf : HasDerivAt (fun θ ↦ mgf (X 0) μ θ - 1)
      (∫ ω, X 0 ω * rexp ((0 : ℝ) * X 0 ω) ∂μ - 0) 0 :=
    (hasDerivAt_mgf hX).fun_sub (hasDerivAt_const _ 1)
  have h : HasDerivAt (fun θ ↦ (lam : ℝ) * (mgf (X 0) μ θ - 1))
      ((lam : ℝ) * (∫ ω, X 0 ω * rexp ((0 : ℝ) * X 0 ω) ∂μ - 0)) 0 := hf.const_mul (lam : ℝ)
  rw [h.deriv]
  simp

omit [IsProbabilityMeasure μ] in
/-- The second derivative of the compound-Poisson exponent at the origin is the intensity times
the second claim moment (`hasDerivAt_iteratedDeriv_mgf` at the first iterated derivative). -/
private lemma iteratedDeriv_two_compoundExponent_zero
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    iteratedDeriv 2 (fun θ ↦ (lam : ℝ) * (mgf (X 0) μ θ - 1)) 0
      = (lam : ℝ) * ∫ ω, X 0 ω ^ 2 ∂μ := by
  have h2 := hasDerivAt_iteratedDeriv_mgf hX 1
  rw [iteratedDeriv_one] at h2
  have hd : deriv (fun θ ↦ (lam : ℝ) * (mgf (X 0) μ θ - 1)) =ᶠ[𝓝 0]
      fun θ ↦ (lam : ℝ) * deriv (mgf (X 0) μ) θ := by
    filter_upwards [isOpen_interior.mem_nhds hX] with θ hθ
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_eq, (h2.const_mul (lam : ℝ)).deriv]
  simp

/-- **The aggregate claims' mean** (the first Lundberg moment): for a Poisson(`λ`) claim count
independent of i.i.d. claim sizes whose moment generating function is finite near `0`,
`𝔼[∑_{i<N} Xᵢ] = λ·𝔼[X₀]`. With `N` the count up to time `t` of a Poisson process of rate `λ`,
this is the classical `E[S_t] = λtμ₁`. -/
theorem integral_id_compoundPoisson
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ)
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    ∫ ω, compoundSum N X ω ∂μ = (lam : ℝ) * ∫ ω, X 0 ω ∂μ := by
  have h := deriv_cgf_zero
    (zero_mem_interior_integrableExpSet_compoundSum X lam hN hindep hident hNX hX)
  rw [(cgf_compoundSum_eventuallyEq X lam hN hindep hident hNX hX).deriv_eq,
    deriv_compoundExponent_zero X lam hX] at h
  simpa using h.symm

/-- **The aggregate claims' variance** (the second Lundberg moment): for a Poisson(`λ`) claim
count independent of i.i.d. claim sizes whose moment generating function is finite near `0`,
`Var[∑_{i<N} Xᵢ] = λ·𝔼[X₀²]`. With `N` the count up to time `t` of a Poisson process of rate
`λ`, this is the classical `Var[S_t] = λtμ₂`. -/
theorem variance_id_compoundPoisson
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ)
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    variance (compoundSum N X) μ = (lam : ℝ) * ∫ ω, X 0 ω ^ 2 ∂μ := by
  have h := variance_tilted_mul
    (zero_mem_interior_integrableExpSet_compoundSum X lam hN hindep hident hNX hX)
  rw [(cgf_compoundSum_eventuallyEq X lam hN hindep hident hNX hX).iteratedDeriv_eq 2,
    iteratedDeriv_two_compoundExponent_zero X lam hX] at h
  simpa using h

end MathFin
