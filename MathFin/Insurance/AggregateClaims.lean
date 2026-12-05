/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Jumps.CompoundPoissonMoments
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The first two moments of the aggregate claims

In the Cramér–Lundberg collective-risk model the aggregate claims over a period are the compound
sum `S = ∑_{i<N} Xᵢ` of i.i.d. claim sizes of a Poisson(`λ`) claim count `N` independent of the
claims. The classical Lundberg moments need only a first and a second moment of the claim size:

* `𝔼[S] = λ·𝔼[X₀]` when `𝔼|X₀| < ∞`, Wald's identity;
* `Var[S] = λ·𝔼[X₀²]` when `𝔼[X₀²] < ∞`.

They are proved from the claims' integrability alone, by integrating the claim count out
(`IsCompoundPoisson.integral_compoundSum` and `IsCompoundPoisson.variance_compoundSum`,
`Probability/Jumps/CompoundPoissonMoments.lean`). Where the claim-size moment generating function is
finite near `0`, the claims have every moment, so the two statements below, the form read off the
compound-Poisson cumulant generating function `θ ↦ λ(M(θ) − 1)` at the origin, are their corollaries:

* `integral_compoundSum_of_poissonCount`: `𝔼[S] = λ·𝔼[X₀]` — with `N` the count up to time `t`
  of a Poisson process of rate `λ`, i.e. `λ := λt`, the aggregate-claims mean `E[S_t] = λtμ₁`;
* `variance_compoundSum_of_poissonCount`: `Var[S] = λ·𝔼[X₀²]` — at a Poisson(`λt`) count, the second
  Lundberg moment `Var[S_t] = λtμ₂`, the premium-loading input to ruin theory.

The compensated claims process `S_t − λμ₁t` of the continuous-time model is a martingale of the
filtration of the claims (`martingale_compensated_claims`,
`Insurance/CompensatedClaims.lean`), with the claims process a compound-Poisson process in the
sense of `JumpDiffusionProcess`.

## Main results

* `integral_compoundSum_of_poissonCount`: the aggregate claims' mean is the intensity times
  the mean claim size.
* `variance_compoundSum_of_poissonCount`: the aggregate claims' variance is the intensity times
  the second claim moment.

## References

* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], Ch. 9, the compound Poisson
  model and its moments
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. I, the classical
  risk process and its first two moments

## Tags

aggregate claims, compound Poisson, collective risk model, Cramér–Lundberg, mean and variance,
Wald identity, Lundberg moments, MSC 91G05, MSC 62P05, JEL G22
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : Ω → ℕ} (X : ℕ → Ω → ℝ)
  (lam : ℝ≥0)

/-- **The aggregate claims' mean** (the first Lundberg moment): for a Poisson(`λ`) claim count
independent of i.i.d. claim sizes whose moment generating function is finite near `0`,
`𝔼[∑_{i<N} Xᵢ] = λ·𝔼[X₀]`. With `N` the count up to time `t` of a Poisson process of rate `λ`,
this is the classical `E[S_t] = λtμ₁`. It is Wald's identity
(`IsCompoundPoisson.integral_compoundSum`) for the integrable claims of a moment generating
function finite near `0`. -/
theorem integral_compoundSum_of_poissonCount
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ)
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    ∫ ω, compoundSum N X ω ∂μ = (lam : ℝ) * ∫ ω, X 0 ω ∂μ :=
  (IsCompoundPoisson.mk hN hindep hident hNX).integral_compoundSum
    ((memLp_of_mem_interior_integrableExpSet hX 1).integrable le_rfl)

/-- **The aggregate claims' variance** (the second Lundberg moment): for a Poisson(`λ`) claim
count independent of i.i.d. claim sizes whose moment generating function is finite near `0`,
`Var[∑_{i<N} Xᵢ] = λ·𝔼[X₀²]`. With `N` the count up to time `t` of a Poisson process of rate
`λ`, this is the classical `Var[S_t] = λtμ₂`. It is `IsCompoundPoisson.variance_compoundSum` for the
square-integrable claims of a moment generating function finite near `0`. -/
theorem variance_compoundSum_of_poissonCount
    (hN : HasLaw N (poissonMeasure lam) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ)
    (hX : 0 ∈ interior (integrableExpSet (X 0) μ)) :
    variance (compoundSum N X) μ = (lam : ℝ) * ∫ ω, X 0 ω ^ 2 ∂μ :=
  (IsCompoundPoisson.mk hN hindep hident hNX).variance_compoundSum
    (memLp_of_mem_interior_integrableExpSet hX 2)

end MathFin
