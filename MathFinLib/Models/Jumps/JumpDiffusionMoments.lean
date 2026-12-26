/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionProcess
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The moments of a jump-diffusion log-return

For a jump law whose moment-generating function is finite near `0`, the cumulant generating
function of the log-return `Y` over `τ` is `κ(θ)τ` near `0`
(`cgf_id_jumpDiffusionIncrementLaw_eventuallyEq`), with `κ` the Laplace exponent. Its first two
derivatives at `0` are the first two cumulants per unit time, `κ'(0) = b + Λ𝔼[J]`
(`deriv_jumpDiffusionExponent_zero`) and `κ''(0) = σ² + Λ𝔼[J²]`
(`iteratedDeriv_two_jumpDiffusionExponent_zero`). So:

* `integral_id_jumpDiffusionIncrementLaw`: `𝔼[Y] = (b + Λ𝔼[J])τ` (Mathlib's `deriv_cgf_zero`), the
  jump-diffusion form of Mathlib's `integral_id_gaussianReal`;
* `variance_id_jumpDiffusionIncrementLaw`: `Var[Y] = (σ² + Λ𝔼[J²])τ` (Mathlib's
  `variance_tilted_mul` at `0`), the jump-diffusion form of `variance_id_gaussianReal`;
* `integral_sq_jumpDiffusionIncrementLaw`: `𝔼[Y²] = (σ² + Λ𝔼[J²])τ + ((b + Λ𝔼[J])τ)²`, the variance
  plus the squared mean (Mathlib's `variance_eq_sub`).

The hypothesis on the moment-generating function is the one the cumulant generating function
needs. The mean itself needs only `𝔼|J| < ∞` and the variance `𝔼[J²] < ∞`; those weaker forms are
`integral_id_jumpDiffusionIncrementLaw_of_integrable` and
`variance_id_jumpDiffusionIncrementLaw_of_memLp` in `JumpDiffusionLevy.lean`.

## Main results

* `deriv_jumpDiffusionExponent_zero`: `κ'(0) = b + Λ𝔼[J]` for a jump law with exponential moments
  near `0`.
* `iteratedDeriv_two_jumpDiffusionExponent_zero`: `κ''(0) = σ² + Λ𝔼[J²]` under the same condition.
* `integral_id_jumpDiffusionIncrementLaw`: the mean of the log-return over `τ` is
  `(b + Λ𝔼[J])τ`.
* `variance_id_jumpDiffusionIncrementLaw`: the variance of the log-return is `(σ² + Λ𝔼[J²])τ`.
* `integral_sq_jumpDiffusionIncrementLaw`: the second moment is the variance plus the squared mean,
  `(σ² + Λ𝔼[J²])τ + ((b + Λ𝔼[J])τ)²`.
* `iteratedDeriv_jumpDiffusionExponent_zero`: every cumulant per unit time from the third on,
  `κ⁽ⁿ⁾(0) = Λ𝔼[Jⁿ]` for every `n ≥ 3`.
* `iteratedDeriv_three_jumpDiffusionExponent_zero`, `iteratedDeriv_four_jumpDiffusionExponent_zero`:
  the third and fourth cumulants per unit time, `Λ𝔼[J³]` and `Λ𝔼[J⁴]`, instances of the general
  result.
* `integral_pow_succ_eq_sum_iteratedDeriv_cgf`: moments from cumulants, for any random variable
  with exponential moments near `0`.
* `variance_sq_jumpDiffusionIncrementLaw`: `Var[Y²] = κ₄τ + (4κ₁κ₃ + 2κ₂²)τ² + 4κ₁²κ₂τ³`, with
  leading term the fourth cumulant `Λ𝔼[J⁴]τ`.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

cumulants, cumulant generating function, log-return moments, mean and variance, Laplace exponent,
jump-diffusion, MSC 60G51, MSC 60E10, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

/-- **The first cumulant per unit time**: `κ'(0) = b + Λ𝔼[J]` for a jump law with exponential
moments near `0` (`hasDerivAt_jumpDiffusionExponent`, Mathlib's `deriv_mgf_zero`). -/
lemma deriv_jumpDiffusionExponent_zero (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    (hν : 0 ∈ interior (integrableExpSet id ν)) :
    deriv (jumpDiffusionExponent b σ Λ ν) 0 = b + Λ * ∫ x, x ∂ν := by
  rw [(hasDerivAt_jumpDiffusionExponent b σ Λ hν).deriv, deriv_mgf_zero hν]
  simp

/-- **The second cumulant per unit time**: `κ''(0) = σ² + Λ𝔼[J²]` for a jump law with exponential
moments near `0`. Near `0`, `κ' = b + σ²θ + ΛM'` (`hasDerivAt_jumpDiffusionExponent`), and
`M''(0) = 𝔼[J²]` (Mathlib's `hasDerivAt_iteratedDeriv_mgf`). -/
lemma iteratedDeriv_two_jumpDiffusionExponent_zero (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    (hν : 0 ∈ interior (integrableExpSet id ν)) :
    iteratedDeriv 2 (jumpDiffusionExponent b σ Λ ν) 0 = σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν := by
  have h2 := hasDerivAt_iteratedDeriv_mgf hν 1
  rw [iteratedDeriv_one] at h2
  have hd : deriv (jumpDiffusionExponent b σ Λ ν) =ᶠ[𝓝 0]
      fun θ ↦ b + σ ^ 2 * θ + Λ * deriv (mgf id ν) θ :=
    eventuallyEq_of_mem (isOpen_interior.mem_nhds hν) fun θ hθ ↦
      (hasDerivAt_jumpDiffusionExponent b σ Λ hθ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_eq,
    ((((hasDerivAt_id' (0 : ℝ)).const_mul (σ ^ 2)).const_add b).fun_add
      (h2.const_mul (Λ : ℝ))).deriv]
  simp

/-- **The mean of the jump-diffusion log-return**: `𝔼[Y] = (b + Λ𝔼[J])τ` for a jump law with
exponential moments near `0`: the derivative at `0` of the cumulant generating function `κ(θ)τ`
(Mathlib's `deriv_cgf_zero`), with `κ'(0) = b + Λ𝔼[J]` (`deriv_jumpDiffusionExponent_zero`).
Without jumps it is `bτ`, the mean of `N(bτ, σ²τ)` (Mathlib's `integral_id_gaussianReal`). -/
theorem integral_id_jumpDiffusionIncrementLaw (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (τ : ℝ≥0) :
    ∫ y, y ∂(jumpDiffusionIncrementLaw b σ Λ ν τ) = (b + Λ * ∫ x, x ∂ν) * τ := by
  have h := deriv_cgf_zero
    (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ)
  rw [(cgf_id_jumpDiffusionIncrementLaw_eventuallyEq b σ Λ hν τ).deriv_eq, deriv_mul_const_field,
    deriv_jumpDiffusionExponent_zero b σ Λ hν] at h
  simpa using h.symm

/-- **The variance of the jump-diffusion log-return**: `Var[Y] = (σ² + Λ𝔼[J²])τ` for a jump law
with exponential moments near `0`. Mathlib's `variance_tilted_mul` at `0` makes it the second
derivative at `0` of the cumulant generating function `κ(θ)τ`, and
`κ''(0) = σ² + Λ𝔼[J²]` (`iteratedDeriv_two_jumpDiffusionExponent_zero`). The Gaussian part
contributes `σ²τ`, the variance of `N(bτ, σ²τ)` (Mathlib's `variance_id_gaussianReal`), and the
jumps `Λ𝔼[J²]τ`. -/
theorem variance_id_jumpDiffusionIncrementLaw (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (τ : ℝ≥0) :
    Var[id; jumpDiffusionIncrementLaw b σ Λ ν τ] = (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * τ := by
  have h := variance_tilted_mul
    (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ)
  rw [(cgf_id_jumpDiffusionIncrementLaw_eventuallyEq b σ Λ hν τ).iteratedDeriv_eq 2,
    iteratedDeriv_mul_const_field, iteratedDeriv_two_jumpDiffusionExponent_zero b σ Λ hν] at h
  simpa using h

/-- **The second moment of the jump-diffusion log-return**:
`𝔼[Y²] = (σ² + Λ𝔼[J²])τ + ((b + Λ𝔼[J])τ)²`, the variance plus the squared mean (Mathlib's
`variance_eq_sub`; the log-return has moments of every order,
`memLp_of_mem_interior_integrableExpSet`). -/
theorem integral_sq_jumpDiffusionIncrementLaw (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (τ : ℝ≥0) :
    ∫ y, y ^ 2 ∂(jumpDiffusionIncrementLaw b σ Λ ν τ)
      = (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * τ + ((b + Λ * ∫ x, x ∂ν) * τ) ^ 2 := by
  have h := variance_eq_sub (memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ) 2)
  rw [variance_id_jumpDiffusionIncrementLaw b σ Λ hν τ] at h
  simp only [Pi.pow_apply, id_eq] at h
  rw [← integral_id_jumpDiffusionIncrementLaw b σ Λ hν τ]
  linarith

/-- **A derivative of a function with derivative `G` near `0` is an iterated derivative of `G`**:
if `HasDerivAt F (G θ) θ` for `θ` near `0`, then `F⁽ⁿ⁺¹⁾(0) = G⁽ⁿ⁾(0)`. -/
lemma iteratedDeriv_succ_of_hasDerivAt {F G : ℝ → ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (h : ∀ θ ∈ U, HasDerivAt F (G θ) θ) (n : ℕ) :
    iteratedDeriv (n + 1) F 0 = iteratedDeriv n G 0 := by
  rw [iteratedDeriv_succ', (eventuallyEq_of_mem hU fun θ hθ ↦ (h θ hθ).deriv :
    deriv F =ᶠ[𝓝 0] G).iteratedDeriv_eq]

/-- **Moments from cumulants**: if `0` is interior to the exponential moments of `X`, then
`𝔼[Xⁿ⁺¹] = ∑ᵢ C(n, i) · κᵢ₊₁ · 𝔼[Xⁿ⁻ⁱ]`, with `κⱼ` the `j`-th derivative at `0` of the cumulant
generating function. It is the Leibniz rule on `M' = K'M`, where `M = e^K` is the
moment-generating function (Mathlib's `iteratedDeriv_mgf_zero`). -/
lemma integral_pow_succ_eq_sum_iteratedDeriv_cgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    μ[X ^ (n + 1)] = ∑ i ∈ Finset.range (n + 1),
      n.choose i * iteratedDeriv (i + 1) (cgf X μ) 0 * μ[X ^ (n - i)] := by
  have hU : interior (integrableExpSet X μ) ∈ 𝓝 (0 : ℝ) := isOpen_interior.mem_nhds h
  have hd : deriv (mgf X μ) =ᶠ[𝓝 0] deriv (cgf X μ) * mgf X μ := by
    filter_upwards [hU] with θ hθ
    have hexp : mgf X μ =ᶠ[𝓝 θ] fun t ↦ rexp (cgf X μ t) := by
      filter_upwards [isOpen_interior.mem_nhds hθ] with t ht
      exact (exp_cgf (interior_subset ht)).symm
    have hm := ((analyticAt_cgf hθ).differentiableAt.hasDerivAt.exp).congr_of_eventuallyEq hexp
    rw [exp_cgf (interior_subset hθ), mul_comm] at hm
    exact hm.deriv
  calc μ[X ^ (n + 1)] = iteratedDeriv (n + 1) (mgf X μ) 0 := (iteratedDeriv_mgf_zero h _).symm
    _ = iteratedDeriv n (deriv (cgf X μ) * mgf X μ) 0 := by
        rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n]
    _ = _ := iteratedDeriv_mul (analyticAt_cgf h).deriv.contDiffAt (analyticAt_mgf h).contDiffAt
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        rw [← iteratedDeriv_succ', iteratedDeriv_mgf_zero h]

/-- **Every cumulant per unit time from the third on**: `κ⁽ⁿ⁾(0) = Λ𝔼[Jⁿ]` for every `n ≥ 3`,
for a jump law with exponential moments near `0`: the Gaussian part of the exponent is a
quadratic, so it has no derivatives beyond the second, and the constant drops out from the third
derivative on. -/
theorem iteratedDeriv_jumpDiffusionExponent_zero (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    (hν : 0 ∈ interior (integrableExpSet id ν)) {n : ℕ} (hn : 3 ≤ n) :
    iteratedDeriv n (jumpDiffusionExponent b σ Λ ν) 0 = Λ * ∫ x, x ^ n ∂ν := by
  have hU : interior (integrableExpSet id ν) ∈ 𝓝 (0 : ℝ) := isOpen_interior.mem_nhds hν
  have hM (k : ℕ) {θ : ℝ} (hθ : θ ∈ interior (integrableExpSet id ν)) :
      HasDerivAt (iteratedDeriv k (mgf id ν)) (iteratedDeriv (k + 1) (mgf id ν) θ) θ := by
    rw [iteratedDeriv_succ]
    exact (differentiableAt_iteratedDeriv_mgf hθ k).hasDerivAt
  have h1 : ∀ θ ∈ interior (integrableExpSet id ν), HasDerivAt (jumpDiffusionExponent b σ Λ ν)
      (b + σ ^ 2 * θ + Λ * iteratedDeriv 1 (mgf id ν) θ) θ := fun θ hθ ↦ by
    simpa only [iteratedDeriv_one] using hasDerivAt_jumpDiffusionExponent b σ Λ hθ
  have h2 : ∀ θ ∈ interior (integrableExpSet id ν),
      HasDerivAt (fun θ ↦ b + σ ^ 2 * θ + Λ * iteratedDeriv 1 (mgf id ν) θ)
        (σ ^ 2 + Λ * iteratedDeriv 2 (mgf id ν) θ) θ := fun θ hθ ↦
    ((((hasDerivAt_id' θ).const_mul (σ ^ 2)).const_add b).add
      ((hM 1 hθ).const_mul (Λ : ℝ))).congr_deriv (by simp)
  have h3 : ∀ θ ∈ interior (integrableExpSet id ν),
      HasDerivAt (fun θ ↦ σ ^ 2 + Λ * iteratedDeriv 2 (mgf id ν) θ)
        (Λ * iteratedDeriv 3 (mgf id ν) θ) θ := fun θ hθ ↦
    ((hM 2 hθ).const_mul (Λ : ℝ)).const_add (σ ^ 2)
  have step : ∀ m k : ℕ, iteratedDeriv m (fun θ ↦ Λ * iteratedDeriv k (mgf id ν) θ) 0
      = Λ * iteratedDeriv (m + k) (mgf id ν) 0 := by
    intro m
    induction m with
    | zero => intro k; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro k
      have hd : deriv (fun θ ↦ Λ * iteratedDeriv k (mgf id ν) θ)
          =ᶠ[𝓝 0] fun θ ↦ Λ * iteratedDeriv (k + 1) (mgf id ν) θ :=
        eventuallyEq_of_mem hU fun θ hθ ↦ ((hM k hθ).const_mul (Λ : ℝ)).deriv
      rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, ih (k + 1),
        show m + 1 + k = m + (k + 1) from by omega]
  have e1 : (n - 1 : ℕ) + 1 = n := by omega
  have e2 : (n - 2 : ℕ) + 1 = n - 1 := by omega
  have e3 : (n - 3 : ℕ) + 1 = n - 2 := by omega
  calc iteratedDeriv n (jumpDiffusionExponent b σ Λ ν) 0
      = iteratedDeriv (n - 1 + 1) (jumpDiffusionExponent b σ Λ ν) 0 := by rw [e1]
    _ = iteratedDeriv (n - 1) (fun θ ↦ b + σ ^ 2 * θ + Λ * iteratedDeriv 1 (mgf id ν) θ) 0 :=
        iteratedDeriv_succ_of_hasDerivAt hU h1 (n - 1)
    _ = iteratedDeriv (n - 2 + 1)
        (fun θ ↦ b + σ ^ 2 * θ + Λ * iteratedDeriv 1 (mgf id ν) θ) 0 := by rw [e2]
    _ = iteratedDeriv (n - 2) (fun θ ↦ σ ^ 2 + Λ * iteratedDeriv 2 (mgf id ν) θ) 0 :=
        iteratedDeriv_succ_of_hasDerivAt hU h2 (n - 2)
    _ = iteratedDeriv (n - 3 + 1) (fun θ ↦ σ ^ 2 + Λ * iteratedDeriv 2 (mgf id ν) θ) 0 := by
        rw [e3]
    _ = iteratedDeriv (n - 3) (fun θ ↦ Λ * iteratedDeriv 3 (mgf id ν) θ) 0 :=
        iteratedDeriv_succ_of_hasDerivAt hU h3 (n - 3)
    _ = Λ * iteratedDeriv (n - 3 + 3) (mgf id ν) 0 := step (n - 3) 3
    _ = Λ * ∫ x, x ^ n ∂ν := by
        rw [show n - 3 + 3 = n from by omega]
        simp [iteratedDeriv_mgf_zero hν]

/-- **The third cumulant per unit time**: `κ‴(0) = Λ𝔼[J³]` for a jump law with exponential
moments near `0`: only the jump part of the Laplace exponent survives three derivatives. An
instance of `iteratedDeriv_jumpDiffusionExponent_zero`. -/
lemma iteratedDeriv_three_jumpDiffusionExponent_zero (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    (hν : 0 ∈ interior (integrableExpSet id ν)) :
    iteratedDeriv 3 (jumpDiffusionExponent b σ Λ ν) 0 = Λ * ∫ x, x ^ 3 ∂ν :=
  iteratedDeriv_jumpDiffusionExponent_zero b σ Λ hν (by omega)

/-- **The fourth cumulant per unit time**: `κ⁗(0) = Λ𝔼[J⁴]` for a jump law with exponential
moments near `0`: the Gaussian part has no cumulant beyond the second. An instance of
`iteratedDeriv_jumpDiffusionExponent_zero`. -/
lemma iteratedDeriv_four_jumpDiffusionExponent_zero (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    (hν : 0 ∈ interior (integrableExpSet id ν)) :
    iteratedDeriv 4 (jumpDiffusionExponent b σ Λ ν) 0 = Λ * ∫ x, x ^ 4 ∂ν :=
  iteratedDeriv_jumpDiffusionExponent_zero b σ Λ hν (by omega)

/-- **The cumulants of the log-return** are the Laplace exponent's, times the time:
`κⱼ(Y_τ) = κⱼτ`, from `cgf = κ(θ)τ` near `0`. -/
lemma iteratedDeriv_cgf_jumpDiffusionIncrementLaw (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (τ : ℝ≥0) (k : ℕ) :
    iteratedDeriv k (cgf id (jumpDiffusionIncrementLaw b σ Λ ν τ)) 0
      = iteratedDeriv k (jumpDiffusionExponent b σ Λ ν) 0 * τ := by
  rw [(cgf_id_jumpDiffusionIncrementLaw_eventuallyEq b σ Λ hν τ).iteratedDeriv_eq k,
    iteratedDeriv_mul_const_field]

/-- **The square of the log-return is square-integrable**: the log-return has moments of every
order (`integrable_pow_of_mem_interior_integrableExpSet`), here the fourth. -/
lemma memLp_two_sq_jumpDiffusionIncrementLaw (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (τ : ℝ≥0) :
    MemLp (fun y : ℝ ↦ y ^ 2) 2 (jumpDiffusionIncrementLaw b σ Λ ν τ) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have : (fun y : ℝ ↦ (y ^ 2) ^ 2) = fun y ↦ y ^ 4 := by funext y; ring
  rw [this]
  exact integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ) 4

/-- **The variance of the square of the log-return**:
`Var[Y²] = κ₄τ + (4κ₁κ₃ + 2κ₂²)τ² + 4κ₁²κ₂τ³`, with `κⱼ` the cumulants per unit time,
`κ₁ = b + Λ𝔼[J]`, `κ₂ = σ² + Λ𝔼[J²]`, `κ₃ = Λ𝔼[J³]` and `κ₄ = Λ𝔼[J⁴]` (moments from cumulants,
`integral_pow_succ_eq_sum_iteratedDeriv_cgf`). The leading term is linear in `τ`: it is the fourth
cumulant of the compound-Poisson part, `Λ𝔼[J⁴]τ`. -/
theorem variance_sq_jumpDiffusionIncrementLaw (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (τ : ℝ≥0) :
    Var[fun y ↦ y ^ 2; jumpDiffusionIncrementLaw b σ Λ ν τ]
      = Λ * (∫ x, x ^ 4 ∂ν) * τ
        + (4 * (b + Λ * ∫ x, x ∂ν) * (Λ * ∫ x, x ^ 3 ∂ν)
          + 2 * (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) ^ 2) * τ ^ 2
        + 4 * (b + Λ * ∫ x, x ∂ν) ^ 2 * (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * τ ^ 3 := by
  set μ := jumpDiffusionIncrementLaw b σ Λ ν τ with hμ
  have hY : 0 ∈ interior (integrableExpSet id μ) :=
    zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ
  have c1 : iteratedDeriv 1 (cgf id μ) 0 = (b + Λ * ∫ x, x ∂ν) * τ := by
    rw [hμ, iteratedDeriv_cgf_jumpDiffusionIncrementLaw b σ Λ hν τ 1, iteratedDeriv_one,
      deriv_jumpDiffusionExponent_zero b σ Λ hν]
  have c2 : iteratedDeriv 2 (cgf id μ) 0 = (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * τ := by
    rw [hμ, iteratedDeriv_cgf_jumpDiffusionIncrementLaw b σ Λ hν τ 2,
      iteratedDeriv_two_jumpDiffusionExponent_zero b σ Λ hν]
  have c3 : iteratedDeriv 3 (cgf id μ) 0 = (Λ * ∫ x, x ^ 3 ∂ν) * τ := by
    rw [hμ, iteratedDeriv_cgf_jumpDiffusionIncrementLaw b σ Λ hν τ 3,
      iteratedDeriv_three_jumpDiffusionExponent_zero b σ Λ hν]
  have c4 : iteratedDeriv 4 (cgf id μ) 0 = (Λ * ∫ x, x ^ 4 ∂ν) * τ := by
    rw [hμ, iteratedDeriv_cgf_jumpDiffusionIncrementLaw b σ Λ hν τ 4,
      iteratedDeriv_four_jumpDiffusionExponent_zero b σ Λ hν]
  have r0 := integral_pow_succ_eq_sum_iteratedDeriv_cgf hY 0
  have r1 := integral_pow_succ_eq_sum_iteratedDeriv_cgf hY 1
  have r2 := integral_pow_succ_eq_sum_iteratedDeriv_cgf hY 2
  have r3 := integral_pow_succ_eq_sum_iteratedDeriv_cgf hY 3
  norm_num [Finset.sum_range_succ, Nat.choose] at r0 r1 r2 r3
  rw [iteratedDeriv_one] at c1
  simp only [c1, c2, c3, c4] at r0 r1 r2 r3
  simp only [r0] at r1 r2 r3
  simp only [r1] at r2 r3
  simp only [r2] at r3
  rw [variance_eq_sub (memLp_two_sq_jumpDiffusionIncrementLaw b σ Λ hν τ)]
  simp only [Pi.pow_apply]
  have e4 : ∫ y, ((y ^ 2) ^ 2) ∂μ = ∫ y, y ^ 4 ∂μ := by
    congr 1; funext y; ring
  rw [e4, r3, r1]
  ring

end MathFinLib
