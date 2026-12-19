/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.CommonAffineTransform
public import MathFinLib.Probability.Brownian.SDE.FeynmanKacFamily
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Feynman–Kac for the Heston state

The Heston state `(t, X_t, V_t)` (clock, log-price, variance, `CommonHestonIto.hestonItoProc`) is
an `ItoProc` on `Fin 3` driven by the independent pair `(B, Z)`, with coefficients that are the
feedback of the state: drift `(1, r − q − V/2, κ(θ − V))` and diffusion matrix rows
`(0, 0)`, `(ρ√V, √(1−ρ²)√V)`, `(ξ√V, 0)`. The verification theorem `feynman_kac_family` therefore
gives the Feynman–Kac representation for a `C²` function `u(t, x, v)`, bounded for
`t ∈ [0, T]` and `v ≥ 0`, with

`∂ₜu + (r − q − v/2) ∂ₓu + κ(θ − v) ∂ᵥu + ½ v ∂ₓₓu + ρ ξ v ∂ₓᵥu + ½ ξ² v ∂ᵥᵥu − r u = 0`

on `t ∈ [0, T]`, `v ≥ 0` (the Heston generator, the correlation entering through the mixing
matrix of the family): `𝔼[e^{−rT} u(T, X_T, V_T)] = u(0, x₀, v₀)`
(`IsHestonState.feynman_kac`).

The diffusion coefficient `√v` is not Lipschitz at `v = 0`, which the verification theorem does
not need: it asks the state to be an `ItoProc`, which `IsHestonState` provides (existence is
`exists_isHestonState`, pathwise uniqueness `heston_unique_common`), and the equation only on the
region `v ≥ 0` the variance does not leave. No bound on the derivatives of `u` is assumed.

## Main results

* `IsHestonState.feynman_kac`: the Feynman–Kac representation for the Heston state.

## Scope

The verification direction (`u` is given, a `C²` function on all of `ℝ³`), discount at the rate
`r` of the parameters, deterministic start `(0, x₀, v₀)`. Not covered: the construction of `u` as
the conditional expectation, and boundary behaviour of `u` at `v = 0` beyond the equation.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6

## Tags

Heston model, stochastic volatility, Feynman–Kac formula, backward Kolmogorov equation,
verification theorem, MSC 91G20, MSC 60H30, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Heston
open MathFinLib.FilteredIto
namespace CommonAffineTransform

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.Heston.CommonHestonIto
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ}

/-- **Feynman–Kac for the Heston state (verification form).** For a Heston state `(X, V)` and a
`C²` function `u(t, x, v)` on `ℝ³`, bounded for `t ∈ [0, T]`, `v ≥ 0`, solving the Heston
generator equation (with `∂ₜu = pd u 0`, `∂ₓu = pd u 1`, `∂ᵥu = pd u 2`, `∂ₓᵥu = pd2 u 1 2`, …)

`∂ₜu + (r − q − v/2) ∂ₓu + κ(θ − v) ∂ᵥu + ½ v ∂ₓₓu + ρ ξ v ∂ₓᵥu + ½ ξ² v ∂ᵥᵥu − r u = 0`

for `t ∈ [0, T]`, `v ≥ 0`, we have `𝔼[e^{−rT} u(T, X_T, V_T)] = u(0, x₀, v₀)`. -/
theorem IsHestonState.feynman_kac {hP : IsBrownianFamily ![B, Z] ℱ μ} {T : ℝ≥0}
    {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V)
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (hZc : ∀ ω, Continuous fun t : ℝ≥0 ↦ Z t ω)
    {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {Cu : ℝ}
    (hbu : ∀ z : Fin 3 → ℝ, 0 ≤ z 0 → z 0 ≤ T → 0 ≤ z 2 → |u z| ≤ Cu)
    (hpde : ∀ z : Fin 3 → ℝ, 0 ≤ z 0 → z 0 ≤ T → 0 ≤ z 2 →
      pd u 0 z + (p.r - p.q - z 2 / 2) * pd u 1 z + p.kappa * (p.theta - z 2) * pd u 2 z
        + 1 / 2 * (z 2 * pd2 u 1 1 z + 2 * p.rho * p.xi * z 2 * pd2 u 1 2 z
          + p.xi ^ 2 * z 2 * pd2 u 2 2 z) - p.r * u z = 0) :
    ∫ ω, Real.exp (-p.r * T) * u ![(T : ℝ), X T ω, V T ω] ∂μ = u ![0, x₀, v₀] := by
  obtain ⟨Hv, Hx, hHv, hHx, heqV, heqX⟩ := hS.kernels
  have hY := hestonItoProc hP hBc hZc p hρ hS.predX hS.predV hS.contX hS.contV hHv hHx heqV heqX
  have h := feynman_kac_family hP (fun j ω ↦ by fin_cases j; exacts [hBc ω, hZc ω]) hY
    (0 : Fin 3) (fun _ _ ↦ rfl) rfl
    ![fun _ ↦ 1, fun z ↦ (p.r - p.q) - (1 / 2 : ℝ) * z 2, fun z ↦ p.kappa * (p.theta - z 2)]
    (fun i j z ↦ ![![fun _ ↦ (0 : ℝ), fun _ ↦ 0],
      ![fun z ↦ p.rho * Real.sqrt (z 2), fun z ↦ orthogonalWeight p.rho * Real.sqrt (z 2)],
      ![fun z ↦ p.xi * Real.sqrt (z 2), fun _ ↦ 0]] i j z)
    (fun i s ω ↦ by fin_cases i <;> rfl) (fun i m s ω ↦ by fin_cases i <;> fin_cases m <;> rfl)
    (fun _ ↦ rfl) (fun m z ↦ by fin_cases m <;> rfl) {z | 0 ≤ z 0 ∧ z 0 ≤ T ∧ 0 ≤ z 2}
    (by
      filter_upwards [hS.nonneg] with ω h s hs
      exact ⟨s.2, by exact_mod_cast hs, h s hs⟩)
    (r := p.r) hu (fun z hz ↦ hbu z hz.1 hz.2.1 hz.2.2)
    (fun z hz ↦ by
      have hsq : Real.sqrt (z 2) ^ 2 = z 2 := Real.sq_sqrt hz.2.2
      have hos := sq_add_orthogonalWeight_sq hρ
      have hsym : pd2 u 1 2 z = pd2 u 2 1 z := by
        have := ContDiffAt.isSymmSndFDerivAt (hu.contDiffAt (x := z))
          (by rw [minSmoothness_of_isRCLikeNormedField])
        exact this _ _
      have := hpde z hz.1 hz.2.1 hz.2.2
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
      rw [← hsym]
      linear_combination this + (1 / 2 * pd2 u 1 1 z * Real.sqrt (z 2) ^ 2) * hos
        + (1 / 2 * pd2 u 1 1 z + p.rho * p.xi * pd2 u 1 2 z
          + 1 / 2 * p.xi ^ 2 * pd2 u 2 2 z) * hsq)
  have hst : ∀ ω, (fun i ↦ hestonY X V i T ω) = ![(T : ℝ), X T ω, V T ω] := fun ω ↦ by
    funext i; fin_cases i <;> rfl
  simpa [hst, hestonY0] using h

end CommonAffineTransform
end MathFinLib.Heston
