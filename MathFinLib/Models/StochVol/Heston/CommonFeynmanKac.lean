/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.CommonDiscountedValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Feynman–Kac for the Heston state

For a `C²` function `u(t, x, v)`, bounded for `t ∈ [0, T]` and `v ≥ 0`, with

`∂ₜu + (r − q − v/2) ∂ₓu + κ(θ − v) ∂ᵥu + ½ v ∂ₓₓu + ρ ξ v ∂ₓᵥu + ½ ξ² v ∂ᵥᵥu − r u = 0`

on `t ∈ [0, T]`, `v ≥ 0`, the Heston state satisfies
`𝔼[e^{−rT} u(T, X_T, V_T)] = u(0, x₀, v₀)`. This is the case of a `C²` function on all of `ℝ³` of
`IsHestonState.integral_discounted_eq`, which asks less of `u`.

The diffusion coefficient `√v` is not Lipschitz at `v = 0`, which the argument does not need: the
state is an Itô process (existence is `exists_isHestonState`, pathwise uniqueness
`heston_unique_common`), and the equation is asked only on the region `v ≥ 0` the variance does
not leave. No bound on the derivatives of `u` is assumed.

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
  -- the function of time and of the pair (log-price, variance)
  let L (z : ℝ × (Fin 2 → ℝ)) : Fin 3 → ℝ := ![z.1, z.2 0, z.2 1]
  have hL : Continuous L := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    exacts [continuous_fst, (continuous_apply 0).comp continuous_snd,
      (continuous_apply 1).comp continuous_snd]
  have hline (c : ℝ) (z w : ℝ × (Fin 2 → ℝ)) : L (z + c • w) = L z + c • L w := by
    funext i
    fin_cases i <;> simp [L]
  have ht : L (1, 0) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [L]
  have hx (i : Fin 2) : L (0, Pi.single i 1) = Pi.single i.succ 1 := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [L]
  have hcomp {f : (Fin 3 → ℝ) → ℝ} {f' : (Fin 3 → ℝ) →L[ℝ] ℝ} {z w : ℝ × (Fin 2 → ℝ)}
      (hf : HasFDerivAt f f' (L z)) : HasLineDerivAt ℝ (fun z ↦ f (L z)) (f' (L w)) z w := by
    have h := hf.hasLineDerivAt (L w)
    unfold HasLineDerivAt at h ⊢
    simpa only [hline] using h
  have hdu : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hdu' : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right one_add_one_eq_two.le
  have hut (z : ℝ × (Fin 2 → ℝ)) :
      HasLineDerivAt ℝ (fun z ↦ u (L z)) (pd u 0 (L z)) z (1, 0) := by
    have h := hcomp (w := (1, 0)) (hdu (L z)).hasFDerivAt
    rwa [ht] at h
  have hux (i : Fin 2) (z : ℝ × (Fin 2 → ℝ)) :
      HasLineDerivAt ℝ (fun z ↦ u (L z)) (pd u i.succ (L z)) z (0, Pi.single i 1) := by
    have h := hcomp (w := (0, Pi.single i 1)) (hdu (L z)).hasFDerivAt
    rwa [hx] at h
  have huxx (i k : Fin 2) (z : ℝ × (Fin 2 → ℝ)) : HasLineDerivAt ℝ (fun z ↦ pd u i.succ (L z))
      (pd2 u k.succ i.succ (L z)) z (0, Pi.single k 1) := by
    have h := hcomp (w := (0, Pi.single k 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i.succ (1 : ℝ))).hasFDerivAt.comp (L z)
        ((hdu'.differentiable one_ne_zero) (L z)).hasFDerivAt)
    rwa [hx] at h
  have hc1 (j : Fin 3) : Continuous fun z ↦ pd u j (L z) :=
    ((hdu'.continuous.clm_apply continuous_const).comp hL :)
  have hc2 (j k : Fin 3) : Continuous fun z ↦ pd2 u j k (L z) :=
    ((((hdu'.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
      continuous_const).comp hL :)
  have h := hS.integral_discounted_eq hBc hZc (u := fun z ↦ u (L z))
    (u_t := fun z ↦ pd u 0 (L z)) (u_x := fun i z ↦ pd u i.succ (L z))
    (u_xx := fun i k z ↦ pd2 u k.succ i.succ (L z))
    { time := fun z _ ↦ hut z
      space := fun i z _ ↦ hux i z
      space_space := fun i k z _ ↦ huxx i k z
      continuousOn := (hu.continuous.comp hL).continuousOn
      continuousOn_time := (hc1 0).continuousOn
      continuousOn_space := fun i ↦ (hc1 _).continuousOn
      continuousOn_space_space := fun i k ↦ (hc2 _ _).continuousOn }
    (hu.continuous.comp hL).continuousOn (C := Cu)
    (fun t x v htT hv ↦ hbu _ t.2 (NNReal.coe_le_coe.mpr htT.le) hv) (fun t x v htT hv ↦ by
      have hz := hpde (L ((t : ℝ), ![x, v])) t.2 (NNReal.coe_le_coe.mpr htT.le) hv
      have hsym : pd2 u 2 1 (L ((t : ℝ), ![x, v])) = pd2 u 1 2 (L ((t : ℝ), ![x, v])) :=
        (hu.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])) _ _
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsym]
      simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz ⊢
      linear_combination hz)
  exact h

end CommonAffineTransform
end MathFinLib.Heston
