/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The derivative of a simulated mean in the start, along the same paths

Under the pricing measure of a local volatility model the asset solves `dS = r S dt + a(t, S) dB`,
where `a(t, S)` is `S` times the local volatility. In general there is no closed formula for
`e^{-r T} E[g(S_T)]`, so this mean is computed by simulation. A desk also needs its derivative in
the start `S_0`, the delta. To simulate the mean again from a slightly different start costs a
second run, and the difference quotient is noisy.

For smooth `a` and `g` this file shows that the delta is `e^{-r T} E[g'(S_T) Y_T]`, where `Y` is the
derivative of the asset price in its start and solves the linearised equation
`dY = r Y dt + a'(t, S) Y dB`, `Y_0 = 1`. It can be simulated along the same path, with the same
noise.

The inputs `a`, `r` and `g` are taken as given. How `a` is calibrated to option prices is not a
question here.

Limits: `a` is continuous in time and price and has bounded continuous derivatives in the price of
the orders one and two; `a(t, 0) = 0` is not asked, and `a(t, S) = S ^ β` with `0 < β < 1`, which is
not Lipschitz at zero, is excluded. The payoff `g` is differentiable with a bounded derivative, so
the payoff of a call, which has a kink, is not covered. That the mean is the price of a claim, and
that this price solves the pricing equation, is not shown here.

## Main definitions

* `IsSmoothLocalVol`: the assumption on `a`.

## Main results

* `exists_hasDerivAt_discounted_mean`: the delta along the path.
* `exists_hasDerivAt_discounted_mean_sin`: the case `a(t, S) = 2 + sin S` and `g = sin`.

## References

* [B. Dupire, *Pricing with a smile*][Dupire1994]
* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], chapter 7

## Tags

local volatility, delta, pathwise derivative, Monte Carlo, stochastic flow, MSC 91G20, MSC 91G60
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.Examples.PathwiseDelta

/-- The diffusion coefficient `a (t, S)`, the asset price times the local volatility, is continuous
and has bounded continuous derivatives in `S` of the orders one and two, on bounded intervals of
time. -/
structure IsSmoothLocalVol (a : ℝ≥0 → ℝ → ℝ) : Prop where
  continuous : Continuous (Function.uncurry a)
  contDiff : ∀ t, ContDiff ℝ 2 (a t)
  abs_deriv_le : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ S, |deriv (a t) S| ≤ K ∧ |deriv (deriv (a t)) S| ≤ K

/-- The drift `r S` of the asset under the pricing measure, with a state that has one coordinate. -/
def assetDrift (r : ℝ) : ℝ≥0 → (Unit → ℝ) → Unit → ℝ := fun _ x _ ↦ r * x ()

/-- The diffusion coefficient, with one asset and one Brownian motion. -/
def assetDiffusion (a : ℝ≥0 → ℝ → ℝ) : ℝ≥0 → (Unit → ℝ) → Unit → Unit → ℝ :=
  fun t x _ _ ↦ a t (x ())

variable {a : ℝ≥0 → ℝ → ℝ} {g : ℝ → ℝ}

/-- The equation of the asset has coefficients to which the theorems on the flow of solutions
apply. -/
theorem IsSmoothLocalVol.isTwiceDifferentiableCoeff (ha : IsSmoothLocalVol a) (r : ℝ) :
    IsTwiceDifferentiableCoeff (assetDrift r) (assetDiffusion a) := by
  have h1 : deriv (fun s ↦ r * s) = fun _ ↦ r := by ext; simp
  have h2 (t : ℝ≥0) : (deriv fun s (_ : Unit) ↦ a t s) = fun s _ ↦ deriv (a t) s :=
    deriv_const_unit ((ha.contDiff t).differentiable two_ne_zero)
  have h3 (t : ℝ≥0) : (deriv fun s (_ : Unit) ↦ deriv (a t) s) = fun s _ ↦ deriv (deriv (a t)) s :=
    deriv_const_unit (((contDiff_succ_iff_deriv (n := 1)).1 (ha.contDiff t)).2.2.differentiable
      one_ne_zero)
  refine isTwiceDifferentiableCoeff_scalar (b := fun _ s ↦ r * s) (σ := fun t s _ ↦ a t s)
    (by unfold Function.uncurry; fun_prop) (.of_eval fun _ ↦ ha.continuous.measurable)
    (fun _ ↦ by fun_prop) (fun t ↦ contDiff_pi.2 fun _ ↦ ha.contDiff t) (fun T ↦ ?_) (fun T ↦ ?_)
    fun T ↦ ?_
  · obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      (f := fun t ↦ a t 0) (ha.continuous.comp (by fun_prop :
        Continuous fun t : ℝ≥0 ↦ (t, (0 : ℝ)))).continuousOn
    refine ⟨max 0 K, fun t ht ↦ ⟨by simp, ?_⟩⟩
    rw [pi_norm_const]
    exact (hK t ⟨zero_le, ht⟩).trans (le_max_right _ _)
  · obtain ⟨K, hK⟩ := ha.abs_deriv_le T
    refine ⟨max |r| K, fun t ht x ↦ ⟨?_, ?_⟩⟩
    · rw [h1]
      exact le_max_left _ _
    · rw [h2, pi_norm_const]
      exact (hK t ht x).1.trans (le_max_right _ _)
  · obtain ⟨K, hK⟩ := ha.abs_deriv_le T
    refine ⟨max 0 K, fun t ht x ↦ ⟨by rw [h1]; simp, ?_⟩⟩
    rw [h2, h3, pi_norm_const]
    exact (hK t ht x).2.trans (le_max_right _ _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- **The delta along the path.** On every space with a Brownian motion whose filtration contains
the null sets there are a flow `X` of asset prices, `X S` starting at `S`, and its linearised flow
`Y`, such that the derivative of `e^{-r T} E[g (X_T)]` in the start is `E[e^{-r T} g' (X_T) Y_T]`,
at every start `S`. -/
theorem exists_hasDerivAt_discounted_mean (ha : IsSmoothLocalVol a) (r : ℝ) (T : ℝ≥0)
    (hg : Differentiable ℝ g) {A : ℝ} (hgA : ∀ s, |deriv g s| ≤ A) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ X Y, IsSDEFlow hB (assetDrift r) (assetDiffusion a) X ∧
      IsTangentFlow hB (assetDrift r) (assetDiffusion a) X Y ∧ ∀ S,
        HasDerivAt (fun s ↦ Real.exp (-(r * T)) * ∫ ω, g (X (fun _ ↦ s) ω T ()) ∂μ)
          (∫ ω, Real.exp (-(r * T))
            * (deriv g (X (fun _ ↦ S) ω T ()) * Y (fun _ ↦ S) ω T 1 ()) ∂μ) S := by
  have hc := ha.isTwiceDifferentiableCoeff r
  obtain ⟨X, Y, hX, hY, -⟩ := hc.isHolderDifferentiableCoeff.exists_isSDEFlow_hasFDerivAt h0 hB hBc
  refine ⟨X, Y, hX, hY, fun S ↦ ?_⟩
  rw [integral_const_mul]
  exact (hY.hasDerivAt_integral_comp hX.solves (fun x ↦ ae_of_all _ (hX.start x))
    hc.toIsDifferentiableCoeff hBc hg hgA T S).const_mul _

/-- The coefficient `2 + sin S` satisfies the assumption. It does not vanish at `S = 0`, so the
price may become negative, as in the model of Bachelier. -/
theorem isSmoothLocalVol_two_add_sin : IsSmoothLocalVol fun _ S ↦ 2 + Real.sin S where
  continuous := by unfold Function.uncurry; fun_prop
  contDiff _ := contDiff_const.add Real.contDiff_sin
  abs_deriv_le _ := ⟨1, fun t _ S ↦ by
    have h1 : deriv (fun S : ℝ ↦ 2 + Real.sin S) = Real.cos := by ext; simp
    rw [h1, Real.deriv_cos']
    exact ⟨Real.abs_cos_le_one S, by simpa using Real.abs_sin_le_one S⟩⟩

/-- The delta along the path for `a (t, S) = 2 + sin S` and the payoff `sin S`. -/
theorem exists_hasDerivAt_discounted_mean_sin (r : ℝ) (T : ℝ≥0) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ X Y, IsSDEFlow hB (assetDrift r) (assetDiffusion fun _ S ↦ 2 + Real.sin S) X ∧
      IsTangentFlow hB (assetDrift r) (assetDiffusion fun _ S ↦ 2 + Real.sin S) X Y ∧ ∀ S,
        HasDerivAt (fun s ↦ Real.exp (-(r * T)) * ∫ ω, Real.sin (X (fun _ ↦ s) ω T ()) ∂μ)
          (∫ ω, Real.exp (-(r * T))
            * (Real.cos (X (fun _ ↦ S) ω T ()) * Y (fun _ ↦ S) ω T 1 ()) ∂μ) S := by
  simpa only [Real.deriv_sin] using exists_hasDerivAt_discounted_mean isSmoothLocalVol_two_add_sin r
    T Real.differentiable_sin (A := 1) (fun s ↦ by simpa using Real.abs_cos_le_one s) h0 hB hBc

end MathFinLib.Examples.PathwiseDelta
