/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoFormulaAdaptedTD

/-! # Feynman–Kac for a diffusion with variable coefficients

Let `X = x₀ + ∫ b ds + ∫ σ dB` be an Itô process (`adaptedItoProcess`) whose coefficient
processes are the feedback of the state, `b_s = b(s, X_s)` and `σ_s = σ(s, X_s)`: the strong
solution of `dX = b(t, X) dt + σ(t, X) dB`, with `b` and `σ` any functions of time and space (a
local-volatility generator is `σ(t, x) = x · σ_loc(t, x)`, `b(t, x) = r x`). If `u` solves the
backward parabolic equation

`∂_t u + b(t, x) ∂_x u + ½ σ(t, x)² ∂_xx u − r u = 0`

on `[0, ∞) × ℝ`, with `u`, `∂_t u`, `∂_x u`, `∂_xx u` bounded and continuous, and `r ≥ 0`, then
`e^{−rt} u(t, X_t)` has no drift: Itô's formula for `f(t, x) = e^{−rt} u(t, x) `
(`ito_formula_adapted_td_against`) leaves the stochastic integral of the bounded predictable
weight `f_x(s, X_s)`, which is centred. The discounted value is therefore constant in
expectation, and

`𝔼[e^{−rT} u(T, X_T)] = u(0, x₀)`.

With the terminal condition `u(T, ·) = g` this is the Feynman–Kac representation
`u(0, x₀) = 𝔼[e^{−rT} g(X_T)]`.

## Scope

* The equation is the verification direction: `u` is given and solves the equation. That the
  function `(t, x) ↦ 𝔼[e^{−r(T−t)} g(X_T) | X_t = x]` is itself a solution is not proved here;
  `FeynmanKacHeatEquation` proves it for the heat kernel.
* The starting point is time `0` and a deterministic `x₀`. A start at time `t₀` is the same
  theorem for the shifted data `σ(t₀ + ·, ·)`, `b(t₀ + ·, ·)`, `u(t₀ + ·, ·)` and a Brownian
  motion restarted at `t₀`; the conditional form `𝔼[· | X_t = x]` is not stated.
* One state variable. Several state variables driven by a Brownian family, Heston among them,
  are `FilteredIto.CommonIto.feynman_kac_family` (`FeynmanKacFamily.lean`), which needs no bound
  on the derivatives of `u`; this file's adapted Itô process is not yet an `ItoProc` of a
  one-member family, so the scalar case is not derived from it.
* The rate `r` is a constant `≥ 0`; a state-dependent rate needs the discount as a second
  process.
* The coefficient processes are bounded, adapted and have every path continuous, as in
  `ito_formula_adapted_td_against`, and `X` must be the process built from them. That a
  Lipschitz `(b, σ)` has such a solution is `FilteredIto.exists_continuous_lipschitz_sde`, whose
  solution is continuous only almost surely and for coefficients not depending on time; the
  bridge from it to the hypotheses here is not made.
* `u` is `C^{1,2}` on all of `ℝ × ℝ` (the formula of `ItoFormulaAdaptedTD` takes the partials
  everywhere), bounded together with `∂_t u`, `∂_x u`, `∂_xx u` for `t ≥ 0`, and jointly
  continuous. The growth condition is boundedness, not the polynomial growth of the textbook.

## Main results

* `expectation_discounted_eq_of_pde`: under the equation above,
  `𝔼[e^{−rT} u(T, X_T)] = u(0, x₀)`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 8.2.1

## Tags

Feynman–Kac formula, backward Kolmogorov equation, parabolic PDE, local volatility,
Itô process, verification theorem, MSC 60H30, MSC 35K10, JEL C02
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.ItoFormulaAdapted MathFinLib.ItoIntegralProcessGeneral
  MathFinLib.ItoIntegralAgainstMartingale MathFinLib.StochasticIntegralCharacterisation
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib.FeynmanKacDiffusion

/-- The discount factor `e^{−rt}` is at most `1` for `r, t ≥ 0`, so it keeps a bound. -/
theorem abs_exp_mul_le {r t y C : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hy : |y| ≤ C) :
    |Real.exp (-r * t) * y| ≤ C := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg y)
    (Real.exp_le_one_iff.2 (by nlinarith))).trans hy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **Feynman–Kac for a diffusion with variable coefficients (verification form).** Let
`X = x₀ + ∫ b ds + ∫ σ dB` be the Itô process (`adaptedItoProcess`) of bounded, adapted,
path-continuous coefficient processes, which are the feedback of the state:
`b s ω = bf s (X s ω)` and `σ s ω = σf s (X s ω)`. If `u` is `C^{1,2}` with `∂_t u`, `∂_x u`,
`∂_xx u` (`u_t`, `u_x`, `u_xx`) jointly continuous, `u` and the three derivatives bounded for
`t ≥ 0`, `r ≥ 0`, and

`∂_t u + bf ∂_x u + ½ σf² ∂_xx u − r u = 0` for `t ≥ 0`,

then `𝔼[e^{−rT} u(T, X_T)] = u(0, x₀)`. Itô's formula for `e^{−rt} u(t, x)`
(`ito_formula_adapted_td_against`) reduces `e^{−rT} u(T, X_T) − u(0, x₀)` to the stochastic
integral against `M = σ●B`, which is centred. -/
theorem expectation_discounted_eq_of_pde (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    {σ : ℝ≥0 → Ω → ℝ}
    (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (σ t))
    (hcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ σ t ω) {C : ℝ} (hbdd : ∀ t ω, |σ t ω| ≤ C)
    {b : ℝ≥0 → Ω → ℝ}
    (hb_adap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (b t))
    (hb_cont : ∀ ω, Continuous fun s ↦ b s ω) {Cb : ℝ} (hb_bdd : ∀ s ω, |b s ω| ≤ Cb)
    (x₀ : ℝ) (σf bf : ℝ → ℝ → ℝ)
    (hσ : ∀ s ω, σ s ω = σf s (adaptedItoProcess T hBmeas
      (processToLp (μ := μ) T hBmeas hadap hcont hbdd) x₀ b s ω))
    (hb : ∀ s ω, b s ω = bf s (adaptedItoProcess T hBmeas
      (processToLp (μ := μ) T hBmeas hadap hcont hbdd) x₀ b s ω))
    {r : ℝ} (hr : 0 ≤ r) {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hu_t : ∀ t x, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hu_x : ∀ t x, HasDerivAt (fun y ↦ u t y) (u_x t x) x)
    (hu_xx : ∀ t x, HasDerivAt (fun y ↦ u_x t y) (u_xx t x) x)
    (hu_cont : Continuous fun p : ℝ × ℝ ↦ u p.1 p.2)
    (hu_t_cont : Continuous fun p : ℝ × ℝ ↦ u_t p.1 p.2)
    (hu_x_cont : Continuous fun p : ℝ × ℝ ↦ u_x p.1 p.2)
    (hu_xx_cont : Continuous fun p : ℝ × ℝ ↦ u_xx p.1 p.2)
    {Cu Ct C₁ C₂ : ℝ} (hbu : ∀ (t : ℝ≥0) x, |u t x| ≤ Cu) (hbt : ∀ (t : ℝ≥0) x, |u_t t x| ≤ Ct)
    (hbx : ∀ (t : ℝ≥0) x, |u_x t x| ≤ C₁) (hbxx : ∀ (t : ℝ≥0) x, |u_xx t x| ≤ C₂)
    (hpde : ∀ (t : ℝ≥0) x,
      u_t t x + bf t x * u_x t x + 1 / 2 * (σf t x ^ 2 * u_xx t x) - r * u t x = 0) :
    ∫ ω, Real.exp (-r * T) * u T (adaptedItoProcess T hBmeas
      (processToLp (μ := μ) T hBmeas hadap hcont hbdd) x₀ b T ω) ∂μ = u 0 x₀ := by
  set φ := processToLp (μ := μ) T hBmeas hadap hcont hbdd
  -- the discounted function and its partials
  set f : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-r * t) * u t x with hf
  have hE (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * -r) t :=
    ((hasDerivAt_id' t).const_mul (-r)).exp.congr_deriv (by simp)
  have hEc : Continuous fun p : ℝ × ℝ ↦ Real.exp (-r * p.1) := by fun_prop
  have hft (t x : ℝ) : HasDerivAt (fun s ↦ f s x)
      (Real.exp (-r * t) * (u_t t x - r * u t x)) t :=
    ((hE t).mul (hu_t t x)).congr_deriv (by ring)
  have hfx (t x : ℝ) : HasDerivAt (fun y ↦ f t y) (Real.exp (-r * t) * u_x t x) x :=
    (hu_x t x).const_mul _
  have hfxx (t x : ℝ) : HasDerivAt (fun y ↦ Real.exp (-r * t) * u_x t y)
      (Real.exp (-r * t) * u_xx t x) x :=
    (hu_xx t x).const_mul _
  have hbt' (t : ℝ≥0) (x : ℝ) : |Real.exp (-r * t) * (u_t t x - r * u t x)| ≤ Ct + r * Cu :=
    abs_exp_mul_le hr t.2 ((abs_sub _ _).trans (add_le_add (hbt t x)
      (by rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left (hbu t x) hr)))
  have hae := ito_formula_adapted_td_against hB T hBmeas hBcont hadap hcont hbdd hb_adap hb_cont
    hb_bdd x₀ (f := f) (f_t := fun t x ↦ Real.exp (-r * t) * (u_t t x - r * u t x))
    (f_x := fun t x ↦ Real.exp (-r * t) * u_x t x)
    (f_xx := fun t x ↦ Real.exp (-r * t) * u_xx t x) hft hfx hfxx
    (hEc.mul (hu_t_cont.sub (continuous_const.mul hu_cont))) (hEc.mul hu_x_cont)
    (hEc.mul hu_xx_cont) hbt' (fun t x ↦ abs_exp_mul_le hr t.2 (hbx t x))
    (fun t x ↦ abs_exp_mul_le hr t.2 (hbxx t x))
  set X := adaptedItoProcess T hBmeas φ x₀ b
  -- the drift of the discounted process vanishes by the equation
  have hdrift (ω : Ω) : ∫ s in Set.Ioc 0 T, (Real.exp (-r * s) * (u_t s (X s ω) - r * u s (X s ω))
        + Real.exp (-r * s) * u_x s (X s ω) * b s ω
        + 1 / 2 * (Real.exp (-r * s) * u_xx s (X s ω) * σ s ω ^ 2))
      ∂ItoIntegralL2.timeMeasure = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ ?_).trans
      (by simp)
    simp only
    rw [hb s ω, hσ s ω]
    linear_combination Real.exp (-r * s) * hpde s (X s ω)
  have hXm : Measurable (X T) :=
    (((adaptedItoProcess_isStronglyPredictable hB T hBmeas hBcont φ hb_adap hb_cont hb_bdd
      x₀).stronglyAdapted T).mono ((natFiltration hBmeas).le T)).measurable
  have hfT : Integrable (fun ω ↦ f T (X T ω)) μ :=
    .of_bound ((continuous_const.mul (hu_cont.comp (continuous_const.prodMk continuous_id))
      |>.measurable.comp hXm).aestronglyMeasurable) Cu
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (abs_exp_mul_le hr T.2 (hbu T _)))
  have h0 : ∫ ω, (f T (X T ω) - f 0 x₀) ∂μ = 0 := by
    refine (integral_congr_ae hae).trans ?_
    simp only [hdrift, add_zero]
    rw [itoIntegralAgainstCLM_apply]
    exact integral_itoIntegralCLM hB T hBmeas _
  rw [integral_sub hfT (integrable_const _), integral_const] at h0
  simpa [hf, sub_eq_zero] using h0

end MathFinLib.FeynmanKacDiffusion
