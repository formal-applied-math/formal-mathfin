/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The mean and variance of the Vasicek short rate

The Vasicek equation `dr_t = κ (θ − r_t) dt + σ dB_t` has the solution

  `r_t = r_0 · e^{−κt} + θ · (1 − e^{−κt}) + σ · ∫_0^t e^{−κ(t−s)} dB_s`,

so that `r_t ~ N( r_0 · e^{−κt} + θ · (1 − e^{−κt}), σ² · (1 − e^{−2κt}) / (2κ) )`.

This file names the mean, the variance and the terminal rate as a function of a standard normal `Z`,
with their elementary properties. The mean is also the solution of the equation without noise,
`m' = κ (θ − m)`: it reverts to `θ`, and after the half-life `log 2 / κ` its gap from `θ` has
halved. The law is derived in `Models/Rates/VasicekSDEGaussian.lean`
(`vasicekShortRate_hasLaw_gaussian`), and the equation is proved in
`Models/Rates/GaussianShortRateSDE.lean` (`isScalarSDESolution_gaussRatePath`).

## Main definitions

* `vasicekSDEMean`: the Vasicek mean `r_0 · e^{−κt} + θ · (1 − e^{−κt})`.
* `vasicekSDEVariance`: the Vasicek variance `σ² · (1 − e^{−2κt}) / (2κ)`.
* `vasicekSDETerminal`: the terminal short rate `mean + √var · Z` as a function of `Z ~ N(0, 1)`.
* `meanReversionHalfLife`: the half-life `log 2 / κ` of mean reversion at rate `κ`.

## Main results

* `vasicekSDE_variance_pos`: positivity of variance for `κ ≠ 0`, `σ ≠ 0`.
* `vasicekSDE_mean_at_zero`: `r_t = r_0` at `t = 0`.
* `hasDerivAt_vasicekSDEMean`: the mean solves `m' = κ (θ − m)`.
* `tendsto_vasicekSDEMean_atTop`: for `κ > 0` the mean tends to `θ`.
* `vasicekSDEMean_at_halfLife`: at `log 2 / κ` the gap from `θ` is half the initial one.

## References

* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]

## Tags

Vasicek model, short rate SDE, Ornstein–Uhlenbeck, terminal distribution, Gaussian short rate,
mean reversion, MSC 91G30, MSC 60H10, JEL E43
-/

@[expose] public section

namespace MathFinLib

open Real

/-- **Vasicek SDE mean**: `r_0 · e^{−κt} + θ · (1 − e^{−κt})`, that is
`θ + (r_0 − θ) e^{−κt}`. -/
noncomputable def vasicekSDEMean (r_0 θ κ t : ℝ) : ℝ :=
  r_0 * Real.exp (-(κ * t)) + θ * (1 - Real.exp (-(κ * t)))

/-- **Vasicek SDE variance**: `σ² · (1 − e^{−2κt}) / (2κ)`. The L² norm
of the deterministic integrand `e^{−κ(t−·)}` on `[0, t]` against `dB`,
via the simple-Itô isometry. -/
noncomputable def vasicekSDEVariance (σ κ t : ℝ) : ℝ :=
  σ ^ 2 * (1 - Real.exp (-(2 * κ * t))) / (2 * κ)

/-- **Vasicek SDE terminal distribution**: with `Z ~ N(0, 1)`,
`r_t(Z) = mean + √var · Z` has the Gaussian law `N(mean, var)`. -/
noncomputable def vasicekSDETerminal
    (r_0 θ κ σ t : ℝ) (Z : ℝ) : ℝ :=
  vasicekSDEMean r_0 θ κ t + Real.sqrt (vasicekSDEVariance σ κ t) * Z

/-- **Mean at `t = 0`** equals the initial value `r_0`. -/
lemma vasicekSDE_mean_at_zero (r_0 θ κ : ℝ) :
    vasicekSDEMean r_0 θ κ 0 = r_0 := by
  unfold vasicekSDEMean
  simp

/-- **The mean solves the Vasicek equation without noise**: `m' = κ (θ − m)`. -/
theorem hasDerivAt_vasicekSDEMean (r_0 θ κ t : ℝ) :
    HasDerivAt (vasicekSDEMean r_0 θ κ) (κ * (θ - vasicekSDEMean r_0 θ κ t)) t := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-(κ * t))) (Real.exp (-(κ * t)) * -κ) t := by
    simpa using ((hasDerivAt_id t).const_mul κ).neg.exp
  refine ((h.const_mul r_0).add ((h.const_sub 1).const_mul θ)).congr_deriv ?_
  simp only [vasicekSDEMean]
  ring

/-- **Long-run mean reversion**: for `κ > 0` the mean tends to `θ` as `t → ∞`. -/
theorem tendsto_vasicekSDEMean_atTop (r_0 θ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (vasicekSDEMean r_0 θ κ) Filter.atTop (nhds θ) := by
  have he : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(κ * t))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hκ Filter.tendsto_id)
  unfold vasicekSDEMean
  simpa using (he.const_mul r_0).add ((he.const_sub 1).const_mul θ)

/-- **Half-life** of mean reversion at rate `κ`, `log 2 / κ`. It depends only on `κ`. -/
noncomputable def meanReversionHalfLife (κ : ℝ) : ℝ := Real.log 2 / κ

/-- **At the half-life** the mean has closed half the gap from `θ`. -/
theorem vasicekSDEMean_at_halfLife (r_0 θ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    vasicekSDEMean r_0 θ κ (meanReversionHalfLife κ) - θ = (r_0 - θ) / 2 := by
  have h : κ * (Real.log 2 / κ) = Real.log 2 := mul_div_cancel₀ _ hκ.ne'
  rw [vasicekSDEMean, meanReversionHalfLife, h, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- **Variance at `t = 0`** is zero (no diffusion yet). -/
lemma vasicekSDE_variance_at_zero (σ κ : ℝ) (_hκ : κ ≠ 0) :
    vasicekSDEVariance σ κ 0 = 0 := by
  unfold vasicekSDEVariance
  simp

/-- **Variance positivity** for `κ ≠ 0`, `t > 0` and `σ ≠ 0`: the numerator `1 − e^{−2κt}` and the
denominator `2κ` have the same sign. -/
lemma vasicekSDE_variance_pos (σ κ t : ℝ)
    (hκ : κ ≠ 0) (ht : 0 < t) (hσ : σ ≠ 0) :
    0 < vasicekSDEVariance σ κ t := by
  unfold vasicekSDEVariance
  have h_σ_sq_pos : 0 < σ ^ 2 := by positivity
  rcases hκ.lt_or_gt with hκ | hκ
  · have h_exp : 1 < Real.exp (-(2 * κ * t)) :=
      Real.one_lt_exp_iff.2 (by nlinarith [mul_neg_of_neg_of_pos hκ ht])
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h_σ_sq_pos (by linarith)) (by linarith)
  · have h_exp : Real.exp (-(2 * κ * t)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hκ ht])
    exact div_pos (mul_pos h_σ_sq_pos (by linarith)) (by linarith)

/-- **Variance nonnegativity** for every `κ`, `t ≥ 0` and `σ`. At `κ = 0` the closed form is
`0 / 0 = 0`, which is not the variance `σ² t` of the model. -/
lemma vasicekSDEVariance_nonneg (σ κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ vasicekSDEVariance σ κ t := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [vasicekSDEVariance]
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp [vasicekSDEVariance]
  rcases ht.lt_or_eq with ht | rfl
  · exact (vasicekSDE_variance_pos σ κ t hκ ht hσ).le
  · simp [vasicekSDEVariance]

open Filter Topology in
/-- **The long-run variance.** For `κ > 0` the closed-form Vasicek variance
`σ²(1 − e^{−2κt})/(2κ)` tends to `σ²/(2κ)` as `t → ∞` — the variance of the textbook
stationary law; no stationary law is constructed here. -/
theorem tendsto_vasicekSDEVariance_atTop (σ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun t ↦ vasicekSDEVariance σ κ t) atTop (𝓝 (σ ^ 2 / (2 * κ))) := by
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * κ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  unfold vasicekSDEVariance
  simpa using ((he.const_sub 1).const_mul (σ ^ 2)).div_const (2 * κ)

end MathFinLib
