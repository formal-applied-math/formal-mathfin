/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Rates.Vasicek
public import Mathlib.Algebra.Order.Star.Real

/-!
# The mean and variance of the Vasicek short rate

The Vasicek equation `dr_t = κ (θ − r_t) dt + σ dB_t` has the solution

  `r_t = r_0 · e^{−κt} + θ · (1 − e^{−κt}) + σ · ∫_0^t e^{−κ(t−s)} dB_s`,

so that `r_t ~ N( r_0 · e^{−κt} + θ · (1 − e^{−κt}), σ² · (1 − e^{−2κt}) / (2κ) )`.

This file names the mean, the variance and the terminal rate as a function of a standard normal `Z`,
with their elementary properties. The law is derived in `Models/Rates/VasicekSDEGaussian.lean`
(`vasicekShortRate_hasLaw_gaussian`), and the equation is proved in
`Models/Rates/GaussianShortRateSDE.lean` (`isScalarSDESolution_gaussRatePath`).

## Main definitions

* `vasicekSDEMean`: the Vasicek mean `r_0 · e^{−κt} + θ · (1 − e^{−κt})`.
* `vasicekSDEVariance`: the Vasicek variance `σ² · (1 − e^{−2κt}) / (2κ)`.
* `vasicekSDETerminal`: the terminal short rate `mean + √var · Z` as a function of `Z ~ N(0, 1)`.

## Main results

* `vasicekSDE_variance_pos`: positivity of variance for `κ > 0`, `σ ≠ 0`.
* `vasicekSDE_mean_at_zero`: `r_t = r_0` at `t = 0`.

## Tags

Vasicek model, short rate SDE, Ornstein–Uhlenbeck, terminal distribution, Gaussian short rate,
mean reversion, MSC 91G30, MSC 60H10, JEL E43
-/

@[expose] public section

namespace MathFinLib

open Real

/-- **Vasicek SDE mean**: `r_0 · e^{−κt} + θ · (1 − e^{−κt})`. Identical
to the deterministic-part closed form `vasicekDeterministic`. -/
noncomputable def vasicekSDEMean (r_0 θ κ t : ℝ) : ℝ :=
  r_0 * Real.exp (-(κ * t)) + θ * (1 - Real.exp (-(κ * t)))

/-- The SDE mean is the deterministic closed form `vasicekDeterministic`. -/
theorem vasicekSDEMean_eq_deterministic (r_0 θ κ t : ℝ) :
    vasicekSDEMean r_0 θ κ t = vasicekDeterministic r_0 θ κ t := by
  unfold vasicekSDEMean vasicekDeterministic; ring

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

/-- **Variance at `t = 0`** is zero (no diffusion yet). -/
lemma vasicekSDE_variance_at_zero (σ κ : ℝ) (_hκ : κ ≠ 0) :
    vasicekSDEVariance σ κ 0 = 0 := by
  unfold vasicekSDEVariance
  simp

/-- **Variance positivity** for positive `κ, t` and non-zero `σ`: as `2κt
> 0`, `e^{−2κt} < 1`, so the variance numerator `1 − e^{−2κt} > 0`. The
denominator `2κ > 0` and `σ² > 0` (from `σ ≠ 0`) make the whole variance
strictly positive. -/
lemma vasicekSDE_variance_pos (σ κ t : ℝ)
    (hκ : 0 < κ) (ht : 0 < t) (hσ : σ ≠ 0) :
    0 < vasicekSDEVariance σ κ t := by
  unfold vasicekSDEVariance
  have h_κt_pos : 0 < 2 * κ * t := by positivity
  have h_exp_lt : Real.exp (-(2 * κ * t)) < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from (Real.exp_zero).symm]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h_num_pos : 0 < 1 - Real.exp (-(2 * κ * t)) := by linarith
  have h_den_pos : 0 < 2 * κ := by linarith
  have h_σ_sq_pos : 0 < σ ^ 2 := by
    rw [sq]
    exact mul_self_pos.mpr hσ
  positivity

/-- **Variance nonnegativity** for `κ > 0`, `t ≥ 0`, any `σ` (no sign hypothesis on `σ`
needed, unlike `vasicekSDE_variance_pos`'s strict form). -/
lemma vasicekSDEVariance_nonneg (σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ vasicekSDEVariance σ κ t := by
  unfold vasicekSDEVariance
  have : Real.exp (-(2 * κ * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  positivity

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
