/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathFin.Probability.Gaussian.FeynmanKacHeatEquation
public import MathFin.Probability.Gaussian.GaussianMoments
public import MathFin.Probability.Brownian.SDE.OUSpectral

/-!
# The OU semigroup: the heat flow in moving coordinates

The Ornstein–Uhlenbeck process `dX = -κX dt + σ dW` started at `x` has, in its Wiener
representation, the terminal value `e^{-κt}·x + σ∫₀ᵗ e^{-κ(t-s)} dB_s`: a Gaussian variable with
mean `e^{-κt}·x` and variance `σ²(1 − e^{-2κt})/(2κ)`. Its semigroup `P_t f(x) = 𝔼[f(X_t)]` is
therefore the heat flow `feynmanU` of `Probability/Gaussian/FeynmanKacHeatEquation.lean`, taken
at the OU-intrinsic time `ouVar σ κ t` and started at the moving coordinate `e^{-κt}·x`.
This file develops that semigroup: the kernel and expectation forms, the identity at time
zero, the contraction, the semigroup law, and the first rungs of the polynomial moment ladder,
with `eval_ouGen_X_pow` the action of the generator on monomials. Its derivatives, the backward
equation and the generator on the payoff are in `OUSemigroupGenerator.lean`. The polynomial side
(`ouGen`, the Hermite eigenfunctions) stays in `OUSpectral.lean`.

Junk values. `ouHeatTime κ t = (1 - e^{-2κt})/(2κ)` returns `0` at `κ = 0`, and is negative for
`t < 0` whenever `κ ≠ 0`, where it is not a variance: the statements assume `0 < κ`.
`ouSemigroup f σ κ t x` is the heat-kernel integral for `t ≠ 0`, which is junk for `t < 0`: the
statements that use the kernel assume `0 < t`. With `0 < κ`, `0 < t` and `σ ≠ 0` the variance
is positive.

The terminal variance `ouVar σ κ t` is the number `vasicekSDEVariance σ κ t` of
`Models/Rates/VasicekSDE.lean`; `ouHeatTime` is likewise the value of that file's
`vasicekKernel_integral_sq` (`Models/Rates/VasicekSDEGaussian.lean`), and the second moment
`ouSemigroup_sq_eq` is the closed form of `ouProcess_integral_sq`
(`Models/Rates/CIRSquaredOU.lean`) under its κ = k/2 parametrization. This module sits below
the `Models/` layer and cannot import these; the join is `Models/Rates/VasicekOUSemigroup.lean`
(`ouVar_eq_vasicekSDEVariance`, and `𝔼[f(r_T − θ)] = ouSemigroup f σ κ T (r₀ − θ)` for the
Vasicek short rate).

## Main definitions

* `ouHeatTime`, `ouVar`: the OU-intrinsic time `(1 - e^{-2κt})/(2κ)` and the terminal
  variance `σ²·ouHeatTime κ t`.
* `ouSemigroup`: `P_t f(x)`, equal to `f x` at `t = 0` and to the heat-kernel integral
  `feynmanU f (ouVar σ κ t) (e^{-κt}·x)` otherwise.

## Main results

* `ouSemigroup_zero`, `ouSemigroup_eq_integral`, `ouSemigroup_eq_expectation_of_hasLaw`,
  `integral_gaussianReal_shift_eq_ouSemigroup`: the identity at time zero, the kernel form, and
  the expectation form `P_t f(x) = 𝔼[f(X)]` for any `X` with the OU terminal law. The mass of
  the shifted kernel is `FeynmanKacHeatEquation.integral_heatKernel_shift_eq_one`.
* `ouVar_pos`: the terminal variance is positive for `σ ≠ 0`, `0 < κ`, `0 < t`.
* `abs_ouSemigroup_le`: `|P_t f| ≤ C` when `f` is continuous with `|f| ≤ C`, at `t > 0`;
  `integrable_bdd_mul_shift`: a continuous bounded payoff times the shifted kernel is
  integrable.
* `ouSemigroup_comp`: the semigroup law `P_{t+s} f = P_s (P_t f)` (proposition 3.5), for
  bounded continuous `f` and `s, t > 0`.
* `eval_ouGen_X_pow`: `L(xⁿ) = -nκ·xⁿ + (σ²/2)·n(n-1)·xⁿ⁻²` for every `n` (calculation 14.4).
* `ouSemigroup_id_eq`, `ouSemigroup_sq_eq`: the first two moments.

## Scope

Not proved in this file or in `OUSemigroupGenerator.lean`: the generator as a limit,
`(P_t f - f)/t → Lf`; Dynkin's formula in expectation, `P_t f(x) - f(x) = ∫₀ᵗ P_s (Lf)(x) ds`;
the moment ladder `d/dt 𝔼[Xⁿ] = -nκ·𝔼[Xⁿ] + (σ²/2)·n(n-1)·𝔼[Xⁿ⁻²]` beyond its first two rungs
(the monomials are unbounded, and the derivative results assume a bounded payoff); and the
`L²(π)` theory.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 3 (proposition 3.5,
  the semigroup law; proposition 3.6 and eq. (3.6), the backward equation), ch. 14
  (calculation 14.4, eqs. (14.1)–(14.2)).

## Tags

Ornstein–Uhlenbeck process, Markov semigroup, infinitesimal generator, backward equation,
Chapman–Kolmogorov, moment ladder, Vasicek model, mean reversion, MSC 60J60, MSC 91G30,
JEL E43
-/
@[expose] public section

namespace MathFin.OUSemigroup

open MeasureTheory ProbabilityTheory Polynomial Real FeynmanKacHeatEquation OUSpectral Filter
open scoped NNReal ENNReal Topology

/-! ### The OU time, variance and semigroup -/

/-- **The OU-intrinsic time**: `(1 - e^{-2κt})/(2κ)`. The variance of the OU noise
`σ∫₀ᵗ e^{-κ(t-s)} dB_s` divided by `σ²`, and the heat-flow time of the semigroup below.
Junk at `κ = 0` (the formula returns the `0/0` value `0`) and for `t < 0` (negative, not a
variance); every statement using it gates on `κ ≠ 0` (for the algebra) or `0 < κ` (for the
positivity). -/
noncomputable def ouHeatTime (κ t : ℝ) : ℝ := (1 - Real.exp (-(2 * κ * t))) / (2 * κ)

/-- **The OU terminal variance** `σ²·ouHeatTime κ t` — the variance of
`σ∫₀ᵗ e^{-κ(t-s)} dB_s`. For `0 < κ`, `0 < t` and `σ ≠ 0` it is positive; at `t = 0` it is `0`,
the point mass at the start. -/
noncomputable def ouVar (σ κ t : ℝ) : ℝ := σ ^ 2 * ouHeatTime κ t

/-- **The OU semigroup**: for `t ≠ 0`, `P_t f(x) = feynmanU f (ouVar σ κ t) (e^{-κt}·x)` — the
heat flow at the OU-intrinsic time started at the moving coordinate `e^{-κt}·x`; at `t = 0`
it is `f x`, the identity (`ouSemigroup_zero`). It is `𝔼[f(X_t)]` for any variable carrying
the OU terminal law (`ouSemigroup_eq_expectation_of_hasLaw`); that the process itself carries
that law is recorded in `Models/Rates/VasicekSDEGaussian.lean`. For `t < 0`, `κ = 0` or
`σ = 0` the kernel
representation is junk (at `σ = 0` the variance is `0`, and the kernel form there is not the
deterministic flow): the statements gate on `σ ≠ 0`, `0 < κ`, `0 < t`. -/
noncomputable def ouSemigroup (f : ℝ → ℝ) (σ κ t x : ℝ) : ℝ :=
  if t = 0 then f x else feynmanU f (ouVar σ κ t) (Real.exp (-(κ * t)) * x)

/-- The identity of the semigroup: `P_0 f = f`. -/
theorem ouSemigroup_zero (f : ℝ → ℝ) (σ κ x : ℝ) : ouSemigroup f σ κ 0 x = f x := by
  simp [ouSemigroup]

/-- The kernel form of the semigroup for `t > 0`:
`P_t f(x) = ∫ y, f y · K(ouVar σ κ t, y - e^{-κt}x)`. -/
theorem ouSemigroup_eq_integral (f : ℝ → ℝ) (σ κ t x : ℝ) (ht : 0 < t) :
    ouSemigroup f σ κ t x
      = ∫ y, f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume := by
  simp [ouSemigroup, ht.ne', feynmanU]

/-- The OU variance is positive for `σ ≠ 0`, `0 < κ`, `0 < t`. -/
theorem ouVar_pos {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) : 0 < ouVar σ κ t := by
  have h1 : (0 : ℝ) < 1 - Real.exp (-(2 * κ * t)) := by
    have h2 : Real.exp (-(2 * κ * t)) < 1 :=
      Real.exp_lt_one_iff.mpr
        (by have h3 := mul_pos hκ ht; nlinarith)
    linarith
  unfold ouVar ouHeatTime
  positivity

/-- The shifted heat kernel is the Gaussian density at mean `m`: for `0 < v`,
`K(v, y - m) = gaussianPDFReal m v y`. -/
private lemma heatKernel_shift_eq_gaussianPDFReal {v : ℝ} (hv : 0 < v) (m y : ℝ) :
    heatKernel v (y - m) = gaussianPDFReal m v.toNNReal y := by
  simp only [heatKernel, gaussianPDFReal_def, Real.coe_toNNReal _ hv.le]

/-! ### The expectation form: `P_t f(x) = 𝔼[f(X_t)]` -/

/-- **The expectation form against the terminal law.** Let `X` carry the OU terminal law
`N(e^{-κt}·x, ouVar σ κ t)` under `μ`, on a measure space `(Ω, μ)`. Then it integrates like
the semigroup: `∫ f(X) ∂μ = P_t f(x)` for `f` continuous. This is the bridge
from the kernel representation to the process: the Wiener-representation terminal value
`e^{-κt}·x + σ∫₀ᵗ e^{-κ(t-s)} dB_s` has exactly this Gaussian law, so its expectation is
`P_t f(x)`. Junk edge: `f` carries no growth bound, and for a continuous `f` whose integral
does not exist, both sides are the Bochner integral's default `0`. -/
theorem ouSemigroup_eq_expectation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ}
    (hfc : Continuous f) {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)
    (hX : HasLaw X (gaussianReal (Real.exp (-(κ * t)) * x) (ouVar σ κ t).toNNReal) μ) :
    ∫ ω, f (X ω) ∂μ = ouSemigroup f σ κ t x := by
  have hpos : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hY := gaussianReal_sub_const hX (Real.exp (-(κ * t)) * x)
  rw [sub_self] at hY
  have key : ∫ ω : Ω, f (X ω) ∂μ
      = ∫ ω : Ω, f (Real.exp (-(κ * t)) * x
          + (X ω - Real.exp (-(κ * t)) * x)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp
  rw [ouSemigroup, ite_eq_right ht.ne', key]
  exact (feynmanU_eq_integral_of_map
    (B := fun (_ : ℝ) (ω : Ω) ↦ X ω - Real.exp (-(κ * t)) * x)
    (t := ouVar σ κ t) hY.aemeasurable hY.map_eq hfc hpos (Real.exp (-(κ * t)) * x)).symm

/-- **The canonical instance** of the expectation form: the integration is against the
Gaussian measure itself, and `∫ w, f(e^{-κt}·x + w) ∂N(0, ouVar σ κ t) = P_t f(x)` — the
identity the variable `X_t = e^{-κt}·x + W`, `W ~ N(0, ouVar σ κ t)`, makes concrete. That
`X_t` has the OU terminal law under this measure is not recorded here. -/
theorem integral_gaussianReal_shift_eq_ouSemigroup (f : ℝ → ℝ) (hfc : Continuous f)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ∫ w, f (Real.exp (-(κ * t)) * x + w) ∂(gaussianReal 0 (ouVar σ κ t).toNNReal)
      = ouSemigroup f σ κ t x := by
  rw [ouSemigroup, ite_eq_right ht.ne']
  exact (feynmanU_eq_integral_of_map (B := fun (s : ℝ) (w : ℝ) ↦ w) (t := ouVar σ κ t)
    measurable_id.aemeasurable Measure.map_id hfc (ouVar_pos hσ hκ ht)
    (Real.exp (-(κ * t)) * x)).symm

/-! ### The contraction -/

/-- A continuous bounded payoff times the shifted heat kernel is integrable (`v > 0`).
Public because both files of the semigroup need it: the contraction below, the slice
integrability of the composition proof, and the derivative integrals of
`OUSemigroupGenerator.lean`. -/
theorem integrable_bdd_mul_shift {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ}
    (hf : ∀ z, |f z| ≤ C) {v x : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ f z * heatKernel v (z - x)) volume :=
  ((integrable_heatKernel hv).comp_sub_right x).bdd_mul hfc.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf z)

/-- **The contraction.** The semigroup is a contraction on the sup norm: if `f` is
continuous with `|f| ≤ C` everywhere, then `|P_t f(x)| ≤ C` at every `t > 0` — averaging
against the (positive, mass-one) Gaussian
kernel cannot overshoot the bound. -/
theorem abs_ouSemigroup_le {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ y, |f y| ≤ C)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    |ouSemigroup f σ κ t x| ≤ C := by
  have hpos : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hC : (0 : ℝ) ≤ C := le_trans (abs_nonneg (f 0)) (hf 0)
  have hI1 : Integrable (fun y ↦ f y * heatKernel (ouVar σ κ t)
      (y - Real.exp (-(κ * t)) * x)) volume :=
    integrable_bdd_mul_shift hfc hf hpos
  have hI2 : Integrable (fun y ↦ C * heatKernel (ouVar σ κ t)
      (y - Real.exp (-(κ * t)) * x)) volume :=
    ((integrable_heatKernel hpos).comp_sub_right (Real.exp (-(κ * t)) * x)).const_mul C
  have hK : ∀ y, heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ≥ 0 :=
    fun y ↦ heatKernel_nonneg hpos _
  calc |ouSemigroup f σ κ t x|
      = |∫ y, f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume| :=
        by rw [ouSemigroup_eq_integral (ht := ht)]
    _ ≤ ∫ y, |f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, C * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume :=
        integral_mono hI1.abs hI2 (fun y ↦ by
          rw [abs_mul, abs_of_nonneg (hK y)]
          exact mul_le_mul (hf y) le_rfl (hK y) hC)
    _ = C := by
        rw [integral_const_mul, integral_heatKernel_shift_eq_one hpos, mul_one]

/-! ### The generator on polynomials (calculation 14.4, eq. (14.1)) -/

/-- **The generator on a monomial, eq. (14.1)** (calculation 14.4):
`(ouGen κ σ (Xⁿ)).eval x = -nκ·xⁿ + (σ²/2)·n(n-1)·xⁿ⁻²`, with `ouGen κ σ` the generator
`ouGenerator` on polynomials (`eval_ouGen_eq_ouGenerator`). The drift term keeps the degree and
the diffusion term lowers it by two, so the identity holds at every `n` (the coefficient
`n(n-1)` vanishes at `n ≤ 1`) and the polynomials are an invariant family: the matrix of the
generator on the polynomials of degree at most `n` is triangular with diagonal `-nκ`, the
eigenvalues that `OUSpectral.lean` reaches by the Hermite route (`ouGen_scaledHermite`). -/
theorem eval_ouGen_X_pow (κ σ : ℝ) (n : ℕ) (x : ℝ) :
    Polynomial.eval x (ouGen κ σ (Polynomial.X ^ n))
      = -(κ * (n : ℝ)) * x ^ n + σ ^ 2 / 2 * ((n : ℝ) * ((n : ℝ) - 1)) * x ^ ((n - 2 : ℕ)) := by
  rcases n with _ | k
  · rw [ouGen]
    simp
  · have e1 : ((k + 1 : ℕ) - 1 : ℕ) = k := by omega
    have e2 : ((k + 1 : ℕ) - 2 : ℕ) = k - 1 := by omega
    have h1 : (((k + 1 : ℕ) : ℝ) - 1) = ((k : ℕ) : ℝ) := by push_cast; ring
    have d1 : (Polynomial.X ^ (k + 1) : Polynomial ℝ).derivative
        = Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X ^ k := by
      rw [Polynomial.derivative_X_pow, e1]
    have d2 := Polynomial.derivative_C_mul_X_pow ((k + 1 : ℕ) : ℝ) k
    rw [ouGen, d1, d2, e2]
    have hp1 : x ^ (k + 1) = x ^ k * x := pow_succ x k
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_smul, smul_eq_mul]
    rw [h1, hp1]
    ring

/-! ### The monomial cases and the first rungs of the moment ladder (eq. (14.2)) -/

/-- The first moment against the shifted kernel: `∫ y, y · K(v, y - m) = m` — the mean of
`N(m, v)`. -/
private lemma integral_id_mul_heatKernel_shift_eq {v m : ℝ} (hv : 0 < v) :
    ∫ y, y * heatKernel v (y - m) ∂volume = m := by
  have hvN : (v.toNNReal : ℝ≥0) ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    ((integral_gaussianReal_eq_integral_smul (μ := m) (v := v.toNNReal)
      (f := fun y : ℝ ↦ y) hvN).symm.trans
      (integral_id_gaussianReal (μ := m) (v := v.toNNReal)))
  change y * heatKernel v (y - m) = gaussianPDFReal m v.toNNReal y • y
  rw [heatKernel_shift_eq_gaussianPDFReal hv m y, smul_eq_mul, mul_comm]

/-- The second moment against the shifted kernel: `∫ y, y² · K(v, y - m) = m² + v` — the
second moment of `N(m, v)`. -/
private lemma integral_sq_mul_heatKernel_shift_eq {v m : ℝ} (hv : 0 < v) :
    ∫ y, y ^ 2 * heatKernel v (y - m) ∂volume = m ^ 2 + v := by
  have hvN : (v.toNNReal : ℝ≥0) ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have h1 := integral_sq_of_hasLaw_gaussianReal (μ := gaussianReal m v.toNNReal)
    (X := (id : ℝ → ℝ)) (ProbabilityTheory.HasLaw.id)
  rw [Real.coe_toNNReal _ hv.le] at h1
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    ((integral_gaussianReal_eq_integral_smul (μ := m) (v := v.toNNReal)
      (f := fun y : ℝ ↦ y ^ 2) hvN).symm.trans h1)
  change y ^ 2 * heatKernel v (y - m) = gaussianPDFReal m v.toNNReal y • y ^ 2
  rw [heatKernel_shift_eq_gaussianPDFReal hv m y, smul_eq_mul, mul_comm]

/-- The semigroup on the identity: `P_t (fun y ↦ y) (x) = e^{-κt}·x` — the first rung of the
moment ladder (14.2): the mean decays at `κ`. -/
theorem ouSemigroup_id_eq {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ouSemigroup (fun y ↦ y) σ κ t x = Real.exp (-(κ * t)) * x := by
  rw [ouSemigroup_eq_integral (ht := ht)]
  exact integral_id_mul_heatKernel_shift_eq (ouVar_pos hσ hκ ht)

/-- The semigroup on the square: `P_t (fun y ↦ y²) (x) = (e^{-κt}·x)² + ouVar σ κ t` — the
second rung: the second moment `x₀² e^{-2κt} + (σ²/2κ)(1 - e^{-2κt})` of calculation 14.4. -/
theorem ouSemigroup_sq_eq {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ouSemigroup (fun y ↦ y ^ 2) σ κ t x
      = (Real.exp (-(κ * t)) * x) ^ 2 + ouVar σ κ t := by
  rw [ouSemigroup_eq_integral (ht := ht)]
  exact integral_sq_mul_heatKernel_shift_eq (ouVar_pos hσ hκ ht)

/-! ### The semigroup law (proposition 3.5) -/

/-- The OU variance composes like a variance: `ouVar σ κ s + e^{-2κs}·ouVar σ κ t
= ouVar σ κ (t + s)` — the deterministic bookkeeping behind Chapman–Kolmogorov. -/
private lemma ouVar_add {σ κ t s : ℝ} (hκ : κ ≠ 0) :
    ouVar σ κ s + Real.exp (-(κ * s)) ^ 2 * ouVar σ κ t = ouVar σ κ (t + s) := by
  unfold ouVar ouHeatTime
  have hexp : Real.exp (-(2 * κ * (t + s)))
      = Real.exp (-(2 * κ * s)) * Real.exp (-(2 * κ * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have he2 : Real.exp (-(κ * s)) ^ 2 = Real.exp (-(κ * s * 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he2]
  field_simp
  ring

/-- **The scaled heat-kernel convolution** (the Chapman–Kolmogorov kernel identity for the
moving coordinate): for `0 < a`, `0 < b`, `0 < β`,
`∫ z, K(a, w - βz)·K(b, z - m) dz = K(β²b + a, w - βm)` — the density of `N(βm, β²b + a)`,
the law of `β·N(m, b) + N(0, a)`. The pointwise identity is the completing of the square: the
product of the two kernels equals the marginal kernel times a Gaussian density in `z`
(`K(a)(w-βz)·K(b)(z-m) = K(β²b+a)(w-βm)·pdf_{y*,s}(z)` with `s = ab/(β²b+a)`,
`y* = (βwb + am)/(β²b+a)`), and that density integrates to one. -/
private lemma heatKernel_convolution_smul {a b β w m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) :
    ∫ z, heatKernel a (w - β * z) * heatKernel b (z - m) ∂volume
      = heatKernel (β * β * b + a) (w - β * m) := by
  have hab : (0 : ℝ) < β * β * b + a := by positivity
  set sz : ℝ := a * b / (β * β * b + a) with hszdef
  set ystar : ℝ := (β * w * b + a * m) / (β * β * b + a) with hystardef
  have hsz : (0 : ℝ) < sz := by rw [hszdef]; positivity
  have hne : (sz.toNNReal : ℝ≥0) ≠ 0 := (Real.toNNReal_pos.mpr hsz).ne'
  have hcoef : (Real.sqrt (2 * Real.pi * a))⁻¹ * (Real.sqrt (2 * Real.pi * b))⁻¹
      = (Real.sqrt (2 * Real.pi * (β * β * b + a)))⁻¹ * (Real.sqrt (2 * Real.pi * sz))⁻¹ := by
    have h1 : 0 ≤ 2 * Real.pi * a := by positivity
    have h3 : 0 ≤ 2 * Real.pi * (β * β * b + a) := by positivity
    rw [← mul_inv (Real.sqrt (2 * Real.pi * a)) (Real.sqrt (2 * Real.pi * b)),
      ← mul_inv (Real.sqrt (2 * Real.pi * (β * β * b + a))) (Real.sqrt (2 * Real.pi * sz)),
      ← Real.sqrt_mul h1 (2 * Real.pi * b), ← Real.sqrt_mul h3 (2 * Real.pi * sz)]
    congr 1
    rw [hszdef]
    field_simp
  have hpt : ∀ z : ℝ, heatKernel a (w - β * z) * heatKernel b (z - m)
      = heatKernel (β * β * b + a) (w - β * m) * gaussianPDFReal ystar sz.toNNReal z := by
    intro z
    have h1 : heatKernel a (w - β * z) * heatKernel b (z - m)
        = ((Real.sqrt (2 * Real.pi * a))⁻¹ * (Real.sqrt (2 * Real.pi * b))⁻¹)
          * (Real.exp (-(w - β * z) ^ 2 / (2 * a)) * Real.exp (-(z - m) ^ 2 / (2 * b))) := by
      rw [heatKernel, heatKernel]
      ring
    have h2 : heatKernel (β * β * b + a) (w - β * m) * gaussianPDFReal ystar sz.toNNReal z
        = ((Real.sqrt (2 * Real.pi * (β * β * b + a)))⁻¹ * (Real.sqrt (2 * Real.pi * sz))⁻¹)
          * (Real.exp (-(w - β * m) ^ 2 / (2 * (β * β * b + a)))
            * Real.exp (-(z - ystar) ^ 2 / (2 * sz))) := by
      rw [heatKernel, gaussianPDFReal_def, Real.coe_toNNReal _ hsz.le]
      simp only []
      ring
    have hquad : -(w - β * z) ^ 2 / (2 * a) + (-(z - m) ^ 2 / (2 * b))
        = -(w - β * m) ^ 2 / (2 * (β * β * b + a)) + (-(z - ystar) ^ 2 / (2 * sz)) := by
      rw [hszdef, hystardef]
      have hane : a ≠ 0 := ha.ne'
      have hbne : b ≠ 0 := hb.ne'
      have habne : β * β * b + a ≠ 0 := hab.ne'
      field_simp
      ring
    rw [h1, h2, hcoef, ← Real.exp_add, ← Real.exp_add, hquad]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_gaussianPDFReal_eq_one ystar hne, mul_one]

/-- The semigroup law with the extra time added in front: `P_t (P_s f) = P_{t+s} f`. Over the
second step of length `s` (variance `ouVar σ κ s`), the first increment — variance
`ouVar σ κ t` — is scaled by `e^{-κs}` in its mean and `e^{-2κs}` in its variance:
`ouVar_add` books the variances and the scaled convolution does the integration. -/
private theorem ouSemigroup_comp_aux {f : ℝ → ℝ} {C : ℝ} (hfc : Continuous f) (hf : ∀ y, |f y| ≤ C)
    {σ κ t s x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) (hs : 0 < s) :
    ouSemigroup (fun z ↦ ouSemigroup f σ κ s z) σ κ t x = ouSemigroup f σ κ (t + s) x := by
  set vs := ouVar σ κ s with hvsdef
  set vt := ouVar σ κ t with hvtdef
  set βs := Real.exp (-(κ * s)) with hβsdef
  have hvs : 0 < vs := ouVar_pos hσ hκ hs
  have hvt : 0 < vt := ouVar_pos hσ hκ ht
  have hβs : 0 < βs := Real.exp_pos _
  have hmean : βs * (Real.exp (-(κ * t)) * x) = Real.exp (-(κ * (t + s))) * x := by
    rw [hβsdef, ← mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf
  have hvar : βs * βs * vt + vs = ouVar σ κ (t + s) := by
    rw [hvsdef, hvtdef, hβsdef, add_comm, ← pow_two]
    exact ouVar_add hκ.ne'
  have hinner : ∀ z : ℝ, ouSemigroup f σ κ s z * heatKernel vt (z - Real.exp (-(κ * t)) * x)
      = ∫ w, f w
        * (heatKernel vs (w - βs * z) * heatKernel vt (z - Real.exp (-(κ * t)) * x)) ∂volume := by
    intro z
    rw [ouSemigroup_eq_integral (ht := hs)]
    have hswap : ∫ w : ℝ, f w
      * (heatKernel vs (w - βs * z) * heatKernel vt (z - Real.exp (-(κ * t)) * x)) ∂volume
        = (∫ w : ℝ, f w * heatKernel vs (w - βs * z) ∂volume)
          * heatKernel vt (z - Real.exp (-(κ * t)) * x) := by
      rw [show (fun w : ℝ ↦ f w
        * (heatKernel vs (w - βs * z) * heatKernel vt (z - Real.exp (-(κ * t)) * x)))
          = (fun w : ℝ ↦ heatKernel vt (z - Real.exp (-(κ * t)) * x)
            • (f w * heatKernel vs (w - βs * z))) from by
        funext w
        simp only [smul_eq_mul]
        rw [← mul_assoc, mul_comm (f w * heatKernel vs (w - βs * z))
          (heatKernel vt (z - Real.exp (-(κ * t)) * x))],
        integral_smul]
      simp only [smul_eq_mul]
      ring
    rw [hswap]
  rw [ouSemigroup_eq_integral (ht := ht), integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hc1 : Continuous fun p : ℝ × ℝ ↦ p.2 - βs * p.1 := by fun_prop
  have hc2 : Continuous fun p : ℝ × ℝ ↦ p.1 - Real.exp (-(κ * t)) * x := by fun_prop
  have h1 := ((continuous_heatKernel vs).comp hc1).aestronglyMeasurable (μ := volume.prod volume)
  have h2 := ((continuous_heatKernel vt).comp hc2).aestronglyMeasurable (μ := volume.prod volume)
  have h3 := (hfc.comp (continuous_snd (X := ℝ) (Y := ℝ))).aestronglyMeasurable
    (μ := volume.prod volume)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f p.2 * (heatKernel vs (p.2 - βs * p.1)
        * heatKernel vt (p.1 - Real.exp (-(κ * t)) * x))) (volume.prod volume) := by
    refine AEStronglyMeasurable.mul h3 ?_
    exact AEStronglyMeasurable.mul h1 h2
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ f p.2 * (heatKernel vs (p.2 - βs * p.1)
        * heatKernel vt (p.1 - Real.exp (-(κ * t)) * x))) (volume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun z ↦ ?_, ?_⟩
    · refine (integrable_bdd_mul_shift (v := vs) (x := βs * z) hfc hf hvs).mul_const
        (heatKernel vt (z - Real.exp (-(κ * t)) * x)) |>.congr
        (Filter.Eventually.of_forall fun w ↦ mul_assoc _ _ _)
    · have hbound : ∀ z : ℝ, ∫ w : ℝ,
          ‖f w * (heatKernel vs (w - βs * z) * heatKernel vt (z - Real.exp (-(κ * t)) * x))‖ ∂volume
          ≤ C * heatKernel vt (z - Real.exp (-(κ * t)) * x) := by
        intro z
        have hI := (integrable_bdd_mul_shift (v := vs) (x := βs * z) hfc hf hvs).mul_const
          (heatKernel vt (z - Real.exp (-(κ * t)) * x))
        have hInorm : Integrable (fun w : ℝ ↦ ‖f w * (heatKernel vs (w - βs * z)
            * heatKernel vt (z - Real.exp (-(κ * t)) * x))‖) volume := by
          refine hI.congr (Filter.Eventually.of_forall fun w ↦ mul_assoc _ _ _) |>.abs.congr ?_
          refine Filter.Eventually.of_forall fun w ↦ ?_
          simp only [Real.norm_eq_abs]
        have hinteg : Integrable (fun w : ℝ ↦ C * (heatKernel vs (w - βs * z)
            * heatKernel vt (z - Real.exp (-(κ * t)) * x))) volume :=
          Integrable.const_mul
            (((integrable_heatKernel hvs).comp_sub_right (βs * z)).mul_const
              (heatKernel vt (z - Real.exp (-(κ * t)) * x))) C
        have hmass : ∫ w : ℝ,
            C * (heatKernel vs (w - βs * z) * heatKernel vt (z - Real.exp (-(κ * t)) * x)) ∂volume
            = C * heatKernel vt (z - Real.exp (-(κ * t)) * x) := by
          rw [integral_const_mul,
            show (fun w : ℝ ↦ heatKernel vs (w - βs * z)
                * heatKernel vt (z - Real.exp (-(κ * t)) * x))
                = (fun w : ℝ ↦ heatKernel vt (z - Real.exp (-(κ * t)) * x)
                  • heatKernel vs (w - βs * z)) from by
              funext w; simp only [smul_eq_mul, mul_comm], integral_smul, smul_eq_mul,
              integral_heatKernel_shift_eq_one hvs, mul_one]
        refine le_trans (integral_mono hInorm hinteg ?_) ?_
        · intro w
          change ‖f w * (heatKernel vs (w - βs * z) * heatKernel vt (z - Real.exp (-(κ * t)) * x))‖
            ≤ C * (heatKernel vs (w - βs * z) * heatKernel vt (z - Real.exp (-(κ * t)) * x))
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hvs _),
            abs_of_nonneg (heatKernel_nonneg hvt _)]
          exact mul_le_mul_of_nonneg_right (hf w)
            (mul_nonneg (heatKernel_nonneg hvs _) (heatKernel_nonneg hvt _))
        · rw [hmass]
      refine ((((integrable_heatKernel hvt).comp_sub_right (Real.exp (-(κ * t))
        * x)).const_mul C).mono'
        (hmeas.norm.integral_prod_right') (Filter.Eventually.of_forall ?_))
      intro z
      refine le_trans abs_integral_le_integral_abs ?_
      simpa using hbound z
  rw [integral_integral_swap hint, ouSemigroup_eq_integral (ht := add_pos ht hs)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only []
  rw [← hvar, ← hmean, integral_const_mul, ← heatKernel_convolution_smul hvs hvt hβs]

/-- **The semigroup law** (proposition 3.5): `P_{t+s} f(x) = P_s (P_t f)(x)` for bounded
continuous `f` and `s, t > 0`. This is the source's `P_{t+s} = P_s P_t`, the Markov property
written as a composition of operators. -/
theorem ouSemigroup_comp {f : ℝ → ℝ} {C : ℝ} (hfc : Continuous f) (hf : ∀ y, |f y| ≤ C)
    {σ κ t s x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) (hs : 0 < s) :
    ouSemigroup f σ κ (t + s) x = ouSemigroup (fun z ↦ ouSemigroup f σ κ t z) σ κ s x := by
  rw [show ouSemigroup f σ κ (t + s) x = ouSemigroup f σ κ (s + t) x by rw [add_comm],
    ← ouSemigroup_comp_aux hfc hf hσ hκ hs ht]

end MathFin.OUSemigroup
