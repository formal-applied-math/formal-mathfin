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

For the Ornstein–Uhlenbeck process `dX = -κX dt + σ dW` started at `x`, in its Wiener
representation the terminal value is `e^{-κt}·x + σ∫₀ᵗ e^{-κ(t-s)} dB_s`, which is Gaussian
`N(e^{-κt}·x, ouVar σ κ t)`. The semigroup `P_t f(x) = 𝔼[f(X_t)]` is therefore the heat flow
`feynmanU` (`Probability/Gaussian/FeynmanKacHeatEquation.lean`) evaluated at the moving
coordinate: `P_t f(x) = feynmanU f (ouVar σ κ t) (e^{-κt}·x)` — the heat kernel at the moving
start point and the OU-intrinsic time. This file develops that semigroup where the polynomial
work of `OUSpectral.lean` left off (`ouGen` is defined there as a polynomial operator, and the
file records that "that `ouGen` is the OU process's infinitesimal generator" is not proved
there): it composes, contracts, tends to `f` with `(P_t f - f)/t → Lf` at `t ↓ 0`, solves the
backward equation `∂_t P_t f = L P_t f`, and its monomial cases are the first rungs of the
chapter's moment ladder.

The generator is the differential operator `Lf = -κx·f' + (σ²/2)·f''` — at polynomial level
exactly `ouGen κ σ` of `OUSpectral.lean`, and `eval_ouGen_X_pow` proves its action on monomials
(`L xⁿ = -nκ·xⁿ + (σ²/2)·n(n-1)·x^{n-2}`) for every `n`.

Junk values. `ouHeatTime κ t = (1 - e^{-2κt})/(2κ)` is junk at `κ = 0` (a `0/0` that returns
`0`) and negative for `t < 0`, where it is not a variance; the statements gate on `0 < κ` and,
where the kernel representation is used, `0 < t`, which make `ouVar σ κ t = σ²·ouHeatTime κ t`
positive when `σ ≠ 0`.

## Main definitions

* `ouHeatTime`: the OU-intrinsic time `(1 - e^{-2κt})/(2κ)`.
* `ouVar`: the terminal variance `σ²·ouHeatTime κ t`.
* `ouSemigroup`: `P_t f(x) = feynmanU f (ouVar σ κ t) (e^{-κt}·x)`.

## Main results

* `ouSemigroup_eq_integral` / `integral_gaussianReal_shift_eq_ouSemigroup` /
  `ouSemigroup_eq_expectation_of_hasLaw` — the kernel form, and the expectation form
  `P_t f(x) = 𝔼[f(X_t)]` for any `X_t` with the OU terminal law.
* `abs_ouSemigroup_le` — the contraction `|P_t f| ≤ C` on the sup norm.
* `hasDerivAt_ouSemigroup_gen` — the generator as a limit at the boundary: for `f ∈ C²_b`,
  `(P_t f(x) - f(x))/t → -κx·f'(x) + (σ²/2)·f''(x)` as `t ↓ 0`, hence `P_t f(x) → f(x)`.
* `ouSemigroup_backward_eq` — the backward equation: for `f` in the sub-Gaussian class,
  `∂_t(P_t f) = L(P_t f)` at every `t > 0`, with the space derivatives of `P_t f` computed
  from the Feynman–Kac derivatives.
* `eval_ouGen_X_pow` — the polynomial action `L xⁿ = -nκ·xⁿ + (σ²/2)·n(n-1)·x^{n-2}`
  for every `n`.
* `ouSemigroup_id_eq`, `ouSemigroup_sq_eq`, `hasDerivAt_ouSemigroup_id`,
  `hasDerivAt_ouSemigroup_sq` — the monomial cases: the mean decays at `κ` and the second
  moment solves its ladder equation `dm₂/dt = -2κ·m₂ + σ²`.

## Main results not here

The Dynkin formula with a stopping time (Theorem 3.3's `E^x[τ] < ∞` form) and the
general-diffusion generator are the open frontier node `thm:feynman-kac-variable-coefficient`;
the semigroup here is the deterministic-time, OU case. The `L²(π)` operator theory (the
stationary pairing, the spectral expansion `P_t f = Σ cₙ e^{-λₙt} φₙ`) is not touched.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 3
  (definition 3.1 and eq. (3.3), proposition 3.5 and eq. (3.5), proposition 3.6 and
  eq. (3.6), theorem 3.3), ch. 14 (calculation 14.4, eqs. (14.1)–(14.2); calculation 14.9).
* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], ch. 4.

## Tags

Ornstein–Uhlenbeck process, Markov semigroup, infinitesimal generator, backward equation,
Chapman–Kolmogorov, moment ladder, Vasicek model, mean reversion, MSC 60J60, MSC 91G30,
JEL E43
-/

@[expose] public section

namespace MathFin.OUSemigroup

open MeasureTheory ProbabilityTheory Polynomial Real FeynmanKacHeatEquation OUSpectral
open scoped NNReal ENNReal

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

/-- **The OU semigroup**: `P_t f(x) = feynmanU f (ouVar σ κ t) (e^{-κt}·x)` — the heat flow
at the OU-intrinsic time started at the moving coordinate `e^{-κt}·x`. This is
`𝔼[f(X_t)]` for the OU process started at `x` (`ouSemigroup_eq_expectation_of_hasLaw`).
At `t ≤ 0` or `κ = 0` the kernel representation is junk; the statements gate on `0 < κ`,
`0 < t`. -/
noncomputable def ouSemigroup (f : ℝ → ℝ) (σ κ t x : ℝ) : ℝ :=
  feynmanU f (ouVar σ κ t) (Real.exp (-(κ * t)) * x)

/-- The kernel form of the semigroup: `P_t f(x) = ∫ y, f y · K(ouVar σ κ t, y - e^{-κt}x)`. -/
theorem ouSemigroup_eq_integral (f : ℝ → ℝ) (σ κ t x : ℝ) :
    ouSemigroup f σ κ t x
      = ∫ y, f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume := rfl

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

/-- The shifted heat kernel has mass one: `∫ y, K(v, y - m) = 1` for `0 < v` and every `m`. -/
lemma integral_heatKernel_shift_eq_one {v m : ℝ} (hv : 0 < v) :
    ∫ y, heatKernel v (y - m) ∂volume = 1 := by
  have hvN : (v.toNNReal : ℝ≥0) ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  simp only [heatKernel_shift_eq_gaussianPDFReal hv m]
  exact integral_gaussianPDFReal_eq_one m hvN

/-! ### The expectation form: `P_t f(x) = 𝔼[f(X_t)]` -/

/-- **The expectation form against the terminal law.** Any random variable with the OU terminal
law `N(e^{-κt}·x, ouVar σ κ t)` integrates like the semigroup: `𝔼[f(X_t)] = P_t f(x)` for
`f` continuous. This is the bridge from the kernel representation to the process: the
Wiener-representation terminal value `e^{-κt}·x + σ∫₀ᵗ e^{-κ(t-s)} dB_s` has exactly this
Gaussian law, so its expectation is `P_t f(x)`. -/
theorem ouSemigroup_eq_expectation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {f : ℝ → ℝ} (hXm : Measurable X)
    (hfc : Continuous f) {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)
    (hX : HasLaw X (gaussianReal (Real.exp (-(κ * t)) * x) (ouVar σ κ t).toNNReal) μ) :
    ∫ ω, f (X ω) ∂μ = ouSemigroup f σ κ t x := by
  have hpos : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hY := gaussianReal_sub_const hX (Real.exp (-(κ * t)) * x)
  rw [sub_self] at hY
  have hYm : AEMeasurable (fun ω : Ω ↦ X ω - Real.exp (-(κ * t)) * x) μ :=
    (hXm.sub (measurable_const (a := Real.exp (-(κ * t)) * x))).aemeasurable
  have key : ∫ ω : Ω, f (X ω) ∂μ
      = ∫ ω : Ω, f (Real.exp (-(κ * t)) * x
          + (X ω - Real.exp (-(κ * t)) * x)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp
  rw [key]
  exact (feynmanU_eq_integral_of_map
    (B := fun (_ : ℝ) (ω : Ω) ↦ X ω - Real.exp (-(κ * t)) * x)
    (t := ouVar σ κ t) hYm hY.map_eq hfc hpos (Real.exp (-(κ * t)) * x)).symm

/-- **The canonical instance** of the expectation form: on the Gaussian measure itself,
`∫ w, f(e^{-κt}·x + w) ∂N(0, ouVar σ κ t) = P_t f(x)`. This discharges the hypotheses of
`ouSemigroup_eq_expectation_of_hasLaw` — the OU law class is inhabited by the canonical
Gaussian measure with `X_t = e^{-κt}·x + W`, `W ~ N(0, ouVar σ κ t)`. -/
theorem integral_gaussianReal_shift_eq_ouSemigroup (f : ℝ → ℝ) (hfc : Continuous f)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ∫ w, f (Real.exp (-(κ * t)) * x + w) ∂(gaussianReal 0 (ouVar σ κ t).toNNReal)
      = ouSemigroup f σ κ t x := by
  exact (feynmanU_eq_integral_of_map (B := fun (s : ℝ) (w : ℝ) ↦ w) (t := ouVar σ κ t)
    measurable_id.aemeasurable Measure.map_id hfc (ouVar_pos hσ hκ ht)
    (Real.exp (-(κ * t)) * x)).symm

/-! ### The contraction -/

/-- **The contraction.** The semigroup is a contraction on the sup norm: if `|f| ≤ C`
everywhere then `|P_t f(x)| ≤ C` — averaging against the (positive, mass-one) Gaussian
kernel cannot overshoot the bound. -/
theorem abs_ouSemigroup_le {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hf : ∀ y, |f y| ≤ C)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    |ouSemigroup f σ κ t x| ≤ C := by
  have hpos : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hC : (0 : ℝ) ≤ C := le_trans (abs_nonneg (f 0)) (hf 0)
  have hI1 : Integrable (fun y ↦ f y * heatKernel (ouVar σ κ t)
      (y - Real.exp (-(κ * t)) * x)) volume :=
    (((integrable_heatKernel hpos).comp_sub_right (Real.exp (-(κ * t)) * x)).mul_bdd
      hfc.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hf y)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  have hI2 : Integrable (fun y ↦ C * heatKernel (ouVar σ κ t)
      (y - Real.exp (-(κ * t)) * x)) volume :=
    ((integrable_heatKernel hpos).comp_sub_right (Real.exp (-(κ * t)) * x)).const_mul C
  have hK : ∀ y, heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ≥ 0 :=
    fun y ↦ heatKernel_nonneg hpos _
  calc |ouSemigroup f σ κ t x|
      = |∫ y, f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume| :=
        by rw [ouSemigroup_eq_integral]
    _ ≤ ∫ y, |f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, C * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume :=
        integral_mono hI1.abs hI2 (fun y ↦ by
          rw [abs_mul, abs_of_nonneg (hK y)]
          exact mul_le_mul (hf y) le_rfl (hK y) hC)
    _ = C := by
        rw [integral_const_mul, integral_heatKernel_shift_eq_one hpos, mul_one]

/-! ### The generator on polynomials (calculation 14.4, eq. (14.1)) -/

/-- **The polynomial action of the generator, eq. (14.1)** (calculation 14.4's monomial
identity): `L xⁿ = -nκ·xⁿ + (σ²/2)·n(n-1)·x^{n-2}`. The drift term preserves the degree and
the diffusion term lowers it by two, so the identity holds at every `n` (the coefficient
`n(n-1)` vanishes at `n ≤ 1`), and the family of polynomials is invariant: the matrix of
`L` on the degree-`≤ n` polynomials is triangular, with diagonal `-nκ` — the eigenvalues the
spectral route (`ouGen_scaledHermite`) reaches by a second road. -/
theorem eval_ouGen_X_pow (κ σ : ℝ) (n : ℕ) (x : ℝ) :
    Polynomial.eval x (ouGen κ σ (Polynomial.X ^ n))
      = -(κ * (n : ℝ)) * x ^ n + σ ^ 2 / 2 * ((n : ℝ) * ((n : ℝ) - 1)) * x ^ ((n - 2 : ℕ)) := by
  rcases n with _ | k
  · rw [ouGen]
    simp
  · -- n = k + 1
    have e1 : ((k + 1 : ℕ) - 1 : ℕ) = k := by omega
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
  show y * heatKernel v (y - m) = gaussianPDFReal m v.toNNReal y • y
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
  show y ^ 2 * heatKernel v (y - m) = gaussianPDFReal m v.toNNReal y • y ^ 2
  rw [heatKernel_shift_eq_gaussianPDFReal hv m y, smul_eq_mul, mul_comm]

/-- The semigroup on the identity: `P_t (fun y ↦ y) (x) = e^{-κt}·x` — the first rung of the
moment ladder (14.2): the mean decays at `κ`. -/
theorem ouSemigroup_id_eq {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ouSemigroup (fun y ↦ y) σ κ t x = Real.exp (-(κ * t)) * x := by
  rw [ouSemigroup_eq_integral]
  exact integral_id_mul_heatKernel_shift_eq (ouVar_pos hσ hκ ht)

/-- The semigroup on the square: `P_t (fun y ↦ y²) (x) = (e^{-κt}·x)² + ouVar σ κ t` — the
second rung: the second moment `x₀² e^{-2κt} + (σ²/2κ)(1 - e^{-2κt})` of calculation 14.4. -/
theorem ouSemigroup_sq_eq {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ouSemigroup (fun y ↦ y ^ 2) σ κ t x
      = (Real.exp (-(κ * t)) * x) ^ 2 + ouVar σ κ t := by
  rw [ouSemigroup_eq_integral]
  exact integral_sq_mul_heatKernel_shift_eq (ouVar_pos hσ hκ ht)

/-- The derivative of the moving coordinate `s ↦ e^{-κs}·x`. -/
private lemma hasDerivAt_exp_mul_const (κ x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ * s)) * x)
      (-(κ * Real.exp (-(κ * t)) * x)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(κ * s)) (-(κ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(κ))
  have h2 := ((Real.hasDerivAt_exp (-(κ * t))).comp t h1).mul (hasDerivAt_const (c := x) (x := t))
  simp only [Function.comp_def] at h2
  convert h2 using 1
  ring

/-- **The first ladder rung as a differential equation** (14.2's `m₁` line): the mean of the OU
flow satisfies `d/dt P_t(id) = -κ · P_t(id)` — it decays at `κ`, the slowest relaxation rate of
the ladder. -/
theorem hasDerivAt_ouSemigroup_id {σ κ x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ouSemigroup (fun y ↦ y) σ κ s x)
      (-(κ * Real.exp (-(κ * t)) * x)) t := by
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_exp_mul_const κ x t)
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
      (fun s hs ↦ ouSemigroup_id_eq hσ hκ (Set.mem_Ioi.mp hs)))

/-- **The second ladder rung as a differential equation** (14.2's `m₂` line):
`d/dt P_t(y²) = -2κ · P_t(y²) + σ²` — the second moment decays at `2κ` (rung `n` of the ladder
relaxes at `κn`) under the constant forcing `σ²` that becomes the stationary variance
`σ²/(2κ)`. -/
theorem hasDerivAt_ouSemigroup_sq {σ κ x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ouSemigroup (fun y ↦ y ^ 2) σ κ s x)
      (-(2 * κ) * ((Real.exp (-(κ * t)) * x) ^ 2 + ouVar σ κ t) + σ ^ 2) t := by
  have hu := hasDerivAt_exp_mul_const κ x t
  have hsq : HasDerivAt (fun s : ℝ ↦ (Real.exp (-(κ * s)) * x) ^ 2)
      (-(2 * κ) * (Real.exp (-(κ * t)) * x) ^ 2) t := by
    convert hu.pow 2 using 1
    ring
  have hv : HasDerivAt (fun s : ℝ ↦ ouVar σ κ s) (σ ^ 2 * Real.exp (-(2 * κ * t))) t := by
    unfold ouVar ouHeatTime
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * κ * s)))
        (-(2 * κ) * Real.exp (-(2 * κ * t))) t := by
      have h4 : HasDerivAt (fun s : ℝ ↦ -(2 * κ * s)) (-(2 * κ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(2 * κ))
      convert (Real.hasDerivAt_exp (-(2 * κ * t))).comp t h4 using 1
      · simp only [Function.comp_def]
      · ring
    have h5 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-(2 * κ * s))) / (2 * κ))
        (Real.exp (-(2 * κ * t))) t := by
      have h6 := ((hasDerivAt_const (c := (1 : ℝ)) (x := t)).sub h3).div_const (2 * κ)
      have hval : ((0 : ℝ) - -(2 * κ) * Real.exp (-(2 * κ * t))) / (2 * κ)
          = Real.exp (-(2 * κ * t)) := by
        field_simp
        ring
      rw [hval] at h6
      exact h6
    exact h5.const_mul (σ ^ 2)
  have hval : (-(2 * κ) * (Real.exp (-(κ * t)) * x) ^ 2 + σ ^ 2 * Real.exp (-(2 * κ * t)))
      = -(2 * κ) * ((Real.exp (-(κ * t)) * x) ^ 2 + ouVar σ κ t) + σ ^ 2 := by
    unfold ouVar ouHeatTime
    field_simp
    ring
  have hsum := hsq.add hv
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
    (fun s hs ↦ ouSemigroup_sq_eq hσ hκ (Set.mem_Ioi.mp hs)))

end MathFin.OUSemigroup
