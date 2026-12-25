/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.SDE.OUSemigroupGenerator
public import MathFinLib.Probability.Brownian.SDE.WeakSolution
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralGaussian
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The forward equation of the Ornstein–Uhlenbeck density

`OUSemigroupGenerator.lean` evolves payoffs backward, `∂_t P_t f = L P_t f`. This file evolves
densities forward. The transition density `p(t, y)` of `dX = -κX dt + σ dW` from a point `x` is
the Gaussian kernel at the centre `e^{-κt}·x` and variance `ouVar σ κ t`, so its time derivative
is a computation, and it is minus the space derivative of the probability flux
`J[p] = -κy·p - ∂_y(½σ²p)`.

From an initial law `μ` the density is the mixture `p_t(y) = ∫ p(t, y) dμ(x)`. Pairing it with a
payoff gives the same number as pairing the backward evolution of the payoff with `μ`. That
duality carries the backward equation to the weak forward equation
`d/dt ⟨f, p_t⟩ = ⟨Lf, p_t⟩`.

For a solution of `dX = -κX dt + σ dW` the mixture is the density of `X_t`. Variation of
constants gives `X_t = e^{-κt}X_0 + σ ∫₀ᵗ e^{-κ(t-s)} dW_s` on every path, and the two terms are
independent. So the forward equation is a statement on the laws of the solution.

## Main definitions

* `ouDensity`: the transition density from a point.
* `ouFlux`: the probability flux `J[p]`.
* `ouMarginalDensity`: the density at time `t` from an initial law.

## Main results

* `ouDensity_eq_gaussianPDFReal`: the transition density is a Gaussian density.
* `ouDensity_continuity_eq`: `∂_t p = -∂_y J[p]`; the flux is differentiable
  (`differentiable_ouFlux_ouDensity`).
* `ouDensity_forward_eq`: `∂_t p = -∂_y(-κy·p) + ½∂²_y(σ²p)`; both space derivatives of `p` exist
  (`hasDerivAt_ouDensity_y`, `hasDerivAt_ouDensity_yy`).
* `integral_mul_ouMarginalDensity`: `⟨f, p_t⟩ = ⟨P_t f, μ⟩` for a bounded measurable `f`, and
  `integral_mul_ouMarginalDensity_of_linear_growth` for `f` of linear growth.
* `integral_mul_integral_ouDensity`: the same for an initial law with a density `p₀`.
* `ouMarginalDensity_nonneg`, `integral_ouMarginalDensity`: `p_t` is nonnegative, with the mass
  of `μ`.
* `hasDerivAt_integral_mul_ouMarginalDensity`: `d/dt ⟨f, p_t⟩ = ⟨Lf, p_t⟩`.
* `ae_eq_of_solvesSDE_ou`: variation of constants for a solution.
* `hasLaw_of_solvesSDE_ou`: the law of `X_t` has the density `ouMarginalDensity`, for `t > 0`.
* `hasDerivAt_integral_comp_solvesSDE_ou`: `d/dt 𝔼[f(X_t)] = 𝔼[Lf(X_t)]`.

## Scope

The pointwise equation is for a point start. From an initial law the equation is the weak one,
against `C²` test functions bounded with their two derivatives, and the law needs a finite first
moment because `Lf` grows linearly. The statements on the process hold for every solution on a
Brownian motion with continuous paths; existence of one is
`IsLipschitzCoeff.exists_unique_solvesSDE`. Uniqueness for the forward equation is not proved.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §3.3 (eqs. (3.8) and
  (3.10), calculation 3.10 with eq. (3.11), and eq. (3.12)), at drift `-κx` and constant `σ`.

## Tags

Ornstein–Uhlenbeck process, Fokker–Planck equation, forward equation, probability flux, adjoint
generator, duality, Vasicek model, MSC 60J60, MSC 91G30, JEL E43
-/
@[expose] public section

namespace MathFinLib.OUSemigroup

open MeasureTheory ProbabilityTheory FeynmanKacHeatEquation Filter
open scoped Topology

/-! ### The density from a point -/

/-- **The transition density** of `dX = -κX dt + σ dW` from `x` at time `0` to `y` at time `t`.
Every statement assumes `σ ≠ 0`, `0 < κ` and `0 < t`; at `t = 0` the law is a point mass and has
no density. -/
noncomputable def ouDensity (σ κ x t y : ℝ) : ℝ :=
  heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)

/-- **The probability flux** of a density under the drift `-κy` and the volatility `σ`:
`J[p] = -κy·p - ∂_y(½σ²p)`, eq. (3.10). -/
noncomputable def ouFlux (κ σ : ℝ) (p : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(κ * y) * p y - deriv (fun z ↦ 1 / 2 * σ ^ 2 * p z) y

section Density

variable {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)

include hσ hκ ht

/-- The density is that of `N(e^{-κt}·x, ouVar σ κ t)`. -/
theorem ouDensity_eq_gaussianPDFReal (x y : ℝ) :
    ouDensity σ κ x t y
      = gaussianPDFReal (Real.exp (-(κ * t)) * x) (ouVar σ κ t).toNNReal y :=
  heatKernel_shift_eq_gaussianPDFReal (ouVar_pos hσ hκ ht) _ _

/-- The first space derivative of the transition density. -/
theorem hasDerivAt_ouDensity_y (x y : ℝ) :
    HasDerivAt (ouDensity σ κ x t)
      (-((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t) * ouDensity σ κ x t y) y := by
  simpa only [mul_one] using! (hasDerivAt_heatKernel_y (ouVar_pos hσ hκ ht) _).comp y
    ((hasDerivAt_id' y).sub_const (Real.exp (-(κ * t)) * x))

/-- The second space derivative of the transition density: the function differentiated is the
first derivative of `hasDerivAt_ouDensity_y`. -/
theorem hasDerivAt_ouDensity_yy (x y : ℝ) :
    HasDerivAt (fun z ↦ -((z - Real.exp (-(κ * t)) * x) / ouVar σ κ t) * ouDensity σ κ x t z)
      (ouDensity σ κ x t y * ((y - Real.exp (-(κ * t)) * x) ^ 2 - ouVar σ κ t)
        / ouVar σ κ t ^ 2) y := by
  simpa only [mul_one] using! (hasDerivAt_heatKernel_y_y (ouVar_pos hσ hκ ht) _).comp y
    ((hasDerivAt_id' y).sub_const (Real.exp (-(κ * t)) * x))

private lemma hasDerivAt_const_mul_ouDensity_y (c x y : ℝ) :
    HasDerivAt (fun z ↦ c * ouDensity σ κ x t z)
      (c * (-((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t) * ouDensity σ κ x t y)) y :=
  (hasDerivAt_ouDensity_y hσ hκ ht x y).const_mul c

private lemma hasDerivAt_drift_mul_ouDensity (x y : ℝ) :
    HasDerivAt (fun z ↦ -(κ * z) * ouDensity σ κ x t z)
      (-κ * ouDensity σ κ x t y + -(κ * y)
        * (-((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t) * ouDensity σ κ x t y)) y := by
  simpa only [mul_one] using
    ((hasDerivAt_id' y).const_mul κ).fun_neg.fun_mul (hasDerivAt_ouDensity_y hσ hκ ht x y)

private lemma hasDerivAt_ouFlux_ouDensity (x y : ℝ) :
    HasDerivAt (ouFlux κ σ (ouDensity σ κ x t))
      (-κ * ouDensity σ κ x t y + -(κ * y)
          * (-((y - Real.exp (-(κ * t)) * x) / ouVar σ κ t) * ouDensity σ κ x t y)
        - 1 / 2 * σ ^ 2 * (ouDensity σ κ x t y
          * ((y - Real.exp (-(κ * t)) * x) ^ 2 - ouVar σ κ t) / ouVar σ κ t ^ 2)) y := by
  rw [show ouFlux κ σ (ouDensity σ κ x t) = fun z ↦ -(κ * z) * ouDensity σ κ x t z
      - 1 / 2 * σ ^ 2
        * (-((z - Real.exp (-(κ * t)) * x) / ouVar σ κ t) * ouDensity σ κ x t z) from
    funext fun z ↦ by rw [ouFlux, (hasDerivAt_const_mul_ouDensity_y hσ hκ ht _ x z).deriv]]
  exact (hasDerivAt_drift_mul_ouDensity hσ hκ ht x y).fun_sub
    ((hasDerivAt_ouDensity_yy hσ hκ ht x y).const_mul _)

/-- The flux of the transition density is differentiable, so its derivative in
`ouDensity_continuity_eq` is not a default value. -/
theorem differentiable_ouFlux_ouDensity (x : ℝ) :
    Differentiable ℝ (ouFlux κ σ (ouDensity σ κ x t)) :=
  fun y ↦ (hasDerivAt_ouFlux_ouDensity hσ hκ ht x y).differentiableAt

/-- **The continuity equation** `∂_t p + ∂_y J[p] = 0`, eq. (3.11) with `L* p = -∂_y J[p]`: the
transition density changes only by what the flux carries in and out. -/
theorem ouDensity_continuity_eq (x y : ℝ) :
    HasDerivAt (fun s ↦ ouDensity σ κ x s y)
      (-deriv (ouFlux κ σ (ouDensity σ κ x t)) y) t := by
  have hv := (ouVar_pos hσ hκ ht).ne'
  have hm : HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ * s)) * x)
      (-(κ * Real.exp (-(κ * t)) * x)) t :=
    (((hasDerivAt_id' t).const_mul κ).fun_neg.exp.mul_const x).congr_deriv (by ring)
  refine (hasDerivAt_heatKernel_comp (hasDerivAt_ouVar hκ.ne') hm
    (ouVar_pos hσ hκ ht) y).congr_deriv ?_
  have hr : σ ^ 2 * Real.exp (-(2 * κ * t)) = σ ^ 2 - 2 * κ * ouVar σ κ t := by
    unfold ouVar ouHeatTime
    field_simp
    ring
  rw [(hasDerivAt_ouFlux_ouDensity hσ hκ ht x y).deriv, hr, ouDensity]
  field_simp
  ring

/-- **The forward equation** (Fokker–Planck), eqs. (3.8) and (3.11):
`∂_t p = -∂_y(-κy·p) + ½∂²_y(σ²p)`. -/
theorem ouDensity_forward_eq (x y : ℝ) :
    deriv (fun s ↦ ouDensity σ κ x s y) t
      = -deriv (fun z ↦ -(κ * z) * ouDensity σ κ x t z) y
        + 1 / 2 * deriv (deriv fun z ↦ σ ^ 2 * ouDensity σ κ x t z) y := by
  rw [(ouDensity_continuity_eq hσ hκ ht x y).deriv,
    (hasDerivAt_ouFlux_ouDensity hσ hκ ht x y).deriv,
    (hasDerivAt_drift_mul_ouDensity hσ hκ ht x y).deriv,
    show (deriv fun z ↦ σ ^ 2 * ouDensity σ κ x t z) = _ from
      funext fun z ↦ (hasDerivAt_const_mul_ouDensity_y hσ hκ ht (σ ^ 2) x z).deriv,
    ((hasDerivAt_ouDensity_yy hσ hκ ht x y).const_mul (σ ^ 2)).deriv]
  ring

omit hσ hκ ht

/-! ### The density from an initial law, and the duality -/

/-- **The density at time `t` from the initial law `μ`**: the mixture of the transition densities
over the starting point. -/
noncomputable def ouMarginalDensity (σ κ : ℝ) (μ : Measure ℝ) (t y : ℝ) : ℝ :=
  ∫ x, ouDensity σ κ x t y ∂μ

private lemma continuous_ouDensity_uncurry (σ κ t : ℝ) :
    Continuous fun q : ℝ × ℝ ↦ ouDensity σ κ q.1 t q.2 :=
  (continuous_heatKernel _).comp (by fun_prop)

private lemma ouSemigroup_eq_integral_ouDensity (g : ℝ → ℝ) (ht : 0 < t) (x : ℝ) :
    ouSemigroup g σ κ t x = ∫ y, g y * ouDensity σ κ x t y :=
  ouSemigroup_eq_integral g σ κ t x ht

include hσ hκ ht

/-- A payoff of linear growth is integrable against the transition density, with a bound that
is affine in the starting point and uniform in time. -/
private lemma integral_norm_mul_ouDensity_le {g : ℝ → ℝ} (hg : Measurable g) {a b : ℝ}
    (hb : 0 ≤ b) (h : ∀ y, |g y| ≤ a + b * |y|) (x : ℝ) :
    Integrable (fun y ↦ g y * ouDensity σ κ x t y) ∧
      ∫ y, ‖g y * ouDensity σ κ x t y‖ ≤ a + b * (1 + σ ^ 2 / (2 * κ)) + b * |x| := by
  set m := Real.exp (-(κ * t)) * x with hm
  have hv := ouVar_pos hσ hκ ht
  have hmx : |m| ≤ |x| := by
    rw [hm, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hκ ht).le))
  have hvle : ouVar σ κ t ≤ σ ^ 2 / (2 * κ) := by
    rw [ouVar, ouHeatTime, ← mul_div_assoc]
    gcongr
    exact mul_le_of_le_one_right (sq_nonneg σ) (sub_le_self _ (Real.exp_pos _).le)
  have hi0 : Integrable fun y ↦ ouDensity σ κ x t y :=
    (integrable_heatKernel hv).comp_sub_right m
  have hi2 : Integrable fun y ↦ (y - m) ^ 2 * ouDensity σ κ x t y :=
    (integrable_sq_mul_heatKernel hv).comp_sub_right m
  have h2 : ∫ y, (y - m) ^ 2 * ouDensity σ κ x t y = ouVar σ κ t := by
    have h0 := ouSemigroup_sq_eq (x := 0) hσ hκ ht
    rw [ouSemigroup_eq_integral _ _ _ _ _ ht] at h0
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at h0
    rw [← h0]
    exact integral_sub_right_eq_self (fun y ↦ y ^ 2 * heatKernel (ouVar σ κ t) y) m
  have hbound (y : ℝ) : ‖g y * ouDensity σ κ x t y‖
      ≤ (a + b * (1 + |m|)) * ouDensity σ κ x t y + b * ((y - m) ^ 2 * ouDensity σ κ x t y) := by
    have hp : 0 ≤ ouDensity σ κ x t y := heatKernel_nonneg hv _
    have hy : |y| ≤ 1 + (y - m) ^ 2 + |m| := by
      have h1 := abs_add_le (y - m) m
      rw [sub_add_cancel] at h1
      nlinarith [sq_nonneg (|y - m| - 1), sq_abs (y - m), abs_nonneg (y - m)]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hp]
    calc |g y| * ouDensity σ κ x t y
        ≤ (a + b * (1 + (y - m) ^ 2 + |m|)) * ouDensity σ κ x t y :=
          mul_le_mul_of_nonneg_right ((h y).trans (by gcongr)) hp
      _ = _ := by ring
  have henv := (hi0.const_mul (a + b * (1 + |m|))).add (hi2.const_mul b)
  have hint : Integrable fun y ↦ g y * ouDensity σ κ x t y :=
    henv.mono' (hg.aestronglyMeasurable.mul hi0.aestronglyMeasurable) (ae_of_all _ hbound)
  refine ⟨hint, (integral_mono hint.norm henv hbound).trans ?_⟩
  have h1 : ∫ y, ouDensity σ κ x t y = 1 := integral_heatKernel_shift_eq_one hv
  simp only [Pi.add_apply]
  rw [integral_add (hi0.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left hmx hb, mul_le_mul_of_nonneg_left hvle hb]

private lemma integral_mul_ouMarginalDensity_aux {g : ℝ → ℝ} (hg : Measurable g) {a b : ℝ}
    (hb : 0 ≤ b) (h : ∀ y, |g y| ≤ a + b * |y|) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x ↦ b * |x|) μ) :
    ∫ y, g y * ouMarginalDensity σ κ μ t y = ∫ x, ouSemigroup g σ κ t x ∂μ := by
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g q.2 * ouDensity σ κ q.1 t q.2)
      (μ.prod volume) :=
    ((hg.comp measurable_snd).mul
      (continuous_ouDensity_uncurry σ κ t).measurable).aestronglyMeasurable
  have hi : Integrable (fun q : ℝ × ℝ ↦ g q.2 * ouDensity σ κ q.1 t q.2) (μ.prod volume) := by
    refine (integrable_prod_iff hm).mpr
      ⟨ae_of_all _ fun x ↦ (integral_norm_mul_ouDensity_le hσ hκ ht hg hb h x).1, ?_⟩
    refine ((integrable_const (a + b * (1 + σ ^ 2 / (2 * κ)))).add hμ).mono'
      hm.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (integral_norm_mul_ouDensity_le hσ hκ ht hg hb h x).2
  simp only [ouSemigroup_eq_integral_ouDensity g ht, ouMarginalDensity, ← integral_const_mul]
  exact (integral_integral_swap hi).symm

/-- **The duality of the two equations**, eq. (3.12): `⟨f, p_t⟩ = ⟨P_t f, μ⟩` for a bounded
measurable payoff and any finite initial law. Evolve the density forward and pair it with the
payoff, or evolve the payoff backward and pair it with the initial law. -/
theorem integral_mul_ouMarginalDensity {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫ y, f y * ouMarginalDensity σ κ μ t y = ∫ x, ouSemigroup f σ κ t x ∂μ :=
  integral_mul_ouMarginalDensity_aux hσ hκ ht hf (a := C) le_rfl (by simpa using hC) (by simp)

/-- The duality for a payoff of linear growth, from an initial law with a finite first moment.
The generator of a bounded test function is such a payoff. -/
theorem integral_mul_ouMarginalDensity_of_linear_growth {f : ℝ → ℝ} (hf : Measurable f) {a b : ℝ}
    (h : ∀ y, |f y| ≤ a + b * |y|) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x ↦ |x|) μ) :
    ∫ y, f y * ouMarginalDensity σ κ μ t y = ∫ x, ouSemigroup f σ κ t x ∂μ := by
  have hb : 0 ≤ b := by
    by_contra! hb
    have h1 := mul_le_mul_of_nonpos_left (neg_le_abs ((a + 1) / b)) hb.le
    rw [mul_neg, mul_div_cancel₀ _ hb.ne] at h1
    linarith [(abs_nonneg _).trans (h ((a + 1) / b))]
  exact integral_mul_ouMarginalDensity_aux hσ hκ ht hf hb h (hμ.const_mul b)

/-- The duality in the printed form of eq. (3.12), for an initial law with a density `p₀`. -/
theorem integral_mul_integral_ouDensity {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {p₀ : ℝ → ℝ} (hp0 : ∀ x, 0 ≤ p₀ x) (hpi : Integrable p₀) :
    ∫ y, f y * ∫ x, p₀ x * ouDensity σ κ x t y = ∫ x, p₀ x * ouSemigroup f σ κ t x := by
  have := isFiniteMeasure_withDensity_ofReal hpi.2
  have hw (g : ℝ → ℝ) : ∫ x, g x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))
      = ∫ x, p₀ x * g x := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hpi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp0 _), smul_eq_mul]
  simpa only [ouMarginalDensity, hw] using integral_mul_ouMarginalDensity hσ hκ ht hf hC
    (volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x))

/-- The density from an initial law is nonnegative. -/
theorem ouMarginalDensity_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ ouMarginalDensity σ κ μ t y :=
  integral_nonneg fun _ ↦ heatKernel_nonneg (ouVar_pos hσ hκ ht) _

/-- **Conservation of probability**: the density has the mass of the initial law at every time. -/
theorem integral_ouMarginalDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫ y, ouMarginalDensity σ κ μ t y = μ.real Set.univ := by
  have h := integral_mul_ouMarginalDensity hσ hκ ht (f := fun _ ↦ 1) measurable_const
    (C := 1) (by simp) μ
  have h1 (x : ℝ) : ouSemigroup (fun _ ↦ 1) σ κ t x = 1 := by
    rw [ouSemigroup_eq_integral _ _ _ _ _ ht]
    simpa only [one_mul] using integral_heatKernel_shift_eq_one (ouVar_pos hσ hκ ht)
  simpa only [one_mul, h1, integral_const, smul_eq_mul, mul_one] using h

/-! ### The weak forward equation -/

/-- **The weak forward equation**, calculation 3.10: `d/dt ⟨f, p_t⟩ = ⟨Lf, p_t⟩` for a `C²` test
function bounded with its two derivatives, from any finite initial law with a finite first moment.
The duality moves both pairings to the initial law, where the equation is
`∂_t P_t f = P_t (Lf)`. -/
theorem hasDerivAt_integral_mul_ouMarginalDensity {f f' f'' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hf''c : Continuous f'') {C C' C'' : ℝ} (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |f' y| ≤ C')
    (hC'' : ∀ y, |f'' y| ≤ C'') {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x ↦ |x|) μ) :
    HasDerivAt (fun s ↦ ∫ y, f y * ouMarginalDensity σ κ μ s y)
      (∫ y, ouGenerator κ σ f' f'' y * ouMarginalDensity σ κ μ t y) t := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y ↦ (hf y).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun y ↦ (hf' y).continuousAt
  have hLm : Measurable (ouGenerator κ σ f' f'') := by
    unfold ouGenerator
    fun_prop
  have hb : 0 ≤ κ * C' := mul_nonneg hκ.le ((abs_nonneg _).trans (hC' 0))
  have hL (y : ℝ) : |ouGenerator κ σ f' f'' y| ≤ σ ^ 2 / 2 * C'' + κ * C' * |y| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hκ, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left (hC' y) (mul_nonneg hκ.le (abs_nonneg y)),
      mul_le_mul_of_nonneg_left (hC'' y) (by positivity : 0 ≤ σ ^ 2 / 2)]
  have hmeas {g : ℝ → ℝ} (hg : Measurable g) {s : ℝ} (hs : 0 < s) :
      AEStronglyMeasurable (fun x ↦ ouSemigroup g σ κ s x) μ := by
    simp only [ouSemigroup_eq_integral_ouDensity g hs]
    exact ((hg.comp measurable_snd).mul
      (continuous_ouDensity_uncurry σ κ s).measurable).stronglyMeasurable.integral_prod_right'
        |>.aestronglyMeasurable
  rw [integral_mul_ouMarginalDensity_of_linear_growth hσ hκ ht hLm hL hμ]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ ouSemigroup f σ κ s x)
    (F' := fun s x ↦ ouSemigroup (ouGenerator κ σ f' f'') σ κ s x)
    (bound := fun x ↦ σ ^ 2 / 2 * C'' + κ * C' * (1 + σ ^ 2 / (2 * κ)) + κ * C' * |x|)
    (Ioi_mem_nhds ht) ?_ ?_ (hmeas hLm ht) ?_ ?_ ?_).2.congr_of_eventuallyEq ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs using hmeas hfc.measurable hs
  · exact (integrable_const C).mono' (hmeas hfc.measurable ht)
      (ae_of_all _ fun x ↦ abs_ouSemigroup_le hfc.measurable hC hσ hκ ht)
  · refine ae_of_all _ fun x s hs ↦ ?_
    simp only [ouSemigroup_eq_integral_ouDensity _ (Set.mem_Ioi.mp hs)]
    exact (norm_integral_le_integral_norm _).trans
      (integral_norm_mul_ouDensity_le hσ hκ hs hLm hb hL x).2
  · exact (integrable_const _).add (hμ.const_mul _)
  · refine ae_of_all _ fun x s hs ↦ ?_
    rw [← ouSemigroup_deriv_eq_generator hf hf' hf''c hC hC' hC'' hσ hκ hs]
    exact (hasDerivAt_ouSemigroup_t hfc hC hσ hκ hs).differentiableAt.hasDerivAt
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact integral_mul_ouMarginalDensity hσ hκ hs hfc.measurable hC μ

end Density

/-! ### The law of the solution -/

open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc_eq_interval)
open MathFinLib.FilteredIto (SolvesSDE)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.FilteredIto.LocalIto
  (PathwiseSquareIntegrable localItoMod localItoMod_congr localItoMod_const_mul)
open MathFinLib.FilteredIto.CommonIto (localItoMod_one)
open MathFinLib.WienerByParts (kernelLp memLp_kernel wienerIntegralLp_kernelLp_ae_eq)
open MathFinLib.WienerIntegralL2 (wienerIntegralLp wienerIntegralLp_hasLaw_gaussian_of_integral_sq)
open scoped NNReal ENNReal

/-- **The mixture as a law**: if `X₀` has law `μ` and `Z` is an independent centred Gaussian of
variance `ouVar σ κ t`, then `e^{-κt}X₀ + Z` has the density `ouMarginalDensity`. -/
theorem map_prod_gaussianReal_eq_withDensity_ouMarginalDensity {σ κ t : ℝ} (hσ : σ ≠ 0)
    (hκ : 0 < κ) (ht : 0 < t) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (μ.prod (gaussianReal 0 (ouVar σ κ t).toNNReal)).map
        (fun q ↦ Real.exp (-(κ * t)) * q.1 + q.2)
      = volume.withDensity fun y ↦ ENNReal.ofReal (ouMarginalDensity σ κ μ t y) := by
  have hv := ouVar_pos hσ hκ ht
  have hv0 : (ouVar σ κ t).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hm : Measurable fun q : ℝ × ℝ ↦ Real.exp (-(κ * t)) * q.1 + q.2 := by fun_prop
  have hd : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (ouDensity σ κ q.1 t q.2) :=
    (continuous_ouDensity_uncurry σ κ t).measurable.ennreal_ofReal
  have hint (y : ℝ) : Integrable (fun x ↦ ouDensity σ κ x t y) μ := by
    refine (integrable_const (Real.sqrt (2 * Real.pi * ouVar σ κ t))⁻¹).mono'
      ((continuous_ouDensity_uncurry σ κ t).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ ouDensity σ κ x t y := heatKernel_nonneg hv _
    rw [Real.norm_of_nonneg h0, ouDensity_eq_gaussianPDFReal hσ hκ ht, gaussianPDFReal_def]
    refine (mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) ?_).trans_eq ?_
    · exact Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
    · rw [Real.coe_toNNReal _ hv.le]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), withDensity_apply _ hA]
  have hsec (x : ℝ) : gaussianReal 0 (ouVar σ κ t).toNNReal
        (Prod.mk x ⁻¹' ((fun q : ℝ × ℝ ↦ Real.exp (-(κ * t)) * q.1 + q.2) ⁻¹' A))
      = ∫⁻ y in A, ENNReal.ofReal (ouDensity σ κ x t y) := by
    have h1 : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ ↦ Real.exp (-(κ * t)) * q.1 + q.2) ⁻¹' A)
        = (Real.exp (-(κ * t)) * x + ·) ⁻¹' A := rfl
    rw [h1, ← Measure.map_apply (measurable_const_add _) hA, gaussianReal_map_const_add,
      zero_add, gaussianReal_apply _ hv0]
    refine lintegral_congr fun y ↦ ?_
    rw [gaussianPDF, ouDensity_eq_gaussianPDFReal hσ hκ ht]
  simp only [hsec]
  rw [lintegral_lintegral_swap hd.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [ouMarginalDensity, ofReal_integral_eq_lintegral_ofReal (hint y)
    (ae_of_all _ fun x ↦ heatKernel_nonneg hv _)]

section Solution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {σ κ : ℝ} {X : Ω → C(ℝ≥0, Unit → ℝ)}

/-- **Variation of constants** for a solution of `dX = -κX dt + σ dW`: almost surely
`X_t = e^{-κt}X_0 + σ (W_t - κ ∫₀ᵗ e^{-κ(t-s)} W_s ds)`. -/
theorem ae_eq_of_solvesSDE_ou (hW : IsFilteredPreBrownian W ℱ P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hX : SolvesSDE (IsBrownianFamily.singleton hW) (fun _ x _ ↦ -(κ * x ()))
      (fun _ _ _ _ ↦ σ) X) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, X ω t () = Real.exp (-(κ * t)) * X ω 0 ()
      + σ * (W t ω - ∫ s in (0 : ℝ)..(t : ℝ),
          κ * Real.exp (-(κ * (t - s))) * W s.toNNReal ω) := by
  have sol := hX t
  have h1 : PathwiseSquareIntegrable ℱ t fun _ _ ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hmul : PathwiseSquareIntegrable ℱ t fun _ _ ↦ σ * (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have heq : ∀ᵐ ω ∂P, ∀ s ≤ t, X ω s () = X ω 0 ()
      + (∫ u in Set.Ioc 0 s, -(κ * X ω u ()) ∂timeMeasure)
      + localItoMod hW (sol.diffusion () ()) s ω := by
    filter_upwards [sol.equation] with ω h s hs
    have h' := h s hs ()
    rw [Fintype.sum_unique] at h'
    exact h'
  filter_upwards [heq, localItoMod_congr hW hWc hmul (sol.diffusion () ())
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ (mul_one σ).symm),
    localItoMod_const_mul hW hWc σ h1 hmul, localItoMod_one hW hWc h1,
    hW.eval_zero_ae_eq_zero] with ω h0 h2 h3 h4 h5
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun s ↦ X ω s.toNNReal () := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s ↦ W s.toNNReal ω := ⟨_, rfl⟩
  have hxc : Continuous x := by
    rw [hx]
    exact (continuous_apply ()).comp ((X ω).continuous.comp continuous_real_toNNReal)
  have hwc : Continuous w := by
    rw [hw]
    exact (hWc ω).comp continuous_real_toNNReal
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun s ↦ x 0 + ∫ u in (0 : ℝ)..s, -(κ * x u) := ⟨_, rfl⟩
  have hx0 : x 0 = X ω 0 () := by simp [hx]
  have hxZ (s : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) : x s = Z s + σ * w s := by
    have hs : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hst
    have h := h0 _ hs
    rw [h2 _ hs, h3 _ hs, h4 _ hs, h5, Pi.zero_apply, sub_zero,
      timeMeasure_Ioc_eq_interval, Real.coe_toNNReal s hs0] at h
    rw [hZ]
    simp only [hx0]
    simp only [hx, hw]
    exact h
  have hZd (s : ℝ) : HasDerivAt Z (-(κ * x s)) s := by
    rw [hZ]
    exact ((hxc.const_mul κ).neg.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add _
  have hec : Continuous fun u ↦ Real.exp (κ * u) * w u := by fun_prop
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s ↦
      Real.exp (κ * s) * Z s + κ * σ * ∫ u in (0 : ℝ)..s, Real.exp (κ * u) * w u := ⟨_, rfl⟩
  have hGd (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) t) : HasDerivAt G 0 s := by
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    have he : HasDerivAt (fun u ↦ Real.exp (κ * u)) (Real.exp (κ * s) * κ) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul κ).exp
    have hI := (hec.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul (κ * σ)
    rw [hG]
    refine ((he.mul (hZd s)).add hI).congr_deriv ?_
    rw [hxZ s hs.1 hs.2]
    ring
  have hGt : G t - G 0 = 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hGd intervalIntegrable_const,
      intervalIntegral.integral_zero]
  have hZ0 : Z 0 = x 0 := by simp [hZ]
  have hI : (∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (-(κ * (t - s))) * w s)
      = κ * Real.exp (-(κ * t)) * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (κ * u) * w u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only
    rw [show -(κ * (t - u)) = -(κ * t) + κ * u by ring, Real.exp_add]
    ring
  have hG' : Real.exp (κ * t) * Z t + κ * σ * (∫ u in (0 : ℝ)..(t : ℝ), Real.exp (κ * u) * w u)
      = x 0 := by
    have h := sub_eq_zero.1 hGt
    simpa only [hG, hZ0, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
      add_zero] using h
  have he : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hxt : x t = X ω t () := by simp [hx]
  have hwt : w t = W t ω := by simp [hw]
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (-(κ * (t - s))) * W s.toNNReal ω)
      = ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (-(κ * (t - s))) * w s := by
    simp only [hw]
  rw [← hxt, ← hwt, ← hx0, hint, hI, hxZ t t.coe_nonneg le_rfl, ← hG']
  linear_combination (-(Z t)) * he

/-- **The law of the solution**: if `X` solves `dX = -κX dt + σ dW` and `X_0` has law `μ`, then
`X_t` has the density `ouMarginalDensity σ κ μ t`, for `t > 0`. The start is known at time zero,
so it is independent of the Brownian motion. -/
theorem hasLaw_of_solvesSDE_ou (hσ : σ ≠ 0) (hκ : 0 < κ) (hW : IsFilteredPreBrownian W ℱ P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hX : SolvesSDE (IsBrownianFamily.singleton hW) (fun _ x _ ↦ -(κ * x ()))
      (fun _ _ _ _ ↦ σ) X) {μ : Measure ℝ} (h0 : HasLaw (fun ω ↦ X ω 0 ()) μ P) {t : ℝ≥0}
    (ht : 0 < t) :
    HasLaw (fun ω ↦ X ω t ())
      (volume.withDensity fun y ↦ ENNReal.ofReal (ouMarginalDensity σ κ μ t y)) P := by
  have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have : IsProbabilityMeasure μ := h0.isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s ↦ Real.exp (-(κ * (t - s))) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have hgd (s : ℝ) : HasDerivAt g (κ * g s) s := by
    simp only [hg]
    refine (((hasDerivAt_id' s).const_sub (t : ℝ)).const_mul κ).fun_neg.exp.congr_deriv ?_
    ring
  have hWm (s : ℝ≥0) : Measurable (W s) :=
    (hW.stronglyAdapted s).measurable.mono (ℱ.le s) le_rfl
  -- the noise, as a functional of the path of increments
  let V : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun u ↦ W u ω - W 0 ω, (hWc ω).sub continuous_const⟩
  let F : C(ℝ≥0, ℝ) → ℝ := fun v ↦ v t - ∫ s in (0 : ℝ)..(t : ℝ), κ * g s * v s.toNNReal
  have hF : Continuous F := by
    have h2 : Continuous (Function.uncurry fun (v : C(ℝ≥0, ℝ)) (s : ℝ) ↦
        κ * g s * v s.toNNReal) :=
      (continuous_const.mul (hgc.comp continuous_snd)).mul
        (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    exact (continuous_eval_const (t : ℝ≥0)).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 t)
  have hB := IsBrownianFamily.singleton hW
  have hfut := hB.indepFun_future (s := 0) (f := fun ω ↦ X ω 0 ()) <| by
    exact (measurable_pi_apply ()).comp (hX.measurable_apply 0)
  have hV : Measurable[MeasurableSpace.comap
      (fun ω (_ : Unit) (u : ℝ≥0) ↦ W (0 + u) ω - W 0 ω) inferInstance] V := by
    refine ContinuousMap.measurable_iff_eval.2 fun u ↦ ?_
    have h := (measurable_pi_apply u).comp ((measurable_pi_apply ()).comp
      (comap_measurable fun ω (_ : Unit) (u : ℝ≥0) ↦ W (0 + u) ω - W 0 ω))
    simpa only [Function.comp_def, zero_add, V, ContinuousMap.coe_mk] using h
  have hind : IndepFun (fun ω ↦ X ω 0 ()) (fun ω ↦ σ * F (V ω)) P := by
    have h : IndepFun (fun ω ↦ X ω 0 ()) V P := by
      rw [IndepFun_iff_Indep] at hfut ⊢
      exact indep_of_indep_of_le_right hfut hV.comap_le
    exact h.comp measurable_id (hF.measurable.const_mul σ)
  -- the noise is the Wiener integral of the kernel
  have hpre : IsPreBrownianReal W P := hW.toIsPreBrownianReal
  have hFW : (fun ω ↦ F (V ω)) =ᵐ[P] fun ω ↦ wienerIntegralLp W hpre t (kernelLp hgc t) ω := by
    filter_upwards [wienerIntegralLp_kernelLp_ae_eq hpre hWm hWc hgc hgd (hgc.const_mul κ) t,
      hpre.eval_zero_ae_eq_zero] with ω h h00
    have hg1 : g t = 1 := by simp [hg]
    rw [h, hg1, one_mul]
    simp only [F, V, ContinuousMap.coe_mk, h00, Pi.zero_apply, sub_zero]
  have hvar : ∫ u in Set.Ioc (0 : ℝ) t, (kernelLp hgc t u) ^ 2 = ouHeatTime κ t := by
    have hae : (fun u ↦ (kernelLp hgc t u) ^ 2) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)]
        fun u ↦ g u ^ 2 := by
      filter_upwards [(memLp_kernel hgc t).coeFn_toLp] with u hu
      dsimp only
      rw [kernelLp, hu]
    have hd (u : ℝ) : HasDerivAt (fun u ↦ Real.exp (-(2 * κ * (t - u))) / (2 * κ)) (g u ^ 2) u := by
      have h := ((((hasDerivAt_id' u).const_sub (t : ℝ)).const_mul (2 * κ)).fun_neg.exp).div_const
        (2 * κ)
      refine h.congr_deriv ?_
      have hsq : g u ^ 2 = Real.exp (-(2 * κ * (t - u))) := by
        simp only [hg]
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hsq, show -(2 * κ * (-1)) = 2 * κ by ring, mul_div_assoc,
        div_self (mul_ne_zero two_ne_zero hκ.ne'), mul_one]
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        ((hgc.pow 2).intervalIntegrable _ _), ouHeatTime, sub_self, mul_zero, neg_zero,
      Real.exp_zero, sub_zero, sub_div]
  have hN : HasLaw (fun ω ↦ σ * F (V ω)) (gaussianReal 0 (ouVar σ κ t).toNNReal) P := by
    have h := gaussianReal_const_mul
      ((wienerIntegralLp_hasLaw_gaussian_of_integral_sq hpre t (kernelLp hgc t) hvar).congr hFW) σ
    have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) * (ouHeatTime κ t).toNNReal
        = (ouVar σ κ t).toNNReal := by
      have h1 : 0 ≤ ouHeatTime κ t := hvar ▸ integral_nonneg fun _ ↦ sq_nonneg _
      refine NNReal.eq ?_
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ h1,
        Real.coe_toNNReal _ (ouVar_pos hσ hκ htr).le, ouVar]
    rwa [mul_zero, hv] at h
  have hsum : (fun ω ↦ X ω t ()) =ᵐ[P]
      (fun q : ℝ × ℝ ↦ Real.exp (-(κ * t)) * q.1 + q.2) ∘ fun ω ↦ (X ω 0 (), σ * F (V ω)) := by
    filter_upwards [ae_eq_of_solvesSDE_ou hW hWc hX t, hW.eval_zero_ae_eq_zero] with ω h h00
    rw [h]
    simp only [Function.comp_apply, F, V, ContinuousMap.coe_mk, h00, Pi.zero_apply, sub_zero, hg]
  have hpair : HasLaw (fun ω ↦ (X ω 0 (), σ * F (V ω)))
      (μ.prod (gaussianReal 0 (ouVar σ κ t).toNNReal)) P := by
    refine ⟨h0.aemeasurable.prodMk hN.aemeasurable, ?_⟩
    rw [hind.map_prod_eq_prod_map_map h0.aemeasurable hN.aemeasurable, h0.map_eq, hN.map_eq]
  have hlaw : HasLaw (fun q : ℝ × ℝ ↦ Real.exp (-(κ * t)) * q.1 + q.2)
      (volume.withDensity fun y ↦ ENNReal.ofReal (ouMarginalDensity σ κ μ t y))
      (μ.prod (gaussianReal 0 (ouVar σ κ t).toNNReal)) :=
    ⟨by fun_prop, map_prod_gaussianReal_eq_withDensity_ouMarginalDensity hσ hκ htr μ⟩
  exact (hlaw.comp hpair).congr hsum

/-- **The forward equation on the laws of the solution**: `d/dt 𝔼[f(X_t)] = 𝔼[Lf(X_t)]` for a
`C²` test function bounded with its two derivatives, when `X_0` is integrable. -/
theorem hasDerivAt_integral_comp_solvesSDE_ou (hσ : σ ≠ 0) (hκ : 0 < κ)
    (hW : IsFilteredPreBrownian W ℱ P) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hX : SolvesSDE (IsBrownianFamily.singleton hW) (fun _ x _ ↦ -(κ * x ()))
      (fun _ _ _ _ ↦ σ) X) (h0 : Integrable (fun ω ↦ X ω 0 ()) P) {f f' f'' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hf''c : Continuous f'') {C C' C'' : ℝ} (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |f' y| ≤ C')
    (hC'' : ∀ y, |f'' y| ≤ C'') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ ω, f (X ω s.toNNReal ()) ∂P)
      (∫ ω, ouGenerator κ σ f' f'' (X ω t.toNNReal ()) ∂P) t := by
  have hm : AEMeasurable (fun ω ↦ X ω 0 ()) P := h0.aemeasurable
  have hlaw0 : HasLaw (fun ω ↦ X ω 0 ()) (P.map fun ω ↦ X ω 0 ()) P := ⟨hm, rfl⟩
  have : IsProbabilityMeasure (P.map fun ω ↦ X ω 0 ()) := Measure.isProbabilityMeasure_map hm
  have hμ : Integrable (fun x : ℝ ↦ |x|) (P.map fun ω ↦ X ω 0 ()) :=
    (integrable_map_measure continuous_abs.aestronglyMeasurable hm).2 h0.abs
  have key (g : ℝ → ℝ) (hg : Measurable g) (s : ℝ) (hs : 0 < s) :
      ∫ ω, g (X ω s.toNNReal ()) ∂P
        = ∫ y, g y * ouMarginalDensity σ κ (P.map fun ω ↦ X ω 0 ()) s y := by
    have hdm : Measurable (ouMarginalDensity σ κ (P.map fun ω ↦ X ω 0 ()) s) :=
      (continuous_ouDensity_uncurry σ κ s).stronglyMeasurable.integral_prod_left'.measurable
    have h := hasLaw_of_solvesSDE_ou hσ hκ hW hWc hX hlaw0 (Real.toNNReal_pos.2 hs)
    rw [Real.coe_toNNReal s hs.le] at h
    refine (h.integral_comp hg.aestronglyMeasurable).trans ?_
    rw [integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (ouMarginalDensity_nonneg hσ hκ hs _ y), smul_eq_mul, mul_comm]
  have hfm : Measurable f :=
    (continuous_iff_continuousAt.2 fun y ↦ (hf y).continuousAt).measurable
  have hf'm : Measurable f' :=
    (continuous_iff_continuousAt.2 fun y ↦ (hf' y).continuousAt).measurable
  have hLm : Measurable (ouGenerator κ σ f' f'') := by
    have := hf''c.measurable
    unfold ouGenerator
    fun_prop
  rw [key _ hLm t ht]
  refine (hasDerivAt_integral_mul_ouMarginalDensity hσ hκ ht hf hf' hf''c hC hC' hC''
    hμ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact key f hfm s hs

end Solution

end MathFinLib.OUSemigroup
