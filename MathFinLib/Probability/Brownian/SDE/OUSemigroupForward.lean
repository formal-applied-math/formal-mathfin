/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.SDE.OUSemigroupGenerator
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

## Scope

The pointwise equation is for a point start. From an initial law the equation is the weak one,
against `C²` test functions bounded with their two derivatives, and the law needs a finite first
moment because `Lf` grows linearly. The mixture is a definition: for a point start its pairing
with a continuous `f` is `𝔼[f(X_t)]` by `ouSemigroup_eq_expectation_of_hasLaw`, but that it is the
law of a solution started from a general `μ` is not proved. Uniqueness for the forward equation is
not proved either.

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
  have hv := (ouVar_pos hσ hκ ht).ne'
  refine ((((hasDerivAt_id' y).sub_const (Real.exp (-(κ * t)) * x)).div_const
    (ouVar σ κ t)).fun_neg.fun_mul (hasDerivAt_ouDensity_y hσ hκ ht x y)).congr_deriv ?_
  field_simp
  ring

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

end MathFinLib.OUSemigroup
