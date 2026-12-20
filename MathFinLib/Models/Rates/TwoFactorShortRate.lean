/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.ShortRate
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIndep
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralExpMoment

/-!
# The two-factor Gaussian short rate and its bond price

The two-factor Gaussian short rate is the sum of two Ornstein–Uhlenbeck factors in
Wiener representation, with correlation `ρ`: the first factor rides the driver `B₁`,
the second the rotated driver `ρ B₁ + √(1−ρ²) B₂` with `B₂` independent of `B₁` —
the rotation written into the kernels, as in `SchwartzSmith` and
`quantoForward_of_gaussian`. The integrated rate over `[0, T]` is

  `R T = M₁(T) + M₂(T) + ∫₀ᵀ (σx·G(κ₁,T) + ρσy·G(κ₂,T)) dB₁
         + √(1−ρ²)·σy·∫₀ᵀ G(κ₂,T) dB₂`,

with `G(κ,T)(u) = (1 − e^{−κ(T−u)})/κ` the Vasicek integrated kernel and `M_i` the
Vasicek integrated means. The file derives the zero-curve closed form

  `𝔼[e^{−R T}] = exp(−M₁ − M₂ + (σx²V₁ + σy²V₂ + 2ρσxσy·C)/2)`,

where `V_i = vasicekBondV κ_i T` are the one-factor variances and
`C = twoFactorKernelCross κ₁ κ₂ T = [T − B(κ₁,T) − B(κ₂,T) + B(κ₁+κ₂,T)]/(κ₁κ₂)`
is the cross inner product of the two kernels — the term the correlation rides on,
equal to `vasicekBondV κ T` on the diagonal `κ₁ = κ₂`. The price is derived from
the Gaussian exponential moment of the Wiener integral (the bond-price lemma
`integral_exp_neg_add_mul_wienerIntegralLp`), not posited: the first driver's two
kernel shares merge into one Wiener integral, the second driver's share is
independent of it, and the correlation's only entry is the cross term of the
merged kernel's squared norm. At `ρ = 0` the price is the product of the two
one-factor Vasicek prices. A coupon bond is priced as a contract value off the
two-factor zero curve, the Vasicek coupon theorem's counterpart
(`value_fixedFlows_vasicek`).

The general n-factor affine reconstruction (the state `(x, y)` with its covariance
matrix, `P ∝ exp(−G'x − ½G'yG)`) is the chapter's form; this file is the
two-factor, correlation-`ρ` specialization with both factors Gaussian and the
short rate an Itô sum. The full matrix state, and the two-factor dynamics as the
solution of an SDE system, are out of scope; the integrated rate is a modelling
bridge ("cited, not derived", as for `vasicekIntegratedRate` and
`gsrIntegratedRate`).

## Main definitions

* `Contracts.twoFactorBondPrice` values the unit payment under the two-factor discount.

* `twoFactorKernelCross`: the cross inner product of the two Vasicek integrated
  kernels, `[T − B(κ₁,T) − B(κ₂,T) + B(κ₁+κ₂,T)]/(κ₁κ₂)`.
* `twoFactorIntegratedRate`: the integrated two-factor short rate in its Wiener
  representation.
* `twoFactorBondFormula`: the zero-curve closed form
  `exp(−M₁ − M₂ + (σx²V₁ + σy²V₂ + 2ρσxσy·C)/2)`.
* `twoFactorBondA`: the affine coefficient, so that the price factors as
  `A·exp(−B(κ₁,T)x₀ − B(κ₂,T)y₀)`.

## Main results

* `Contracts.twoFactorBondPrice_eq_formula` evaluates the contract price.

* `integral_vasicekIntegratedKernel_mul`: `∫₀ᵀ G(κ₁)·G(κ₂) = twoFactorKernelCross`
  — the closed form, diagonal `vasicekBondV`.
* `integral_exp_neg_twoFactorIntegratedRate`: `𝔼[e^{−R T}] = twoFactorBondFormula`
  gives the bond price as the Gaussian Laplace transform of the integrated rate.
* `Contracts.twoFactorZeroCurve_eq`, `Contracts.value_fixedFlows_twoFactor`: the
  two-factor zero curve is the closed form, and a coupon bond is worth
  `∑ P(0,tᵢ)·cᵢ`.
* `twoFactorBondFormula_affine`: the affine factorization
  `A·exp(−B(κ₁,T)x₀ − B(κ₂,T)y₀)`.
* `twoFactorBondFormula_independent`: at `ρ = 0` the price is the product of the two
  one-factor Vasicek prices.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 12 —
  the n-factor Gaussian reconstruction whose two-factor, correlation-`ρ` case this
  file derives; the correlation enters through the cross term of the variance.
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*,
  2nd ed.][BrigoMercurio2006], sec. 3.4 (two-factor Gaussian short-rate models,
  G2++: the correlated-drivers representation and the analytic zero coupon).
* [J. C. Hull, *Options, Futures, and Other Derivatives*, 11th ed.][Hull], ch. 31
  §31.5 (the two-factor Hull–White model; the bond price is analytic — the slide
  deck's text run carries no printed formulas, and the closed form here is derived
  from the Wiener representation, not transcribed).

## Tags

two-factor short rate, correlated Gaussian drivers, affine term structure,
zero-coupon bond price, Ornstein-Uhlenbeck, Wiener representation,
MSC 91G30, MSC 60H05, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib

open WienerIntegralL2

/-! ### The cross inner product of the two kernels -/

/-- The **cross inner product of the two Vasicek integrated kernels**:
`∫₀ᵀ G(κ₁,T)(u)·G(κ₂,T)(u) du = [T − B(κ₁,T) − B(κ₂,T) + B(κ₁+κ₂,T)]/(κ₁κ₂)`,
for `κ₁, κ₂ > 0`. On the diagonal `κ₁ = κ₂ = κ` it is `vasicekBondV κ T`, the
one-factor variance. This is the term the correlation of the two factors rides
on. -/
noncomputable def twoFactorKernelCross (κ₁ κ₂ T : ℝ) : ℝ :=
  (T - vasicekBondB κ₁ T - vasicekBondB κ₂ T + vasicekBondB (κ₁ + κ₂) T) / (κ₁ * κ₂)

/-- The cross kernel integral, plain form: expand the product into
`1 − e^{−κ₁(T−u)} − e^{−κ₂(T−u)} + e^{−(κ₁+κ₂)(T−u)}` and read off
`integral_exp_neg_mul_sub` for each exponential (`m = κ₁, κ₂, κ₁ + κ₂`, none
zero). -/
private lemma integral_vasicekIntegratedKernel_mul {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hκ : κ₁ + κ₂ ≠ 0) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, vasicekIntegratedKernel κ₁ T u * vasicekIntegratedKernel κ₂ T u
      = twoFactorKernelCross κ₁ κ₂ T := by
  have hpt : (fun u : ℝ ↦ vasicekIntegratedKernel κ₁ T u * vasicekIntegratedKernel κ₂ T u)
      = fun u : ℝ ↦ (1 / (κ₁ * κ₂)) * (1 - Real.exp (-(κ₁ * (T - u)))
          - Real.exp (-(κ₂ * (T - u))) + Real.exp (-((κ₁ + κ₂) * (T - u)))) := by
    funext u
    have h12 : Real.exp (-((κ₁ + κ₂) * (T - u)))
        = Real.exp (-(κ₁ * (T - u))) * Real.exp (-(κ₂ * (T - u))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [vasicekIntegratedKernel, h12]
    field_simp
    ring
  have he1 : ∫ u in (0 : ℝ)..T, Real.exp (-(κ₁ * (T - u))) = (1 - Real.exp (-(κ₁ * T))) / κ₁ :=
    integral_exp_neg_mul_sub κ₁ T hκ₁
  have he2 : ∫ u in (0 : ℝ)..T, Real.exp (-(κ₂ * (T - u))) = (1 - Real.exp (-(κ₂ * T))) / κ₂ :=
    integral_exp_neg_mul_sub κ₂ T hκ₂
  have he12 : ∫ u in (0 : ℝ)..T, Real.exp (-((κ₁ + κ₂) * (T - u)))
      = (1 - Real.exp (-((κ₁ + κ₂) * T))) / (κ₁ + κ₂) :=
    integral_exp_neg_mul_sub (κ₁ + κ₂) T hκ
  have hf' : Continuous fun u : ℝ ↦ 1 - Real.exp (-(κ₁ * (T - u))) := by fun_prop
  have hg' : Continuous fun u : ℝ ↦ Real.exp (-((κ₁ + κ₂) * (T - u)))
      - Real.exp (-(κ₂ * (T - u))) := by fun_prop
  rw [hpt, intervalIntegral.integral_const_mul,
    show (fun u : ℝ ↦ 1 - Real.exp (-(κ₁ * (T - u))) - Real.exp (-(κ₂ * (T - u)))
            + Real.exp (-((κ₁ + κ₂) * (T - u))))
      = fun u : ℝ ↦ (1 - Real.exp (-(κ₁ * (T - u))))
          + (Real.exp (-((κ₁ + κ₂) * (T - u))) - Real.exp (-(κ₂ * (T - u)))) from
      by funext u; ring]
  rw [intervalIntegral.integral_add
    (f := fun u : ℝ ↦ 1 - Real.exp (-(κ₁ * (T - u))))
    (g := fun u : ℝ ↦ Real.exp (-((κ₁ + κ₂) * (T - u))) - Real.exp (-(κ₂ * (T - u))))
    (hf'.intervalIntegrable 0 T) (hg'.intervalIntegrable 0 T)]
  have hc : ∀ m : ℝ, Continuous fun u : ℝ ↦ Real.exp (-(m * (T - u))) := fun m ↦ by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((hc κ₁).intervalIntegrable 0 T)]
  rw [intervalIntegral.integral_sub ((hc (κ₁ + κ₂)).intervalIntegrable 0 T)
    ((hc κ₂).intervalIntegrable 0 T)]
  rw [he1, he2, he12]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [twoFactorKernelCross]
  simp only [vasicekBondB]
  field_simp
  ring

/-- The cross kernel integral for the `L²` elements of the two kernels: the a.e.
representatives are the plain kernels (`MemLp.coeFn_toLp`). -/
private lemma integral_kernelLp_mul_kernelLp {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (T : ℝ≥0) :
    ∫ u in Set.Ioc (0 : ℝ) (T : ℝ),
        (vasicekIntegratedKernelLp hκ₁ T u) * (vasicekIntegratedKernelLp hκ₂ T u) ∂volume
      = twoFactorKernelCross κ₁ κ₂ (T : ℝ) := by
  rw [← integral_vasicekIntegratedKernel_mul hκ₁.ne' hκ₂.ne'
      (add_pos hκ₁ hκ₂).ne' (T : ℝ),
    intervalIntegral.integral_of_le (T.coe_nonneg)]
  refine integral_congr_ae ?_
  filter_upwards [(vasicekIntegratedKernel_memLp hκ₁ T).coeFn_toLp,
    (vasicekIntegratedKernel_memLp hκ₂ T).coeFn_toLp] with u hu₁ hu₂
  rw [vasicekIntegratedKernelLp, hu₁, vasicekIntegratedKernelLp, hu₂]

/-! ### The integrated two-factor short rate -/

/-- The **integrated two-factor Gaussian short rate** in its Wiener
representation: the Vasicek integrated means of the two factors plus the merged
kernels — the first driver `B₁` carries `σx·G(κ₁,T)` (the first factor) and
`ρ·σy·G(κ₂,T)` (the correlated share of the second factor), the independent driver
`B₂` carries `√(1−ρ²)·σy·G(κ₂,T)` (the orthogonal share). With `W₂ = ρ B₁ +
√(1−ρ²) B₂` this is `∫₀ᵀ r = M₁ + M₂ + σx∫G(κ₁)dB₁ + σy∫G(κ₂)dW₂`, the sum of two
correlated OU factors; the identification of the integrated rate with the sum of
the factor integrals is the modelling bridge (linearity of the Wiener integral
under the kernel merge), cited, not derived, as for `vasicekIntegratedRate` and
`gsrIntegratedRate`. -/
noncomputable def twoFactorIntegratedRate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (x₀ θx σx y₀ θy σy ρ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  vasicekIntegratedMean x₀ θx κ₁ (T : ℝ) + vasicekIntegratedMean y₀ θy κ₂ (T : ℝ)
    + wienerIntegralLp B₁ hB₁ T
        ((σx • vasicekIntegratedKernelLp hκ₁ T)
          + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω
    + wienerIntegralLp B₂ hB₂ T
        ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T) ω

/-! ### The two-factor bond price -/

/-- The **two-factor zero-curve closed form**: the Vasicek integrated means plus
the variance with the correlation cross term `σx²V₁ + σy²V₂ + 2ρσxσy·C`,
`C = twoFactorKernelCross κ₁ κ₂ T`. -/
noncomputable def twoFactorBondFormula (x₀ θx σx y₀ θy σy ρ κ₁ κ₂ T : ℝ) : ℝ :=
  Real.exp (-(vasicekIntegratedMean x₀ θx κ₁ T + vasicekIntegratedMean y₀ θy κ₂ T)
    + (σx ^ 2 * vasicekBondV κ₁ T + σy ^ 2 * vasicekBondV κ₂ T
        + 2 * ρ * σx * σy * twoFactorKernelCross κ₁ κ₂ T) / 2)

/-- The **two-factor affine coefficient** `A = exp(−θx(T − B(κ₁,T)) − θy(T −
B(κ₂,T)) + (σx²V₁ + σy²V₂ + 2ρσxσy·C)/2)`, so that the price factors as
`A·exp(−B(κ₁,T)x₀ − B(κ₂,T)y₀)` — the affine dependence on the two factor
initials. -/
noncomputable def twoFactorBondA (θx θy σx σy ρ κ₁ κ₂ T : ℝ) : ℝ :=
  Real.exp (-(θx * (T - vasicekBondB κ₁ T)) - θy * (T - vasicekBondB κ₂ T)
    + (σx ^ 2 * vasicekBondV κ₁ T + σy ^ 2 * vasicekBondV κ₂ T
        + 2 * ρ * σx * σy * twoFactorKernelCross κ₁ κ₂ T) / 2)

/-- The squared norm of a scaled kernel, as an integral: `∫₀ᵀ (c·g)² = c²V(T)`,
the homogeneity of the Vasicek variance (`lp_two_norm_sq`,
`vasicekIntegratedKernelLp_integral_sq`). -/
private lemma integral_smul_kernelLp_sq {κ : ℝ} (hκ : 0 < κ) (c : ℝ) (T : ℝ≥0) :
    ∫ u in Set.Ioc (0 : ℝ) (T : ℝ),
        ((c • vasicekIntegratedKernelLp hκ T : Lp ℝ 2
            (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) u) ^ 2 ∂volume
      = c ^ 2 * vasicekBondV κ (T : ℝ) := by
  rw [← lp_two_norm_sq (c • vasicekIntegratedKernelLp hκ T), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, lp_two_norm_sq (vasicekIntegratedKernelLp hκ T),
    vasicekIntegratedKernelLp_integral_sq hκ T]

/-- The squared norm of the merged kernel `a·G(κ₁) + b·G(κ₂)`, as an integral:
`a²V₁ + 2ab·C + b²V₂` — the real-inner-product expansion
(`norm_smul_add_smul_sq_real`) with the one-factor variances and the cross term
`twoFactorKernelCross` (`inner_eq_integral_mul`,
`integral_kernelLp_mul_kernelLp`). -/
private lemma integral_smul_add_smul_kernelLp_sq {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (a b : ℝ) (T : ℝ≥0) :
    ∫ u in Set.Ioc (0 : ℝ) (T : ℝ),
        ((a • vasicekIntegratedKernelLp hκ₁ T
              + b • vasicekIntegratedKernelLp hκ₂ T : Lp ℝ 2
                (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) u) ^ 2 ∂volume
      = a ^ 2 * vasicekBondV κ₁ (T : ℝ) + 2 * (a * b) * twoFactorKernelCross κ₁ κ₂ (T : ℝ)
        + b ^ 2 * vasicekBondV κ₂ (T : ℝ) := by
  rw [← lp_two_norm_sq (a • vasicekIntegratedKernelLp hκ₁ T
      + b • vasicekIntegratedKernelLp hκ₂ T),
    norm_smul_add_smul_sq_real a b (vasicekIntegratedKernelLp hκ₁ T)
      (vasicekIntegratedKernelLp hκ₂ T),
    lp_two_norm_sq (vasicekIntegratedKernelLp hκ₁ T),
    vasicekIntegratedKernelLp_integral_sq hκ₁ T,
    lp_two_norm_sq (vasicekIntegratedKernelLp hκ₂ T),
    vasicekIntegratedKernelLp_integral_sq hκ₂ T,
    inner_eq_integral_mul (vasicekIntegratedKernelLp hκ₁ T)
      (vasicekIntegratedKernelLp hκ₂ T),
    integral_kernelLp_mul_kernelLp hκ₁ hκ₂ T]

/-- **The two-factor bond price**: the Gaussian Laplace transform of the
integrated rate — `𝔼[e^{−R T}] = twoFactorBondFormula`. The correlation's only
entry is the cross term `2ρσxσy·C` of the variance: the first driver's two kernel
shares merge into one Wiener integral, whose exponential moment is the bond-price
lemma (`integral_exp_neg_add_mul_wienerIntegralLp`), and the second driver's share
is independent of it (`indepFun_wienerIntegral_of_indepFun`); the merged kernel's
squared norm carries the cross term
(`integral_smul_add_smul_kernelLp_sq`). -/
theorem integral_exp_neg_twoFactorIntegratedRate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    (x₀ θx σx y₀ θy σy ρ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (T : ℝ≥0) (hρ : ρ ^ 2 ≤ 1) :
    ∫ ω, Real.exp (-(twoFactorIntegratedRate hB₁ hB₂ x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂ T ω)) ∂μ
      = twoFactorBondFormula x₀ θx σx y₀ θy σy ρ κ₁ κ₂ (T : ℝ) := by
  have hpt : (fun ω : Ω ↦ Real.exp
        (-(twoFactorIntegratedRate hB₁ hB₂ x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂ T ω)))
      = fun ω : Ω ↦ Real.exp (-(vasicekIntegratedMean x₀ θx κ₁ (T : ℝ)
            + vasicekIntegratedMean y₀ θy κ₂ (T : ℝ)
            + 1 * (wienerIntegralLp B₁ hB₁ T ((σx • vasicekIntegratedKernelLp hκ₁ T)
                  + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω)))
        * Real.exp (-(0 + 1 * (wienerIntegralLp B₂ hB₂ T
              ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω)) := by
    funext ω
    rw [twoFactorIntegratedRate, ← Real.exp_add]
    congr 1
    ring
  have hindI := indepFun_wienerIntegral_of_indepFun hB₁ hB₂ h₁m h₂m hind T
    ((σx • vasicekIntegratedKernelLp hκ₁ T)
      + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T))
    ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T)
  have hindExp := hindI.comp
    (φ := fun x : ℝ ↦ Real.exp (-(vasicekIntegratedMean x₀ θx κ₁ (T : ℝ)
          + vasicekIntegratedMean y₀ θy κ₂ (T : ℝ) + 1 * x)))
    (ψ := fun x : ℝ ↦ Real.exp (-(0 + 1 * x)))
    ((measurable_const.add (measurable_id.const_mul 1)).neg.exp)
    ((measurable_const.add (measurable_id.const_mul 1)).neg.exp)
  have hW₁aes : AEMeasurable (fun ω ↦ (wienerIntegralLp B₁ hB₁ T
      ((σx • vasicekIntegratedKernelLp hκ₁ T)
        + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω)) μ :=
    (Lp.aestronglyMeasurable (wienerIntegralLp B₁ hB₁ T
      ((σx • vasicekIntegratedKernelLp hκ₁ T)
        + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)))).aemeasurable
  have hW₂aes : AEMeasurable (fun ω ↦ (wienerIntegralLp B₂ hB₂ T
      ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω) μ :=
    (Lp.aestronglyMeasurable (wienerIntegralLp B₂ hB₂ T
      ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T))).aemeasurable
  have hXaes : AEStronglyMeasurable
      (fun ω ↦ Real.exp (-(vasicekIntegratedMean x₀ θx κ₁ (T : ℝ)
          + vasicekIntegratedMean y₀ θy κ₂ (T : ℝ)
          + 1 * (wienerIntegralLp B₁ hB₁ T ((σx • vasicekIntegratedKernelLp hκ₁ T)
                + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω)))) μ :=
    (((measurable_const.add (measurable_id.const_mul 1)).neg.exp).comp_aemeasurable
      hW₁aes).aestronglyMeasurable
  have hYaes : AEStronglyMeasurable
      (fun ω ↦ Real.exp (-(0 + 1 * (wienerIntegralLp B₂ hB₂ T
          ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω))) μ :=
    (((measurable_const.add (measurable_id.const_mul 1)).neg.exp).comp_aemeasurable
      hW₂aes).aestronglyMeasurable
  have hprod : ∫ ω, Real.exp (-(vasicekIntegratedMean x₀ θx κ₁ (T : ℝ)
          + vasicekIntegratedMean y₀ θy κ₂ (T : ℝ)
          + 1 * (wienerIntegralLp B₁ hB₁ T ((σx • vasicekIntegratedKernelLp hκ₁ T)
                + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω)))
        * Real.exp (-(0 + 1 * (wienerIntegralLp B₂ hB₂ T
              ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω)) ∂μ
      = (∫ ω, Real.exp (-(vasicekIntegratedMean x₀ θx κ₁ (T : ℝ)
            + vasicekIntegratedMean y₀ θy κ₂ (T : ℝ)
            + 1 * (wienerIntegralLp B₁ hB₁ T ((σx • vasicekIntegratedKernelLp hκ₁ T)
                  + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω))) ∂μ)
        * (∫ ω, Real.exp (-(0 + 1 * (wienerIntegralLp B₂ hB₂ T
              ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T)) ω)) ∂μ) :=
    hindExp.integral_mul_eq_mul_integral hXaes hYaes
  rw [hpt, hprod,
    integral_exp_neg_add_mul_wienerIntegralLp hB₁ T _ 1
      ((σx • vasicekIntegratedKernelLp hκ₁ T)
        + ((ρ * σy) • vasicekIntegratedKernelLp hκ₂ T)),
    integral_exp_neg_add_mul_wienerIntegralLp hB₂ T 0 1
      ((Real.sqrt (1 - ρ ^ 2) * σy) • vasicekIntegratedKernelLp hκ₂ T),
    integral_smul_add_smul_kernelLp_sq hκ₁ hκ₂ σx (ρ * σy) T,
    integral_smul_kernelLp_sq hκ₂ (Real.sqrt (1 - ρ ^ 2) * σy) T,
    twoFactorBondFormula, ← Real.exp_add]
  have hsq : (Real.sqrt (1 - ρ ^ 2) * σy) ^ 2 = (1 - ρ ^ 2) * σy ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ ^ 2)]
  rw [hsq]
  congr 1
  ring

/-! ### The affine shape -/

/-- **The affine factorization**: the two-factor bond price is
`twoFactorBondA·exp(−B(κ₁,T)x₀ − B(κ₂,T)y₀)` — the exponential-affine dependence
on the two factor initials, the two-factor term structure's defining shape. -/
theorem twoFactorBondFormula_affine (x₀ θx σx y₀ θy σy ρ κ₁ κ₂ T : ℝ) :
    twoFactorBondFormula x₀ θx σx y₀ θy σy ρ κ₁ κ₂ T
      = twoFactorBondA θx θy σx σy ρ κ₁ κ₂ T
        * Real.exp (-(vasicekBondB κ₁ T * x₀ + vasicekBondB κ₂ T * y₀)) := by
  rw [twoFactorBondFormula, twoFactorBondA, ← Real.exp_add]
  simp only [vasicekIntegratedMean]
  congr 1
  ring

/-- **Independence halves the model**: at `ρ = 0` the two-factor bond price is
the product of the two one-factor Vasicek prices — the correlation's cross term
is the only coupling between the factors. -/
theorem twoFactorBondFormula_independent (x₀ θx σx y₀ θy σy κ₁ κ₂ T : ℝ) :
    twoFactorBondFormula x₀ θx σx y₀ θy σy 0 κ₁ κ₂ T
      = vasicekBondFormula θx σx κ₁ T x₀ * vasicekBondFormula θy σy κ₂ T y₀ := by
  rw [twoFactorBondFormula, vasicekBondFormula, vasicekBondFormula, vasicekBondA, vasicekBondA]
  simp only [← Real.exp_add, vasicekIntegratedMean]
  congr 1
  ring

/-! ### The zero curve and coupon bonds -/

namespace Contracts

/-- **The two-factor zero curve**: `zeroCurve μ (shortRateDiscount R) t` at the
two-factor discount factor is the closed form at `t`, for every maturity. -/
theorem twoFactorZeroCurve_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    (x₀ θx σx y₀ θy σy ρ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (t : ℝ≥0) (hρ : ρ ^ 2 ≤ 1) :
    zeroCurve μ (shortRateDiscount
        (twoFactorIntegratedRate hB₁ hB₂ x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂)) t
      = twoFactorBondFormula x₀ θx σx y₀ θy σy ρ κ₁ κ₂ (t : ℝ) :=
  integral_exp_neg_twoFactorIntegratedRate hB₁ hB₂ h₁m h₂m hind x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂ t hρ

/-- Value the unit payment under the two-factor stochastic discount. The discount
depends on the state. The pricing interpretation takes `μ` as the risk-neutral measure. -/
noncomputable def twoFactorBondPrice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (x₀ θx σx y₀ θy σy ρ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (T : ℝ≥0) : ℝ :=
  (zeroCouponBond T : Contract Unit).value μ (shortRateDiscount
    (twoFactorIntegratedRate hB₁ hB₂ x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂)) (fun _ _ _ ↦ 0)

/-- Under independent Brownian drivers and a valid correlation, the two-factor
contract price agrees with its exponential-affine formula. -/
theorem twoFactorBondPrice_eq_formula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    (x₀ θx σx y₀ θy σy ρ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (T : ℝ≥0) (hρ : ρ ^ 2 ≤ 1) :
    twoFactorBondPrice hB₁ hB₂ x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂ T =
      twoFactorBondFormula x₀ θx σx y₀ θy σy ρ κ₁ κ₂ T := by
  rw [twoFactorBondPrice, zeroCouponBond, Contract.value_pay]
  simp only [Payoff.eval, mul_one]
  exact twoFactorZeroCurve_eq hB₁ hB₂ h₁m h₂m hind x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂ T hρ

/-- **A coupon bond in the two-factor Gaussian model**: discounted by
`exp(−∫₀ᵗ r)` along the two-factor integrated rate, the schedule paying `cᵢ` at
`tᵢ` is worth `∑ twoFactorBondFormula(tᵢ)·cᵢ`, the two-factor zero curve — the
contract value, with `μ` read as the pricing measure. -/
theorem value_fixedFlows_twoFactor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    (x₀ θx σx y₀ θy σy ρ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hρ : ρ ^ 2 ≤ 1)
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (fixedFlows t c n : Contract ι).value μ
        (shortRateDiscount
          (twoFactorIntegratedRate hB₁ hB₂ x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂)) X
      = ∑ i ∈ Finset.range n,
        twoFactorBondFormula x₀ θx σx y₀ θy σy ρ κ₁ κ₂ (t i) * c i :=
  value_fixedFlows_of_zeroCurve_eq (P := fun s ↦
      twoFactorBondFormula x₀ θx σx y₀ θy σy ρ κ₁ κ₂ s) X t c n
    (fun i _ ↦ twoFactorZeroCurve_eq hB₁ hB₂ h₁m h₂m hind x₀ θx σx y₀ θy σy ρ hκ₁ hκ₂
      (t i) hρ)
    fun _ _ ↦ (Real.exp_pos _).ne'

end Contracts

end MathFinLib
