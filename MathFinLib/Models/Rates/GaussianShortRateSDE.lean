/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho, Huishu Xue
-/
module

public import MathFinLib.Models.Rates.AffineTermStructurePDE
public import MathFinLib.Models.Rates.HoLeeBondPrice
public import MathFinLib.Models.Rates.HullWhiteBond
public import MathFinLib.Probability.Brownian.SDE.ExponentialAffine
public import MathFinLib.Probability.Brownian.Wiener.ExponentialWienerIntegral

/-!
# The Gaussian short rate and its bond price as processes

The Gaussian short rate `dr = (θ(t) − κ r) dt + σ dB` with a continuous forcing `θ` has an explicit
solution on every continuous path of the Brownian motion,

  `r_t = α(t) + e^{−κt} X_t`,  `X_t = ∫₀ᵗ σ e^{κs} dB_s`,

with `α` the deterministic part `HullWhite.deterministic θ κ r₀` and `X` the Wiener integral by
parts `WienerByParts.expWienerIntegral`. This is `gaussRatePath`. It covers Hull–White (`κ > 0`),
Vasicek (`θ ≡ κ·θ_v`) and Ho–Lee (`κ = 0`).

The equation holds on each path as an integral equation, so `gaussRatePath` is a solution of the
stochastic differential equation, and by the Lipschitz theorem it is the only one. The other modules
on Gaussian rates define the short rate at a fixed time, and the integrated rate up to a fixed time,
as Wiener integrals of deterministic kernels. Here both are identified: at each time those random
variables are the value of the solution and its integral over `[0, T]`, almost surely. For `κ > 0`
the bond price with the discount factor `exp(−∫₀ᵗ r_s ds)` of the solution is then the affine
formula `HullWhite.bondFormula`. For `κ ≠ 0` Itô's formula for the exponential of an affine function
(`HasItoDifferential.exp_affine`) gives the equation of that formula along the solution,

  `dP = r P dt − B(T − t) σ P dB`.

## Main definitions

* `gaussRatePath θ κ σ r₀ B`: the short rate `α(t) + e^{−κt} X_t` on the paths of `B`.

## Main results

* `gaussRatePath_eq_add_integral`: `r_t = r₀ + ∫₀ᵗ (θ(s) − κ r_s) ds + σ (B_t − B_0)` on every
  continuous path of `B`.
* `isScalarSDESolution_gaussRatePath`, `ae_forall_eq_gaussRatePath`: the short rate solves its
  stochastic differential equation, and every solution agrees with it.
* `shortRate_ae_eq_gaussRatePath`, `hasLaw_gaussRatePath`: at a fixed time it is
  `HullWhite.shortRate`, with a normal law.
* `setIntegral_gaussRatePath_ae_eq_integratedRate`,
  `setIntegral_gaussRatePath_ae_eq_bondRate`: its integral over `[0, T]` is
  `HullWhite.integratedRate` for `κ > 0`, and `HoLee.bondRate` for `κ = 0`.
* `bondPrice_gaussRatePath`: the bond price with the discount factor of the solution is
  `HullWhite.bondFormula` at the current short rate, for `κ > 0`.
* `hasItoDifferential_bondFormula`, `hasItoDifferential_vasicekBondFormula`: the stochastic
  differential of the bond price, for `κ ≠ 0`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 31, §31.3, eq. (31.11)
  (the bond price process of the Vasicek model)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 8, eq. (8.1)
  (the bond price process with drift `r`), and §8.3 (the short-rate diffusion)
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977], §5, p. 185
  (the Ornstein–Uhlenbeck short rate)
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  §3.3 (the Hull–White extended Vasicek model)

## Tags

Gaussian short rate, Vasicek model, Hull–White model, Ho–Lee model, short-rate SDE, bond-price SDE,
integrated short rate, Itô formula, MSC 91G30, MSC 60H10, JEL E43
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure
  setIntegral_timeMeasure_Ioc_eq_intervalIntegral)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.WienerByParts
open scoped NNReal

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {θ : ℝ → ℝ} {ω : Ω}

/-- **The Gaussian short rate on each path**: `r_t = α(t) + e^{−κt} X_t`, where
`α = HullWhite.deterministic θ κ r₀` solves `α' = θ − κ α` from `r₀` and `X_t = ∫₀ᵗ σ e^{κs} dB_s`
is the Wiener integral by parts. For `κ = 0` it is the Ho–Lee rate `r₀ + ∫₀ᵗ θ + σ (B_t − B_0)`. -/
noncomputable def gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  HullWhite.deterministic θ κ r₀ t + Real.exp (-(κ * t)) * expWienerIntegral κ σ B t ω

/-! ### The equation on each path -/

theorem continuous_gaussRatePath (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hc : Continuous fun t ↦ B t ω) : Continuous fun t ↦ gaussRatePath θ κ σ r₀ B t ω :=
  ((HullWhite.continuous_deterministic θ hθ κ r₀).comp NNReal.continuous_coe).add
    ((by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (-(κ * t))).mul
      (continuous_expWienerIntegral κ σ hc))

private lemma continuous_noise (κ σ : ℝ) (hc : Continuous fun t ↦ B t ω) :
    Continuous fun x : ℝ ↦ Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω :=
  (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(κ * x))).mul
    ((continuous_expWienerIntegral κ σ hc).comp continuous_real_toNNReal)

/-- **The equation of the short rate on a path**: on every continuous path of `B`,
`r_t = r₀ + ∫₀ᵗ (θ(s) − κ r_s) ds + σ (B_t − B_0)`. The noise is additive, so no stochastic integral
is needed to state it. -/
theorem gaussRatePath_eq_add_integral (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hc : Continuous fun t ↦ B t ω) (t : ℝ≥0) :
    gaussRatePath θ κ σ r₀ B t ω
      = r₀ + ∫ s in Ioc 0 t, (θ s - κ * gaussRatePath θ κ σ r₀ B s ω) ∂timeMeasure
        + σ * (B t ω - B 0 ω) := by
  have hα : Continuous fun x ↦ θ x - κ * HullWhite.deterministic θ κ r₀ x :=
    hθ.sub ((HullWhite.continuous_deterministic θ hθ κ r₀).const_mul κ)
  have h1 : ∫ s in Ioc 0 t, (θ s - κ * gaussRatePath θ κ σ r₀ B s ω) ∂timeMeasure
      = ∫ x in (0 : ℝ)..t, (θ x - κ * HullWhite.deterministic θ κ r₀ x)
        - κ * (Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω) := by
    refine (integral_congr_ae (ae_of_all _ fun s ↦ ?_)).trans
      ((setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t)) fun x ↦
        (θ x - κ * HullWhite.deterministic θ κ r₀ x)
          - κ * (Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω)).trans
        (by rw [NNReal.coe_zero]))
    simp only [gaussRatePath, Real.toNNReal_coe]
    ring
  have h2 : ∫ x in (0 : ℝ)..t, (θ x - κ * HullWhite.deterministic θ κ r₀ x)
      = HullWhite.deterministic θ κ r₀ t - r₀ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ HullWhite.deterministic_solves_ODE θ hθ κ r₀ x) (hα.intervalIntegrable _ _),
      HullWhite.deterministic_at_zero]
  rw [h1, intervalIntegral.integral_sub (hα.intervalIntegrable _ _)
    (((continuous_noise κ σ hc).const_mul κ).intervalIntegrable _ _), h2,
    intervalIntegral.integral_const_mul, gaussRatePath, exp_neg_mul_expWienerIntegral κ σ hc]
  ring

/-- Without mean reversion the integrated Hull–White mean is the integrated Ho–Lee mean. -/
lemma integratedMean_zero (θ : ℝ → ℝ) (r₀ t : ℝ) :
    HullWhite.integratedMean θ 0 r₀ t = HoLee.integratedMean θ r₀ t := by
  simp only [HullWhite.integratedMean, HoLee.integratedMean, HullWhite.deterministic, zero_mul,
    neg_zero, Real.exp_zero, one_mul]

/-- The integral of the short rate over `[0, t]`: the integrated mean and the integral of the
noise. -/
private lemma setIntegral_gaussRatePath (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hc : Continuous fun t ↦ B t ω) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, gaussRatePath θ κ σ r₀ B s ω ∂timeMeasure
      = HullWhite.integratedMean θ κ r₀ t
        + ∫ x in (0 : ℝ)..t, Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω := by
  rw [HullWhite.integratedMean, ← intervalIntegral.integral_add
    ((HullWhite.continuous_deterministic θ hθ κ r₀).intervalIntegrable _ _)
    ((continuous_noise κ σ hc).intervalIntegrable _ _)]
  refine (integral_congr_ae (ae_of_all _ fun s ↦ ?_)).trans
    ((setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t)) fun x ↦
      HullWhite.deterministic θ κ r₀ x
        + Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω).trans
      (by rw [NNReal.coe_zero]))
  simp only [gaussRatePath, Real.toNNReal_coe]

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### The stochastic differential equation -/

section Equation

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- The short rate at time `t` is known from the path of `B` up to `t`. -/
theorem stronglyAdapted_gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (hB : StronglyAdapted ℱ B)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) : StronglyAdapted ℱ (gaussRatePath θ κ σ r₀ B) :=
  fun t ↦ (((measurable_expWienerIntegral (m := ℱ t)
    (fun s hs ↦ ((hB s).mono (ℱ.mono hs)).measurable) hBc κ σ).const_mul
      (Real.exp (-(κ * t)))).const_add (HullWhite.deterministic θ κ r₀ t)).stronglyMeasurable

/-- **The Gaussian short rate solves its stochastic differential equation**
`dr = (θ(t) − κ r) dt + σ dB`, `r_0 = r₀`, on every `[0, T]`, for a continuous forcing `θ` and every
real `κ` and `σ`. The filtration is any on which `B` is a Brownian motion. -/
theorem isScalarSDESolution_gaussRatePath (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) (κ σ r₀ : ℝ) (T : ℝ≥0) :
    IsScalarSDESolution (.singleton hB) (fun t r ↦ θ t - κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ r₀)
      (gaussRatePath θ κ σ r₀ B) := by
  have hc : IsPathIntegrableCoeff (fun (t : ℝ≥0) (x : Unit → ℝ) (_ : Unit) ↦ θ t - κ * x ())
      fun _ _ _ (_ : Unit) ↦ σ :=
    .of_continuous (by simp only [Function.uncurry_def]; fun_prop)
      (by simp only [Function.uncurry_def]; fun_prop)
  have hr := stronglyAdapted_gaussRatePath θ κ σ r₀ hB.stronglyAdapted hBc
  have hd (ω : Ω) : Continuous fun s : ℝ≥0 ↦ θ s - κ * gaussRatePath θ κ σ r₀ B s ω :=
    (hθ.comp NNReal.continuous_coe).sub ((continuous_gaussRatePath hθ κ σ r₀ (hBc ω)).const_mul κ)
  have hx : Measurable[ℱ 0] fun ω ↦ r₀ - σ * B 0 ω :=
    ((hB.stronglyAdapted 0).measurable.const_mul σ).const_sub r₀
  refine (isScalarSDESolution_iff_hasItoDifferential (b := fun t r ↦ θ t - κ * r)
    (σ := fun _ _ _ ↦ σ) (fun _ ↦ hBc) (hc T)).2 ⟨hr, fun ω ↦
      continuous_gaussRatePath hθ κ σ r₀ (hBc ω), ae_of_all _ fun ω ↦ ?_, ?_⟩
  · rw [gaussRatePath_eq_add_integral hθ κ σ r₀ (hBc ω)]
    simp
  · have h1 := HasItoDifferential.of_driftPath (T := T) (.singleton hB) (fun _ ↦ hBc) hx
      (a := fun s ω ↦ θ s - κ * gaussRatePath θ κ σ r₀ B s ω)
      (.of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous
        (fun t ↦ ((hr t).measurable.const_mul κ).const_sub (θ t) |>.stronglyMeasurable)
        fun ω _ ↦ (hd ω).continuousWithinAt) fun ω ↦ (hd ω).continuousOn)
      (ae_of_all _ fun _ _ _ ↦ rfl)
    refine (h1.add (HasItoDifferential.drift_add_brownian (.singleton hB) (fun _ ↦ hBc) T 0
      fun _ ↦ σ) (fun _ ↦ hBc)).congr (ae_of_all _ fun ω t _ ↦ ?_)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ add_zero _)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_add _
    rw [gaussRatePath_eq_add_integral hθ κ σ r₀ (hBc ω) t]
    simp only [driftPath, Fintype.sum_unique]
    ring

/-- **The Gaussian short rate is the only solution**: every solution of
`dr = (θ(t) − κ r) dt + σ dB` from `r₀` on `[0, T]` is `gaussRatePath`, almost surely, at all times
of `[0, T]`. -/
theorem ae_forall_eq_gaussRatePath {hB : IsFilteredPreBrownian B ℱ μ}
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) {κ σ r₀ : ℝ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsScalarSDESolution (.singleton hB) (fun t r ↦ θ t - κ * r)
      (fun _ _ _ ↦ σ) T (fun _ ↦ r₀) X) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = gaussRatePath θ κ σ r₀ B t ω := by
  refine hX.ae_forall_eq_of_lipschitzWith (K := ‖κ‖₊) (fun _ ↦ hBc)
    (fun t _ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    (fun _ _ ↦ LipschitzWith.const' fun _ ↦ σ)
    (isScalarSDESolution_gaussRatePath hB hBc hθ κ σ r₀ T) .rfl
  simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
  rw [← abs_mul, abs_sub_comm]
  exact (congrArg abs (by ring)).le

end Equation

/-! ### The rate at a time and its integral, as Wiener integrals -/

section Wiener

variable (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
  (hBc : ∀ ω, Continuous fun s ↦ B s ω)
include hBm hBc

/-- **`HullWhite.shortRate` is the value of the solution.** At each time `t` the Wiener
representation `α(t) + σ ∫₀ᵗ e^{−κ(t−u)} dB_u` is almost surely the solution of the short-rate
equation at `t`. -/
theorem shortRate_ae_eq_gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (hκ : 0 < κ) (t : ℝ≥0) :
    HullWhite.shortRate hB θ κ σ r₀ hκ t =ᵐ[μ] gaussRatePath θ κ σ r₀ B t := by
  filter_upwards [exp_neg_mul_expWienerIntegral_ae_eq hB hBm hBc κ σ t] with ω h
  exact congrArg (HullWhite.deterministic θ κ r₀ t + ·) h.symm

include hB in
/-- **The law of the solution**: `r_t` is normal with mean `α(t)` and variance
`σ² (1 − e^{−2κt}) / (2κ)`, for `κ > 0`. -/
theorem hasLaw_gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (hκ : 0 < κ) (t : ℝ≥0) :
    HasLaw (gaussRatePath θ κ σ r₀ B t)
      (gaussianReal (HullWhite.deterministic θ κ r₀ t) (vasicekSDEVariance σ κ t).toNNReal) μ :=
  (HullWhite.shortRate_hasLaw_gaussian hB θ κ σ r₀ hκ t).congr
    (shortRate_ae_eq_gaussRatePath hB hBm hBc θ κ σ r₀ hκ t).symm

/-- **`HullWhite.integratedRate` is the integral of the short rate**: for `κ > 0`, almost surely
`∫₀ᵀ r_s ds = ∫₀ᵀ α + σ ∫₀ᵀ (1 − e^{−κ(T−u)})/κ dB_u`. This is the exchange of the time integral
with the Wiener integral, proved by integrating by parts on each path. -/
theorem setIntegral_gaussRatePath_ae_eq_integratedRate (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hκ : 0 < κ) (T : ℝ≥0) :
    (fun ω ↦ ∫ s in Ioc 0 T, gaussRatePath θ κ σ r₀ B s ω ∂timeMeasure)
      =ᵐ[μ] HullWhite.integratedRate hB θ κ σ r₀ hκ T := by
  have hd (u : ℝ) : HasDerivAt (vasicekIntegratedKernel κ T) (-Real.exp (-(κ * (T - u)))) u :=
    (((hasDerivAt_neg_mul_sub κ T u).exp.const_sub 1).div_const κ).congr_deriv
      (by rw [neg_div, mul_div_cancel_right₀ _ hκ.ne'])
  filter_upwards [integral_exp_neg_mul_expWienerIntegral_ae_eq hB hBm hBc κ σ T
    (continuous_iff_continuousAt.2 fun u ↦ (hd u).continuousAt) hd
    (by simp [vasicekIntegratedKernel])] with ω h
  rw [setIntegral_gaussRatePath hθ κ σ r₀ (hBc ω), h]
  rfl

/-- **`HoLee.bondRate` is the integral of the short rate without mean reversion**: for `κ = 0`,
almost surely `∫₀ᵀ r_s ds = ∫₀ᵀ (r₀ + ∫₀ˢ θ) ds + σ ∫₀ᵀ (T − u) dB_u`. -/
theorem setIntegral_gaussRatePath_ae_eq_bondRate (hθ : Continuous θ) (σ r₀ : ℝ) (T : ℝ≥0) :
    (fun ω ↦ ∫ s in Ioc 0 T, gaussRatePath θ 0 σ r₀ B s ω ∂timeMeasure)
      =ᵐ[μ] HoLee.bondRate hB θ σ r₀ T := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ ↦ (T : ℝ) - u) (-Real.exp (-(0 * (T - u)))) u :=
    ((hasDerivAt_id u).const_sub (T : ℝ)).congr_deriv (by simp)
  filter_upwards [integral_exp_neg_mul_expWienerIntegral_ae_eq hB hBm hBc 0 σ T
    (continuous_iff_continuousAt.2 fun u ↦ (hd u).continuousAt) hd (sub_self _)] with ω h
  rw [setIntegral_gaussRatePath hθ 0 σ r₀ (hBc ω), h, integratedMean_zero]
  rfl

include hB in
/-- **The bond price of the short-rate model.** With the discount factor `exp(−∫₀ᵗ r_s ds)` of the
solution `r` of `dr = (θ(t) − κ r) dt + σ dB`, `κ > 0`, the price at `t` of one unit paid at `T` is
almost surely `A_t(T − t) exp(−B(T − t) r_t)`, the function `HullWhite.bondFormula` of the current
short rate. The information is that of the Brownian motion, and `μ` is read as the pricing
measure. -/
theorem bondPrice_gaussRatePath (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ) {t T : ℝ≥0}
    (htT : t ≤ T) :
    Contracts.bondPrice μ (natFiltration hBm) (Contracts.shortRateDiscount fun t ω ↦
        ∫ s in Ioc 0 t, gaussRatePath θ κ σ r₀ B s ω ∂timeMeasure) t T
      =ᵐ[μ] fun ω ↦ HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω) := by
  have hD (u : ℝ≥0) : Contracts.shortRateDiscount (fun t ω ↦
        ∫ s in Ioc 0 t, gaussRatePath θ κ σ r₀ B s ω ∂timeMeasure) u
      =ᵐ[μ] Contracts.shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ) u :=
    (setIntegral_gaussRatePath_ae_eq_integratedRate hB hBm hBc hθ κ σ r₀ hκ u).mono fun _ h ↦
      congrArg (fun x ↦ Real.exp (-x)) h
  filter_upwards [Contracts.bondPrice_congr (𝓕 := natFiltration hBm) (hD t) (hD T),
    Contracts.bondPrice_hullWhite hB hBm hθ κ σ r₀ hκ htT,
    shortRate_ae_eq_gaussRatePath hB hBm hBc θ κ σ r₀ hκ t] with ω h1 h2 h3
  rw [h1, HullWhite.bondFormula, ← h3, ← NNReal.coe_sub htT]
  exact h2

end Wiener

/-! ### The stochastic differential of the bond price -/

section Bond

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- **The bond-price equation of the Gaussian short rate**: along the short rate `r` with a
continuous forcing `θ`, for `κ ≠ 0`, the bond price `P_t = A_t(T − t) exp(−B(T − t) r_t)` satisfies

  `dP = r P dt − B(T − t) σ P dB`  on `[0, T]`.

Under the measure for which `B` is a Brownian motion the price grows at the short rate, whatever the
forcing. The filtration contains the null sets. -/
theorem hasItoDifferential_bondFormula (hB : IsFilteredPreBrownian B ℱ μ) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) {κ : ℝ} (hκ : κ ≠ 0) (σ r₀ : ℝ)
    (T : ℝ≥0) :
    HasItoDifferential (.singleton hB) T
      (fun t ω ↦ HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω))
      (fun t ω ↦ gaussRatePath θ κ σ r₀ B t ω
        * HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω))
      fun _ t ω ↦ -(vasicekBondB κ (T - t) * σ)
        * HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω) := by
  have hBd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ vasicekBondB κ (T - t))
      (-(1 - κ * vasicekBondB κ (T - t))) t :=
    HasDerivAt.comp_const_sub (T : ℝ) t (hasDerivAt_vasicekBondB hκ (T - t))
  have hVd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ vasicekBondV κ (T - t))
      (-vasicekBondB κ (T - t) ^ 2) t :=
    HasDerivAt.comp_const_sub (T : ℝ) t (hasDerivAt_vasicekBondV hκ (T - t))
  have hBcont : Continuous fun t : ℝ ↦ vasicekBondB κ (T - t) :=
    continuous_iff_continuousAt.2 fun t ↦ (hBd t).continuousAt
  have hf : Continuous fun s : ℝ ↦ θ s * vasicekBondB κ (T - s) := hθ.mul hBcont
  have hφ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ -(∫ s in t..T, θ s * vasicekBondB κ (T - s))
      + σ ^ 2 * vasicekBondV κ (T - t) / 2)
      (θ t * vasicekBondB κ (T - t) - σ ^ 2 * vasicekBondB κ (T - t) ^ 2 / 2) t :=
    ((intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t T)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).neg.add
        (((hVd t).const_mul (σ ^ 2)).div_const 2)).congr_deriv (by ring)
  have hr := (isScalarSDESolution_gaussRatePath hB hBc hθ κ σ r₀ T).hasItoDifferential
    (fun _ ↦ hBc) (by simp only [Function.uncurry_def]; fun_prop)
  have h := HasItoDifferential.exp_affine (ι := Unit) (I := univ)
    (ψ := fun _ t ↦ -vasicekBondB κ (T - t)) (ψ' := fun _ t ↦ 1 - κ * vasicekBondB κ (T - t))
    (fun _ ↦ hBc) h0 (fun _ ↦ hr) isOpen_univ (subset_univ _) (fun t _ ↦ hφ t)
    (fun _ t _ ↦ (hBd t).neg.congr_deriv (neg_neg _))
    ((hf.sub (((hBcont.pow 2).const_mul (σ ^ 2)).div_const 2)).continuousOn)
    fun _ ↦ (continuous_const.sub (hBcont.const_mul κ)).continuousOn
  simp only [Fintype.sum_unique, ← HullWhite.bondFormula_eq_exp] at h
  refine h.congr (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_
  · ring
  · ring

/-- **The Vasicek bond-price equation**, `dP = r P dt − B(T − t) σ P dB`, for the constant forcing
`θ ≡ κ·θ_v` and `κ ≠ 0`: the bond price is `vasicekBondFormula` at the remaining maturity. -/
theorem hasItoDifferential_vasicekBondFormula (hB : IsFilteredPreBrownian B ℱ μ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {κ : ℝ} (hκ : κ ≠ 0)
    (θ σ r₀ : ℝ) (T : ℝ≥0) :
    HasItoDifferential (.singleton hB) T
      (fun t ω ↦ vasicekBondFormula θ σ κ (T - t) (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω))
      (fun t ω ↦ gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω
        * vasicekBondFormula θ σ κ (T - t) (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω))
      fun _ t ω ↦ -(vasicekBondB κ (T - t) * σ)
        * vasicekBondFormula θ σ κ (T - t) (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω) := by
  simpa only [HullWhite.bondFormula_const θ σ hκ] using
    hasItoDifferential_bondFormula hB h0 hBc (continuous_const (y := κ * θ)) hκ σ r₀ T

end Bond

end MathFinLib.Rates
