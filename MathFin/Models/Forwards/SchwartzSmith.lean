/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Models.Rates.HullWhiteCalibration
public import MathFin.Probability.Brownian.Wiener.WienerIntegralExpMoment
public import MathFin.Probability.Brownian.Wiener.WienerIntegralFiltration
public import MathFin.Probability.Brownian.Wiener.WienerIntegralIndep

/-!
# The Schwartz–Smith two-factor commodity model

The Schwartz–Smith model reads the log spot of a commodity as the sum of a short-term
deviation $\chi$ and an equilibrium level $\xi$:

* $\chi_t = e^{-\kappa t}\chi_0 + \sigma_\chi\int_0^t e^{-\kappa(t-s)}\,dB^1_s$
  (`HullWhite.integratedRate` at zero forcing: Ornstein–Uhlenbeck — the $\lambda_\chi = 0$
  slice of the risk-neutral two-factor parameterization, alongside the $\gamma = 0$
  specialization of the published closed forms), and
* $\xi_t = \xi_0 + \nu t + \rho\sigma_\xi B^1_t + \sqrt{1-\rho^2}\,\sigma_\xi B^2_t$
  (drifted Brownian motion), with $B^1, B^2$ independent and correlation $\rho$,
* $\ln S_t = \chi_t + \xi_t$.

The module derives, from that Wiener representation and for $\kappa > 0$, $\rho^2 \le 1$:

* the joint law of $(\chi_t, \xi_t)$: jointly Gaussian with $\operatorname{cov}(\chi_t,\xi_t)
  = \rho\sigma_\chi\sigma_\xi(1-e^{-\kappa t})/\kappa$;
* the law of $\ln S_t$: Gaussian with mean $e^{-\kappa t}\chi_0 + \xi_0 + \nu t$ and variance
  $\sigma_\chi^2(1-e^{-2\kappa t})/(2\kappa) + \sigma_\xi^2 t$
  $+\ 2\rho\sigma_\chi\sigma_\xi(1-e^{-\kappa t})/\kappa$;
* $\ln \mathbb{E}[S_t] = \mathbb{E}[\ln S_t] + \frac12\operatorname{Var}[\ln S_t]$, and the
  long-run intercept of $\ln \mathbb{E}[S_t] - \nu t - \frac12\sigma_\xi^2 t$;
* the spot mean $\mathbb{E}[S_T]$ = `schwartzSmithSpotMean`, the closed form that the model reads
  as the zero-interest-rate futures price, the long-run intercept of its detrended logarithm, and
  the Gibson–Schwartz change of variables ($\xi_t = \ln S_t - \chi_t$; the convenience-yield
  reading $\delta_t = \kappa\chi_t$ has the expected log-spot drift
  $\nu - \kappa\,\mathbb{E}[\chi_t]$, which `schwartzSmithGsDrift` states for the derivative
  of $t \mapsto \mathbb{E}[\ln S_t]$).

The identification of $\mathbb{E}[S_T]$ with a quoted futures price is the zero-cost-of-carry
reading of the model, not proved here: the expectation is taken under an arbitrary probability
measure read as the pricing measure, and no pricing functional enters. That is why the closed form
is named the spot mean and not a price.

Two Gaussian tools are needed: linear combinations of the two factors are Gaussian, by merging
the drift-adjusted kernels into one integral per motion (the covariance entering through the
$L^2$ inner products of the Vasicek kernel and the window indicator; a private helper here), and
Wiener integrals against independent motions are independent
(`indepFun_wienerIntegral_of_indepFun`, in `Probability/Brownian/Wiener/WienerIntegralIndep`).

## Main definitions

* `schwartzSmithChi` — the short-term deviation $\chi_t$, as `HullWhite.integratedRate`
  at zero forcing.
* `schwartzSmithXi` — the equilibrium level $\xi_t$.
* `schwartzSmithLogSpot` — the log spot $\ln S_t = \chi_t + \xi_t$.
* `schwartzSmithTotalVariance` — the total variance of $\ln S_t$.
* `schwartzSmithSpotMean` — the closed form $\exp(e^{-\kappa T}\chi_0 + \xi_0
  + \nu T + v_T/2)$ with $v_T$ the total variance; proved to be $\mathbb{E}[S_T]$.

## Main results

* `schwartzSmithChi_hasLaw`, `schwartzSmithXi_hasLaw` — the Gaussian laws of the
  two factors.
* `schwartzSmithChiXi_covariance` — the cross-covariance of the two factors.
* `schwartzSmithChiXi_hasGaussianLaw` — the two factors are jointly Gaussian.
* `schwartzSmithLogSpot_hasLaw` — the Gaussian law of the log spot.
* `schwartzSmithLogSpot_mean`, `schwartzSmithLogSpot_variance` — its mean and total
  variance.
* `schwartzSmithExpectedSpot` — $\mathbb{E}[S_t]$, the lognormal mean.
* `schwartzSmithSpotMean_eq_integral` — the closed form is the expected terminal spot.
* `log_schwartzSmithSpotMean`, `log_schwartzSmithSpotMean_detrended_tendsto` — the logarithm of
  the spot mean and the long-run intercept limit of its detrended logarithm
  `ln 𝔼[S_T] − νT − σ_ξ²T/2`.
* `schwartzSmithGsDrift` — the convenience-yield drift reading: the derivative of
  `t ↦ 𝔼[ln S_t]` at `t > 0` is `ν − κ·𝔼[χ_t]`.

## References

* [K. Binkowski, P. He, N. Kordzakhia, P. Shevchenko, *On the Parameter Estimation in the
  Schwartz-Smith's Two-Factor Model*][BinkowskiEtAl2021], §2 (the source read: the open
  reproduction of the model and the closed forms used here, eq. (2) at `γ = 0` and eq. (3))
* [E. Schwartz, J. E. Smith, *Short-Term Variations and Long-Term Dynamics in Commodity
  Prices*][SchwartzSmith2000] (the model's origin; the 2000 paper itself was not read)
* [E. S. Schwartz, *The Stochastic Behavior of Commodity Prices: Implications for Valuation
  and Hedging*][Schwartz1997] (the one-factor predecessor)

## Tags

Schwartz-Smith model, two-factor commodity model, Ornstein-Uhlenbeck, spot mean, futures price,
Gibson-Schwartz, convenience yield, MSC 91G20, MSC 60G15, JEL Q02
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal InnerProductSpace
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B B₁ B₂ : ℝ≥0 → Ω → ℝ}

/-! ### The model -/

/-- **The short-term deviation** `χ_t` of the Schwartz–Smith model: the Ornstein–Uhlenbeck
integral `HullWhite.integratedRate` at zero forcing, with speed `κ`, volatility `σ_χ` and
initial value `χ₀`. -/
noncomputable def schwartzSmithChi (hB : IsPreBrownianReal B μ) (κ σ x₀ : ℝ) (hκ : 0 < κ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  HullWhite.integratedRate hB (fun _ ↦ 0) κ σ x₀ hκ t ω

/-- **The equilibrium level** `ξ_t` of the Schwartz–Smith model: the drifted Brownian motion
`ξ₀ + νt` with volatility `σ_ξ`, correlated with the `χ`-driver through `ρ`:
`ξ_t = ξ₀ + νt + ρσ_ξ B¹_t + √(1−ρ²) σ_ξ B²_t`, both Brownian values carried as Wiener
integrals of the whole-window indicator. For `ρ² > 1` the square root is junk; the
correlation constraint `ρ² ≤ 1` is a hypothesis of every theorem below that reads
this factor. -/
noncomputable def schwartzSmithXi (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (ξ₀ ν ρ σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ξ₀ + ν * (t : ℝ)
    + ρ * σ * (wienerIntegralLp B₁ hB₁ t (stepIndicatorLp t (StepIndex.whole t))) ω
    + Real.sqrt (1 - ρ ^ 2) * σ
      * (wienerIntegralLp B₂ hB₂ t (stepIndicatorLp t (StepIndex.whole t))) ω

/-- **The log spot** of the Schwartz–Smith model: `ln S_t = χ_t + ξ_t`. -/
noncomputable def schwartzSmithLogSpot (hB₁ : IsPreBrownianReal B₁ μ)
    (hB₂ : IsPreBrownianReal B₂ μ) (κ σ₁ x₀ ξ₀ ν ρ σ₂ : ℝ) (hκ : 0 < κ) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω + schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω

/-! ### The kernel integrals the variance formula needs -/

private lemma deterministic_zero_eq (κ x₀ : ℝ) (t : ℝ≥0) :
    HullWhite.deterministic (fun _ ↦ (0 : ℝ)) κ x₀ (t : ℝ) = x₀ * Real.exp (-(κ * (t : ℝ))) := by
  simp [HullWhite.deterministic, mul_comm]

private lemma integral_vasicekKernel_eq (κ : ℝ) (hκ : κ ≠ 0) (T : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ) ((T : ℝ)), vasicekKernel κ (T : ℝ) s ∂volume
      = (1 - Real.exp (-(κ * (T : ℝ)))) / κ := by
  rw [← intervalIntegral.integral_of_le T.coe_nonneg]
  have hd : ∀ u : ℝ, HasDerivAt (fun v ↦ Real.exp (-(κ * ((T : ℝ) - v))) / κ)
      (vasicekKernel κ (T : ℝ) u) u := by
    intro u
    have hh : HasDerivAt (fun v : ℝ ↦ (T : ℝ) - v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (T : ℝ)
    have hmul : HasDerivAt (fun v : ℝ ↦ -((κ : ℝ) * ((T : ℝ) - v))) κ u := by
      simpa using hh.const_mul (-(κ : ℝ))
    have hexp := ((Real.hasDerivAt_exp _).comp u hmul).div_const κ
    rw [show ∀ x : ℝ, Real.exp x * κ / κ = Real.exp x
      from fun x ↦ by rw [mul_div_assoc, div_self hκ, mul_one]] at hexp
    rw [vasicekKernel]
    exact hexp
  have hinteg : IntervalIntegrable (vasicekKernel κ (T : ℝ)) volume 0 (T : ℝ) := by
    apply Continuous.intervalIntegrable
    unfold vasicekKernel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hinteg]
  norm_num
  field_simp

private lemma norm_vasicekKernelLp_sq (κ : ℝ) (hκ : 0 < κ) (t : ℝ≥0) :
    ‖(vasicekKernelLp κ hκ.le t : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) ((t : ℝ)))))‖ ^ 2
      = vasicekSDEVariance 1 κ (t : ℝ) := by
  rw [lp_two_norm_sq, vasicekKernelLp,
    MemLp.integral_sq_toLp (vasicekKernel_memLp κ hκ.le t),
    vasicekKernel_integral_sq κ hκ.ne' t]
  unfold vasicekSDEVariance
  ring

private lemma inner_kernel_stepIndicator (κ : ℝ) (hκ : 0 < κ) (t : ℝ≥0) :
    ⟪vasicekKernelLp κ hκ.le t, stepIndicatorLp t (StepIndex.whole t)⟫_ℝ
      = (1 - Real.exp (-(κ * (t : ℝ)))) / κ := by
  rw [real_inner_comm, inner_stepIndicatorLp_whole, vasicekKernelLp,
    MeasureTheory.integral_congr_ae (MemLp.coeFn_toLp (vasicekKernel_memLp κ hκ.le t))]
  exact integral_vasicekKernel_eq κ hκ.ne' t

/-- The variance quadratic form at the kernel level: `A²‖k‖² + 2AB⟪k,w⟫ + B²‖w‖²` is the norm
square of `A•k + B•w`, so it is nonnegative. -/
private lemma kernelQuad_nonneg (κ : ℝ) (hκ : 0 < κ) (t : ℝ≥0) (A B : ℝ) :
    0 ≤ A ^ 2 * vasicekSDEVariance 1 κ (t : ℝ)
      + 2 * (A * B) * ((1 - Real.exp (-(κ * (t : ℝ)))) / κ) + B ^ 2 * (t : ℝ) := by
  have h := norm_smul_add_smul_sq_real A B (vasicekKernelLp κ hκ.le t)
    (stepIndicatorLp t (StepIndex.whole t))
  rw [norm_vasicekKernelLp_sq κ hκ t, inner_kernel_stepIndicator κ hκ t,
    norm_stepIndicatorLp_whole_sq t] at h
  rw [← h]
  positivity

/-- The variance quadratic form of `a·χ_t + b·ξ_t` splits along the two motions: the `B¹`-leg
`A = aσ_χ`, `B = bρσ_ξ` (the kernel quadratic form) plus the `B²`-leg `C = b√(1−ρ²)σ_ξ`. -/
private lemma ssQuadratic_eq (a b : ℝ) {κ σ₁ σ₂ ρ : ℝ} (hκ : 0 < κ) (t : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    a ^ 2 * vasicekSDEVariance σ₁ κ t
        + 2 * (a * b) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * t))) / κ) + b ^ 2 * σ₂ ^ 2 * t
      = ((a * σ₁) ^ 2 * vasicekSDEVariance 1 κ t
          + 2 * ((a * σ₁) * (b * ρ * σ₂)) * ((1 - Real.exp (-(κ * t))) / κ)
          + (b * ρ * σ₂) ^ 2 * t) + (b * Real.sqrt (1 - ρ ^ 2) * σ₂) ^ 2 * t := by
  rw [show (b * Real.sqrt (1 - ρ ^ 2) * σ₂) ^ 2 = b ^ 2 * (1 - ρ ^ 2) * σ₂ ^ 2 from by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hρ : (0 : ℝ) ≤ 1 - ρ ^ 2)]]
  simp only [vasicekSDEVariance]
  field_simp
  ring

/-- The quadratic form of the log-spot variance is nonnegative: the covariance matrix of
`(χ_t, ξ_t)` is positive semidefinite, by the Gram form `ssQuadratic_eq`. -/
private lemma ssQuadratic_nonneg (a b : ℝ) {κ σ₁ σ₂ ρ : ℝ} (hκ : 0 < κ) (t : ℝ≥0)
    (hρ : ρ ^ 2 ≤ 1) :
    0 ≤ a ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
      + 2 * (a * b) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
      + b ^ 2 * σ₂ ^ 2 * (t : ℝ) := by
  rw [ssQuadratic_eq a b hκ (t : ℝ) hρ]
  exact add_nonneg (kernelQuad_nonneg κ hκ t _ _) (mul_nonneg (sq_nonneg _) t.coe_nonneg)

/-- **Linear combinations of the two factors are Gaussian.** For every `a b`, the variable
`a·χ_t + b·ξ_t` is Gaussian with mean `a·χ₀e^{−κt} + b·(ξ₀ + νt)` and variance
`a²·v_χ + 2ab·cov + b²·v_ξ`, where `v_χ = vasicekSDEVariance σ_χ κ t`, `v_ξ = σ_ξ²t` and
`cov = ρσ_χσ_ξ(1−e^{−κt})/κ` — the independence of the two motions feeding the
`√(1−ρ²)`-leg and the Vasicek isometry feeding the rest. -/
private theorem hasLaw_linearCombination (hB₁ : IsPreBrownianReal B₁ μ)
    (hB₂ : IsPreBrownianReal B₂ μ) (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) (a b : ℝ) :
    HasLaw (fun ω ↦ a * schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω
        + b * schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω)
      (gaussianReal
        (a * (x₀ * Real.exp (-(κ * (t : ℝ)))) + b * (ξ₀ + ν * (t : ℝ)))
        ((a ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
            + 2 * (a * b) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
            + b ^ 2 * σ₂ ^ 2 * (t : ℝ)).toNNReal)) μ := by
  set k : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) ((t : ℝ)))) :=
    vasicekKernelLp κ hκ.le t with hkeq
  set w : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) ((t : ℝ)))) :=
    stepIndicatorLp t (StepIndex.whole t) with hweq
  set A : ℝ := a * σ₁ with hA
  set Bc : ℝ := b * ρ * σ₂ with hBc
  set C : ℝ := b * Real.sqrt (1 - ρ ^ 2) * σ₂ with hC
  set c₀ : ℝ := a * (x₀ * Real.exp (-(κ * (t : ℝ)))) + b * (ξ₀ + ν * (t : ℝ)) with hc₀
  have hk2 : ‖k‖ ^ 2 = vasicekSDEVariance 1 κ (t : ℝ) := by
    rw [hkeq]; exact norm_vasicekKernelLp_sq κ hκ t
  have hkw : ⟪k, w⟫_ℝ = (1 - Real.exp (-(κ * (t : ℝ)))) / κ := by
    rw [hkeq, hweq]; exact inner_kernel_stepIndicator κ hκ t
  have hw2 : ‖w‖ ^ 2 = (t : ℝ) := by rw [hweq]; exact norm_stepIndicatorLp_whole_sq t
  have hu : ‖A • k + Bc • w‖ ^ 2
      = A ^ 2 * ‖k‖ ^ 2 + 2 * (A * Bc) * ⟪k, w⟫_ℝ + Bc ^ 2 * ‖w‖ ^ 2 :=
    norm_smul_add_smul_sq_real A Bc k w
  have hintu : ∫ s in Set.Ioc (0 : ℝ) ((t : ℝ)), ((A • k + Bc • w) s) ^ 2 ∂volume
      = A ^ 2 * vasicekSDEVariance 1 κ (t : ℝ)
        + 2 * (A * Bc) * ((1 - Real.exp (-(κ * (t : ℝ)))) / κ) + Bc ^ 2 * (t : ℝ) := by
    rw [← lp_two_norm_sq, hu, hk2, hkw, hw2]
  have hIu := wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB₁ t (A • k + Bc • w) hintu
  have hintv : ∫ s in Set.Ioc (0 : ℝ) ((t : ℝ)), ((C • w) s) ^ 2 ∂volume = C ^ 2 * (t : ℝ) := by
    rw [← lp_two_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw2]
  have hIv := wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB₂ t (C • w) hintv
  have hinds := indepFun_wienerIntegral_of_indepFun hB₁ hB₂ h₁m h₂m hind t (A • k + Bc • w) (C • w)
  have hsum : HasLaw (fun ω ↦ (wienerIntegralLp B₁ hB₁ t (A • k + Bc • w)) ω
      + (wienerIntegralLp B₂ hB₂ t (C • w)) ω) _ μ :=
    ⟨by fun_prop, gaussianReal_add_gaussianReal_of_indepFun hinds hIu hIv⟩
  have hshift := gaussianReal_const_add hsum c₀
  have hae : (fun ω ↦ a * schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω
      + b * schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω)
      =ᵐ[μ] (fun ω ↦ c₀ + ((wienerIntegralLp B₁ hB₁ t (A • k + Bc • w)) ω
        + (wienerIntegralLp B₂ hB₂ t (C • w)) ω)) := by
    filter_upwards [wienerIntegralLp_smul_add_smul_ae hB₁ t A Bc k w,
      wienerIntegralLp_smul_ae hB₂ t C w] with ω h1 h2
    have hchi : schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω
        = x₀ * Real.exp (-(κ * (t : ℝ))) + σ₁ * (wienerIntegralLp B₁ hB₁ t k) ω := by
      rw [schwartzSmithChi, HullWhite.integratedRate, deterministic_zero_eq]
    rw [hchi, hkeq]
    simp only [schwartzSmithXi, hweq]
    rw [h1, h2]
    ring
  have hX : 0 ≤ A ^ 2 * vasicekSDEVariance 1 κ (t : ℝ)
      + 2 * (A * Bc) * ((1 - Real.exp (-(κ * (t : ℝ)))) / κ) + Bc ^ 2 * (t : ℝ) := by
    rw [← hintu]
    exact integral_nonneg fun s ↦ sq_nonneg _
  have hY : 0 ≤ C ^ 2 * (t : ℝ) := mul_nonneg (sq_nonneg C) t.coe_nonneg
  have hZ : a ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
        + 2 * (a * b) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
        + b ^ 2 * σ₂ ^ 2 * (t : ℝ)
      = (A ^ 2 * vasicekSDEVariance 1 κ (t : ℝ)
          + 2 * (A * Bc) * ((1 - Real.exp (-(κ * (t : ℝ)))) / κ) + Bc ^ 2 * (t : ℝ))
        + C ^ 2 * (t : ℝ) := ssQuadratic_eq a b hκ (t : ℝ) hρ
  have hZ0 : 0 ≤ a ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
        + 2 * (a * b) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
        + b ^ 2 * σ₂ ^ 2 * (t : ℝ) := by
    rw [hZ]
    exact add_nonneg hX hY
  have hℓ : gaussianReal ((0 : ℝ) + 0 + c₀)
      (((A ^ 2 * vasicekSDEVariance 1 κ (t : ℝ)
          + 2 * (A * Bc) * ((1 - Real.exp (-(κ * (t : ℝ)))) / κ) + Bc ^ 2 * (t : ℝ)).toNNReal
        + (C ^ 2 * (t : ℝ)).toNNReal : ℝ≥0))
      = gaussianReal c₀
        ((a ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
          + 2 * (a * b) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
          + b ^ 2 * σ₂ ^ 2 * (t : ℝ)).toNNReal) := by
    refine congr (congrArg gaussianReal
      (show ((0 : ℝ) + 0 + c₀) = c₀ from by norm_num)) (NNReal.eq ?_)
    rw [NNReal.coe_add, Real.coe_toNNReal _ hX, Real.coe_toNNReal _ hY,
      Real.coe_toNNReal _ hZ0]
    exact hZ.symm
  rw [← hℓ]
  exact hshift.congr hae

/-! ### The laws of the model -/

/-- **The law of the short-term deviation**: `χ_t ~ N(χ₀e^{−κt}, vasicekSDEVariance σ_χ κ t)` —
`HullWhite.integratedRate` at zero forcing, by `integratedRate_hasLaw_gaussian`. -/
theorem schwartzSmithChi_hasLaw (hB₁ : IsPreBrownianReal B₁ μ) {κ σ₁ x₀ : ℝ} (hκ : 0 < κ)
    (t : ℝ≥0) :
    HasLaw (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t)
      (gaussianReal (x₀ * Real.exp (-(κ * (t : ℝ)))) (vasicekSDEVariance σ₁ κ (t : ℝ)).toNNReal)
      μ := by
  have h := HullWhite.integratedRate_hasLaw_gaussian hB₁ (fun _ ↦ 0) κ σ₁ x₀ hκ t
  rw [deterministic_zero_eq] at h
  exact HasLaw.congr h (Filter.Eventually.of_forall (fun ω ↦ rfl))

/-- **The law of the equilibrium level**: `ξ_t ~ N(ξ₀ + νt, σ_ξ²t)` — the drifted Brownian
motion, from the linear-combination workhorse at `a = 0, b = 1`. -/
theorem schwartzSmithXi_hasLaw (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    HasLaw (schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t)
      (gaussianReal (ξ₀ + ν * (t : ℝ)) ((σ₂ ^ 2 * (t : ℝ)).toNNReal)) μ := by
  have h := hasLaw_linearCombination hB₁ hB₂ h₁m h₂m hind hκ hρ t
    (a := 0) (b := 1) (σ₁ := σ₁) (σ₂ := σ₂) (x₀ := x₀) (ξ₀ := ξ₀) (ν := ν)
  have hℓ : gaussianReal (0 * (x₀ * Real.exp (-(κ * (t : ℝ)))) + 1 * (ξ₀ + ν * (t : ℝ)))
      ((0 ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
        + 2 * (0 * 1) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
        + 1 ^ 2 * σ₂ ^ 2 * (t : ℝ)).toNNReal)
    = gaussianReal (ξ₀ + ν * (t : ℝ)) ((σ₂ ^ 2 * (t : ℝ)).toNNReal) :=
    (by
      rw [show ((0 : ℝ) * (x₀ * Real.exp (-(κ * (t : ℝ)))) + 1 * (ξ₀ + ν * (t : ℝ)))
            = ξ₀ + ν * (t : ℝ) from by
        push_cast [one_pow, one_mul, zero_mul, zero_add, zero_div]; simp,
        show ((0 ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
          + 2 * (0 * 1) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
          + 1 ^ 2 * σ₂ ^ 2 * (t : ℝ) : ℝ)).toNNReal
          = (σ₂ ^ 2 * (t : ℝ)).toNNReal from by
        push_cast [one_pow, one_mul, zero_mul, zero_add, zero_div]; simp])
  rw [hℓ] at h
  exact HasLaw.congr h (Filter.Eventually.of_forall (by intro ω; ring))

/-- **The law of the log spot**: `ln S_t ~ N(x₀e^{−κt} + ξ₀ + νt, v_t)` with `v_t` the total
variance — the workhorse at `a = b = 1`. -/
theorem schwartzSmithLogSpot_hasLaw (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    HasLaw (schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ t)
      (gaussianReal (x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ)))
        ((vasicekSDEVariance σ₁ κ (t : ℝ)
            + 2 * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
            + σ₂ ^ 2 * (t : ℝ)).toNNReal)) μ := by
  have h := hasLaw_linearCombination hB₁ hB₂ h₁m h₂m hind hκ hρ t
    (a := 1) (b := 1) (σ₁ := σ₁) (σ₂ := σ₂) (x₀ := x₀) (ξ₀ := ξ₀) (ν := ν)
  have hℓ : gaussianReal (1 * (x₀ * Real.exp (-(κ * (t : ℝ)))) + 1 * (ξ₀ + ν * (t : ℝ)))
      ((1 ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
        + 2 * (1 * 1) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
        + 1 ^ 2 * σ₂ ^ 2 * (t : ℝ)).toNNReal)
    = gaussianReal (x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ)))
      ((vasicekSDEVariance σ₁ κ (t : ℝ)
        + 2 * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
        + σ₂ ^ 2 * (t : ℝ)).toNNReal) :=
    (by
      rw [show ((1 : ℝ) * (x₀ * Real.exp (-(κ * (t : ℝ)))) + 1 * (ξ₀ + ν * (t : ℝ)))
            = x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ)) from by
        push_cast [one_pow, one_mul]; ring,
        show (((1 : ℝ) ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
          + 2 * (1 * 1) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
          + 1 ^ 2 * σ₂ ^ 2 * (t : ℝ) : ℝ)).toNNReal
          = (vasicekSDEVariance σ₁ κ (t : ℝ)
            + 2 * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
            + σ₂ ^ 2 * (t : ℝ)).toNNReal from by
        push_cast [one_pow, one_mul]; ring])
  rw [hℓ] at h
  exact HasLaw.congr h (Filter.Eventually.of_forall (by
    intro ω
    simp only [schwartzSmithLogSpot]
    ring))

/-- **The expected log spot**: `𝔼[ln S_t] = χ₀e^{−κt} + ξ₀ + νt`. -/
theorem schwartzSmithLogSpot_mean (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    ∫ ω, schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ t ω ∂μ
      = x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ)) :=
  (schwartzSmithLogSpot_hasLaw hB₁ hB₂ h₁m h₂m hind hκ hρ t).integral_eq.trans
    integral_id_gaussianReal

/-- **The total variance of the log spot** `v_T`:
`v_T = σ_χ²(1−e^{−2κT})/(2κ) + σ_ξ²T + 2ρσ_χσ_ξ(1−e^{−κT})/κ`. Outside the `ρ² ≤ 1`
hypothesis the quadratic form need not be a variance — it can be negative — so the
`v_T` reading (like the `√(1−ρ²)` leg of `schwartzSmithXi`) is meaningful on the model's
parameter region only. -/
noncomputable def schwartzSmithTotalVariance (κ σ₁ σ₂ ρ : ℝ) (t : ℝ≥0) : ℝ :=
  vasicekSDEVariance σ₁ κ (t : ℝ)
    + 2 * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ) + σ₂ ^ 2 * (t : ℝ)

/-- **The variance of the log spot is the total variance.** -/
theorem schwartzSmithLogSpot_variance (hB₁ : IsPreBrownianReal B₁ μ)
    (hB₂ : IsPreBrownianReal B₂ μ) (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    Var[schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ t; μ]
      = schwartzSmithTotalVariance κ σ₁ σ₂ ρ t := by
  rw [(schwartzSmithLogSpot_hasLaw hB₁ hB₂ h₁m h₂m hind hκ hρ t
    (σ₁ := σ₁) (σ₂ := σ₂) (x₀ := x₀) (ξ₀ := ξ₀) (ν := ν)).variance_eq,
    variance_id_gaussianReal]
  unfold schwartzSmithTotalVariance
  rw [Real.coe_toNNReal _
    (by
      have hq := ssQuadratic_nonneg 1 1 (σ₁ := σ₁) (σ₂ := σ₂) hκ t hρ
      simpa using hq)]

/-- **The cross-covariance of the two factors**:
`cov(χ_t, ξ_t) = ρσ_χσ_ξ(1 − e^{−κt})/κ`, by polarizing the variance of the sum. -/
theorem schwartzSmithChiXi_covariance (hB₁ : IsPreBrownianReal B₁ μ)
    (hB₂ : IsPreBrownianReal B₂ μ) (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    cov[schwartzSmithChi hB₁ κ σ₁ x₀ hκ t, schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t; μ]
      = ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ := by
  have hχlaw := schwartzSmithChi_hasLaw (σ₁ := σ₁) (x₀ := x₀) hB₁ hκ t
  have hξlaw := schwartzSmithXi_hasLaw
    (σ₂ := σ₂) (ξ₀ := ξ₀) (ν := ν) (σ₁ := σ₁) (x₀ := x₀) hB₁ hB₂ h₁m h₂m hind hκ hρ t
  have hVSlaw := schwartzSmithLogSpot_hasLaw
    (σ₁ := σ₁) (σ₂ := σ₂) (x₀ := x₀) (ξ₀ := ξ₀) (ν := ν) hB₁ hB₂ h₁m h₂m hind hκ hρ t
  have hmemχ : MemLp (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t) 2 μ :=
    (⟨hχlaw.aemeasurable, by rw [hχlaw.map_eq]; infer_instance⟩ :
      HasGaussianLaw (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t) μ).memLp_two
  have hmemξ : MemLp (schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t) 2 μ :=
    (⟨hξlaw.aemeasurable, by rw [hξlaw.map_eq]; infer_instance⟩ :
      HasGaussianLaw (schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t) μ).memLp_two
  have hVχ : Var[schwartzSmithChi hB₁ κ σ₁ x₀ hκ t; μ]
      = vasicekSDEVariance σ₁ κ (t : ℝ) := by
    rw [hχlaw.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ₁ hκ t.coe_nonneg)]
  have hVξ : Var[schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t; μ] = σ₂ ^ 2 * (t : ℝ) := by
    rw [hξlaw.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ₂) t.coe_nonneg)]
  have hVS : Var[schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ t; μ]
      = schwartzSmithTotalVariance κ σ₁ σ₂ ρ t := by
    rw [hVSlaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (by
      have hq := ssQuadratic_nonneg 1 1 (σ₁ := σ₁) (σ₂ := σ₂) hκ t hρ
      simpa using hq)]
    rfl
  have hvaradd := variance_add hmemχ hmemξ
  rw [show (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t + schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t)
      = schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ t from rfl] at hvaradd
  rw [hVχ, hVS, hVξ] at hvaradd
  simp only [schwartzSmithTotalVariance] at hvaradd
  linear_combination -(hvaradd / 2)

/-- **The two factors are jointly Gaussian** with the covariance above — every linear
functional `a·χ_t + b·ξ_t` is Gaussian (the workhorse). -/
theorem schwartzSmithChiXi_hasGaussianLaw (hB₁ : IsPreBrownianReal B₁ μ)
    (hB₂ : IsPreBrownianReal B₂ μ) (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    HasGaussianLaw (fun ω ↦ (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω,
      schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω)) μ := by
  have hχlaw := schwartzSmithChi_hasLaw (σ₁ := σ₁) (x₀ := x₀) hB₁ hκ t
  have hξlaw := schwartzSmithXi_hasLaw
    (σ₂ := σ₂) (ξ₀ := ξ₀) (ν := ν) (σ₁ := σ₁) (x₀ := x₀) hB₁ hB₂ h₁m h₂m hind hκ hρ t
  have hχmeas := hχlaw.aemeasurable
  have hξmeas := hξlaw.aemeasurable
  refine ⟨hχmeas.prodMk hξmeas, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  have hLap (p : ℝ × ℝ) : L p = p.1 * L (1, 0) + p.2 * L (0, 1) := by
    obtain ⟨p₁, p₂⟩ := p
    have hp : (p₁, p₂) = p₁ • ((1 : ℝ), 0) + p₂ • ((0 : ℝ), 1) := by
      simp [Prod.smul_def, smul_eq_mul]
    rw [hp, map_add, map_smul, map_smul]
    simp
  rw [AEMeasurable.map_map_of_aemeasurable (by
      exact (by fun_prop : Measurable L).aemeasurable : AEMeasurable L (μ.map fun ω ↦
        (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω, schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω)))
    (AEMeasurable.prodMk hχmeas hξmeas)]
  rw [show (L ∘ (fun ω ↦ (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω,
        schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω)))
    = fun ω ↦ L (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω,
      schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω) from rfl]
  rw [Measure.map_congr
    (g := fun ω ↦ schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω * L (1, 0)
      + schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω * L (0, 1))
    (Filter.Eventually.of_forall (fun ω ↦ by
      rw [hLap (schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω,
        schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω)]))]
  rw [Measure.map_congr
    (g := fun ω ↦ L (1, 0) * schwartzSmithChi hB₁ κ σ₁ x₀ hκ t ω
      + L (0, 1) * schwartzSmithXi hB₁ hB₂ ξ₀ ν ρ σ₂ t ω)
    (Filter.Eventually.of_forall (fun ω ↦ by ring))]
  exact ⟨L (1, 0) * (x₀ * Real.exp (-(κ * (t : ℝ)))) + L (0, 1) * (ξ₀ + ν * (t : ℝ)),
    ((L (1, 0)) ^ 2 * vasicekSDEVariance σ₁ κ (t : ℝ)
      + 2 * ((L (1, 0)) * (L (0, 1))) * (ρ * σ₁ * σ₂ * (1 - Real.exp (-(κ * (t : ℝ)))) / κ)
      + (L (0, 1)) ^ 2 * σ₂ ^ 2 * (t : ℝ)).toNNReal,
    (hasLaw_linearCombination hB₁ hB₂ h₁m h₂m hind hκ hρ t (L (1, 0)) (L (0, 1))).map_eq⟩

/-! ### The expected spot, the spot mean and the long-run intercept -/

/-- **The expected spot**: `ln 𝔼[S_t] = 𝔼[ln S_t] + v_t/2` — the Gaussian
moment-generating function at 1, with the total variance nonnegative. -/
theorem schwartzSmithExpectedSpot (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (t : ℝ≥0) :
    ∫ ω, Real.exp (schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ t ω) ∂μ
      = Real.exp (x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ))
        + schwartzSmithTotalVariance κ σ₁ σ₂ ρ t / 2) := by
  have hL := schwartzSmithLogSpot_hasLaw hB₁ hB₂ h₁m h₂m hind hκ hρ t
    (σ₁ := σ₁) (σ₂ := σ₂) (x₀ := x₀) (ξ₀ := ξ₀) (ν := ν)
  have hpos : 0 ≤ schwartzSmithTotalVariance κ σ₁ σ₂ ρ t := by
    unfold schwartzSmithTotalVariance
    have hq := ssQuadratic_nonneg 1 1 (σ₁ := σ₁) (σ₂ := σ₂) hκ t hρ
    simpa using hq
  have hmgf := congrFun (mgf_fun_id_gaussianReal
    (μ := x₀ * Real.exp (-(κ * (t : ℝ))) + (ξ₀ + ν * (t : ℝ)))
    (v := (schwartzSmithTotalVariance κ σ₁ σ₂ ρ t).toNNReal)) 1
  simp only [mgf, one_mul, mul_one, one_pow] at hmgf
  rw [← Real.coe_toNNReal _ hpos, ← hmgf]
  exact hL.integral_comp (f := Real.exp) Real.continuous_exp.aestronglyMeasurable

/-- **The spot mean** `exp(χ₀e^{−κT} + ξ₀ + νT + v_T/2)`, meaningful on the model's parameter
region `κ > 0, ρ² ≤ 1` where `v_T` is a variance. `schwartzSmithSpotMean_eq_integral` shows it
is `𝔼[S_T]`. The model reads this expectation as the zero-interest-rate futures price; that
reading is not proved here (no pricing functional enters), which is why the closed form is named
for what is proved. -/
noncomputable def schwartzSmithSpotMean (κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ) (T : ℝ≥0) : ℝ :=
  Real.exp (x₀ * Real.exp (-(κ * (T : ℝ))) + (ξ₀ + ν * (T : ℝ))
    + schwartzSmithTotalVariance κ σ₁ σ₂ ρ T / 2)

/-- **The spot mean is the expected terminal spot.** -/
theorem schwartzSmithSpotMean_eq_integral (hB₁ : IsPreBrownianReal B₁ μ)
    (hB₂ : IsPreBrownianReal B₂ μ) (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) (T : ℝ≥0) :
    ∫ ω, Real.exp (schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ T ω) ∂μ
      = schwartzSmithSpotMean κ σ₁ σ₂ x₀ ξ₀ ν ρ T :=
  schwartzSmithExpectedSpot hB₁ hB₂ h₁m h₂m hind hκ hρ T

/-- **The log spot mean**: `ln 𝔼[S_T] = χ₀e^{−κT} + ξ₀ + νT + v_T/2`. -/
theorem log_schwartzSmithSpotMean {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (T : ℝ≥0) :
    Real.log (schwartzSmithSpotMean κ σ₁ σ₂ x₀ ξ₀ ν ρ T)
      = x₀ * Real.exp (-(κ * (T : ℝ))) + (ξ₀ + ν * (T : ℝ))
        + schwartzSmithTotalVariance κ σ₁ σ₂ ρ T / 2 := by
  rw [schwartzSmithSpotMean, Real.log_exp]

/-- The detrended log spot mean: the closed form of `ln 𝔼[S_T] − νT − σ_ξ²T/2`. -/
private theorem log_schwartzSmithSpotMean_detrended {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (T : ℝ≥0) :
    Real.log (schwartzSmithSpotMean κ σ₁ σ₂ x₀ ξ₀ ν ρ T) - ν * (T : ℝ)
        - σ₂ ^ 2 * (T : ℝ) / 2
      = x₀ * Real.exp (-(κ * (T : ℝ))) + ξ₀
        + σ₁ ^ 2 / (4 * κ) * (1 - Real.exp (-(2 * κ * (T : ℝ))))
        + ρ * σ₁ * σ₂ / κ * (1 - Real.exp (-(κ * (T : ℝ)))) := by
  rw [log_schwartzSmithSpotMean T]
  simp only [schwartzSmithTotalVariance, vasicekSDEVariance]
  ring

/-- **The long-run intercept**: the detrended log spot mean `ln 𝔼[S_T] − νT − σ_ξ²T/2` converges,
as `T → ∞`, to `ξ₀ + σ_χ²/(4κ) + ρσ_χσ_ξ/κ`: the short-term deviation's contributions (the
`e^{−κT}`-terms) vanish, leaving the long-run level inflated by half the saturated OU variance and
the covariance term. -/
theorem log_schwartzSmithSpotMean_detrended_tendsto {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T : ℝ≥0 ↦ Real.log (schwartzSmithSpotMean κ σ₁ σ₂ x₀ ξ₀ ν ρ T)
        - ν * (T : ℝ) - σ₂ ^ 2 * (T : ℝ) / 2)
      atTop (𝓝 (ξ₀ + σ₁ ^ 2 / (4 * κ) + ρ * σ₁ * σ₂ / κ)) := by
  have hE1 : Tendsto (fun T : ℝ ↦ Real.exp (-(κ * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hκ).2 tendsto_id)
  have hE2 : Tendsto (fun T : ℝ ↦ Real.exp (-(2 * κ * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by linarith : (0 : ℝ) < 2 * κ)).2 tendsto_id)
  have hc1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hcξ : Tendsto (fun _ : ℝ ↦ ξ₀) atTop (𝓝 ξ₀) := tendsto_const_nhds
  have h := (((hE1.const_mul x₀).add hcξ).add
      ((hc1.sub hE2).const_mul (σ₁ ^ 2 / (4 * κ)))).add
    ((hc1.sub hE1).const_mul (ρ * σ₁ * σ₂ / κ))
  have hlim : x₀ * 0 + ξ₀ + σ₁ ^ 2 / (4 * κ) * (1 - 0) + ρ * σ₁ * σ₂ / κ * (1 - 0)
      = ξ₀ + σ₁ ^ 2 / (4 * κ) + ρ * σ₁ * σ₂ / κ := by
    ring
  rw [hlim] at h
  exact Tendsto.congr (fun T ↦ (log_schwartzSmithSpotMean_detrended T).symm)
    (h.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))

/-! ### The Gibson–Schwartz change of variables -/

/-- The expected log spot, in closed form, is differentiable with the Gibson–Schwartz drift. -/
private lemma hasDerivAt_logSpotMean {κ x₀ ξ₀ ν : ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (-(κ * s)) + (ξ₀ + ν * s))
      (ν - κ * (x₀ * Real.exp (-(κ * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (-(κ * s)))
      (x₀ * (-(κ * Real.exp (-(κ * t))))) t := by
    have hd := (Real.hasDerivAt_exp (-(κ * t))).comp t
      (by simpa [mul_comm] using (hasDerivAt_id t).const_mul (-(κ : ℝ)))
    simpa [mul_comm] using hd.const_mul x₀
  have h2 : HasDerivAt (fun s : ℝ ↦ ξ₀ + ν * s) ν t := by
    simpa using (hasDerivAt_id t).const_mul ν
  have h12 := h1.add h2
  have hring : x₀ * (-(κ * Real.exp (-(κ * t)))) + ν
      = ν - κ * (x₀ * Real.exp (-(κ * t))) := by ring
  refine h12.congr_deriv hring

/-- **The Gibson–Schwartz drift reading**: with the convenience yield
`δ_t := κχ_t`, the expected log spot drifts at the Gibson–Schwartz rate `ν − δ_t`:
`d/dt 𝔼[ln S_t] = ν − κ𝔼[χ_t]` at every `t > 0`, with `𝔼[χ_t] = χ₀e^{−κt}`. The derivative is
that of `t ↦ 𝔼[ln S_t]` (read at `t.toNNReal`, `schwartzSmithLogSpot_mean`). The change of
variables itself, `ξ_t = ln S_t − χ_t`, holds by `schwartzSmithLogSpot`. -/
theorem schwartzSmithGsDrift (hB₁ : IsPreBrownianReal B₁ μ) (hB₂ : IsPreBrownianReal B₂ μ)
    (h₁m : ∀ s, Measurable (B₁ s)) (h₂m : ∀ s, Measurable (B₂ s))
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) μ)
    {κ σ₁ σ₂ x₀ ξ₀ ν ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ^ 2 ≤ 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, schwartzSmithLogSpot hB₁ hB₂ κ σ₁ x₀ ξ₀ ν ρ σ₂ hκ s.toNNReal ω ∂μ)
      (ν - κ * (x₀ * Real.exp (-(κ * t)))) t := by
  refine (hasDerivAt_logSpotMean (κ := κ) (x₀ := x₀) (ξ₀ := ξ₀) (ν := ν) t).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (schwartzSmithLogSpot_mean hB₁ hB₂ h₁m h₂m hind hκ hρ s.toNNReal).trans
    (by rw [Real.coe_toNNReal _ hs.le])

end MathFin
