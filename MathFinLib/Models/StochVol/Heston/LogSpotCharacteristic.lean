/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.CharacteristicBranch
public import MathFinLib.Models.StochVol.Heston.LaplaceGenerator
public import MathFinLib.Models.StochVol.Heston.State
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Brownian.SDE.ExponentialAffine
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The characteristic function of the Heston log-price

Let `(X, V)` be a Heston state on `[0, T]` with `ξ > 0`, `|ρ| ≤ 1` and `κ, θ, v₀ ≥ 0`. For an
exponent `u` with real part zero and an exponent `w` with nonpositive real part,

`E[e^{u X_T + w V_T} | ℱ_t] = exp(C(T - t) + u X_t + D(T - t) V_t)`,

where `C` and `D` solve the Heston Riccati equations (`globalLaplaceC`, `globalLaplaceD`). This is
the exponential-affine transform of `ExponentialAffine.lean`: the drift and the covariance of a
Heston state are affine in its variance, and the Riccati equations say that the drift of the
right-hand side is zero. The right-hand side is at most one in norm, so no moment of the state is
needed.

On the closed strip `0 ≤ Re u ≤ 1` the right-hand side need not be bounded. There its real and
imaginary parts are local martingales, and its mean is constant up to every stopping time before
which the log-price is bounded above.

At `t = 0`, `u = ik` and `w = 0` it is the characteristic function of the log-price, in the form
without a branch of the logarithm. The little-Heston-trap formula with principal values is the same
function.

## Main results

* `IsHestonState.condExp_transform`: the joint transform of log-price and variance given `ℱ_t`.
* `IsHestonState.integral_transform`: the joint transform at time zero.
* `IsHestonState.exists_isLocalMartingale_transform`, `IsHestonState.integral_transform_stopped`:
  for `0 ≤ Re u ≤ 1`, the transform is a local martingale, and its mean at a stopping time.
* `IsHestonState.charFun_logSpot`, `IsHestonState.charFun_logSpot_trap`: the characteristic function
  of the log-price, by the global Riccati solution and by the trap formula.
* `IsHestonState.hasDerivWithinAt_charFun_logAsset`: its derivative in the maturity, for a traded
  asset.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [D. Duffie and R. Kan, *A yield-factor model of interest rates*][DuffieKan1996]

## Tags

Heston model, characteristic function, affine transform, Riccati equation, stochastic volatility,
MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath_const)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : Parameters} {x₀ v₀ : ℝ}
  {X V : ℝ≥0 → Ω → ℝ}

/-- The affine transform at the time to maturity `T - t` is the exponential of an affine function of
the state. -/
private lemma affineExp_eq (p : Parameters) (u w : ℂ) (T t x v : ℝ) :
    affineExp (fun s ↦ globalLaplaceC p u w (T - s))
      ![fun _ ↦ u, fun s ↦ globalLaplaceD p u w (T - s)] (t, ![x, v])
      = globalAffineTransform p u w x v (T - t) := by
  rw [affineExp, globalAffineTransform, Fin.sum_univ_two, ← add_assoc]
  rfl

/-- The derivatives of the two coefficients in calendar time. -/
private lemma hasDerivAt_reversed (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) {u w : ℂ}
    (hu : inClosedLaplaceStrip u) (hw : w.re ≤ 0) {T t : ℝ} (ht : t ≤ T) :
    HasDerivAt (fun s ↦ globalLaplaceC p u w (T - s))
        (-(laplaceCarry p u + modelA p * globalLaplaceD p u w (T - t))) t ∧
      HasDerivAt (fun s ↦ globalLaplaceD p u w (T - s))
        (-laplaceRhs p u (globalLaplaceD p u w (T - t))) t :=
  ⟨HasDerivAt.comp_const_sub T t
      (hasDerivAt_globalLaplaceC p u w hξ hρ hu hw _ (sub_nonneg.2 ht)),
    HasDerivAt.comp_const_sub T t
      (hasDerivAt_globalLaplaceD p u w hξ hρ hu hw _ (sub_nonneg.2 ht))⟩

/-- At a state with variance `v ≥ 0` the Riccati equations cancel the drift of the transform. -/
private lemma riccati_drift (hρ : |p.rho| ≤ 1) (u : ℂ) (D : ℝ → ℂ) (s x : ℝ) {v : ℝ}
    (hv : 0 ≤ v) :
    -(laplaceCarry p u + modelA p * D s)
      + ∑ i, (![fun _ ↦ 0, fun t ↦ -laplaceRhs p u (D t)] : Fin 2 → ℝ → ℂ) i s
          * ((![x, v] i : ℝ) : ℂ)
      + ∑ i, (![fun _ ↦ u, D] : Fin 2 → ℝ → ℂ) i s * ((hestonDrift p ![x, v] i : ℝ) : ℂ)
      + 1 / 2 * ∑ i, ∑ k, (![fun _ ↦ u, D] : Fin 2 → ℝ → ℂ) i s
          * (![fun _ ↦ u, D] : Fin 2 → ℝ → ℂ) k s
          * ((∑ j, hestonDiffusion p ![x, v] i j * hestonDiffusion p ![x, v] k j : ℝ) : ℂ)
      = ((0 : ℝ) : ℂ) := by
  simp only [fun i k ↦ sum_hestonDiffusion_mul hρ (z := ![x, v]) hv i k]
  simp only [Fin.sum_univ_two]
  change -(laplaceCarry p u + modelA p * D s)
      + (0 * (x : ℂ) + -laplaceRhs p u (D s) * (v : ℂ))
      + (u * ((p.r - p.q - v / 2 : ℝ) : ℂ) + D s * ((p.kappa * (p.theta - v) : ℝ) : ℂ))
      + 1 / 2 * (u * u * ((1 * v : ℝ) : ℂ) + u * D s * ((p.rho * p.xi * v : ℝ) : ℂ)
        + (D s * u * ((p.rho * p.xi * v : ℝ) : ℂ)
          + D s * D s * ((p.xi ^ 2 * v : ℝ) : ℂ))) = ((0 : ℝ) : ℂ)
  simp only [laplaceRhs, laplaceA, laplaceB, laplaceConstant, laplaceCarry, modelA]
  push_cast
  ring

namespace IsHestonState

variable {hB : IsBrownianFamily B ℱ μ}

/-- **The Itô differential of the Heston state**: `dX = (r - q - V/2) dt + √V dW` and
`dV = κ(θ - V) dt + ξ √V dB`, where `B = B⁰` and `W = ρ B⁰ + √(1 - ρ²) B¹`, a Brownian motion of
correlation `ρ` with `B` when `|ρ| ≤ 1`. -/
theorem hasItoDifferential (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (i : Fin 2) :
    HasItoDifferential hB T (fun t ω ↦ ![X t ω, V t ω] i)
      (fun s ω ↦ hestonDrift p ![X s ω, V s ω] i)
      fun j s ω ↦ hestonDiffusion p ![X s ω, V s ω] i j :=
  IsSDESolution.hasItoDifferential (b := fun _ ↦ hestonDrift p) hBc
    ((continuous_hestonDrift p).measurable.comp measurable_snd) h i

/-- **The conditional transform of the Heston state**: for `Re u = 0` and `Re w ≤ 0`,
`E[e^{u X_T + w V_T} | ℱ_t]` is the global affine transform at the state `(X_t, V_t)` and the time
to maturity `T - t`. -/
theorem condExp_transform (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hκ : 0 ≤ p.kappa)
    (hθ : 0 ≤ p.theta) (hv₀ : 0 ≤ v₀) {u w : ℂ} (hu : u.re = 0) (hw : w.re ≤ 0) {t : ℝ≥0}
    (ht : t ≤ T) :
    μ[fun ω ↦ Complex.exp (u * (X T ω : ℂ) + w * (V T ω : ℂ)) | ℱ t]
      =ᵐ[μ] fun ω ↦ globalAffineTransform p u w (X t ω) (V t ω) (T - t) := by
  have hs : inClosedLaplaceStrip u := ⟨hu.ge, hu.le.trans zero_le_one⟩
  have hV := h.ae_forall_nonneg hBc (mul_nonneg hκ hθ) hv₀
  let C (t : ℝ) : ℂ := globalLaplaceC p u w (T - t)
  let D (t : ℝ) : ℂ := globalLaplaceD p u w (T - t)
  have he (t x v : ℝ) := affineExp_eq p u w T t x v
  have hD (t : ℝ) (ht : t ≤ T) := (hasDerivAt_reversed (p := p) hξ hρ hs hw ht).2
  have hC (t : ℝ) (ht : t ≤ T) := (hasDerivAt_reversed (p := p) hξ hρ hs hw ht).1
  have hDc : ContinuousOn D (Iio T) := fun t ht ↦ (hD t (mem_Iio.1 ht).le).continuousAt
    |>.continuousWithinAt
  have h1 := HasItoDifferential.condExp_affineExp (X := fun i t ω ↦ ![X t ω, V t ω] i)
    (ρ := fun _ _ ↦ 0) (I := Iio (T : ℝ)) (φ := C) (ψ := ![fun _ ↦ u, D])
    (φ' := fun t ↦ -(laplaceCarry p u + modelA p * D t))
    (ψ' := ![fun _ ↦ 0, fun t ↦ -laplaceRhs p u (D t)]) (G := fun _ ↦ 1) hBc
    (h.hasItoDifferential hBc) (fun i t _ ↦ ((measurable_pi_apply i).comp
      (IsSDESolution.adapted h t).measurable).stronglyMeasurable)
    .const (ae_of_all _ fun _ ↦ integrableOn_zero) isOpen_Iio Ico_subset_Iio_self
    (fun t ht ↦ hC t (mem_Iio.1 ht).le)
    (Fin.forall_fin_two.2 ⟨fun t _ ↦ hasDerivAt_const t u, fun t ht ↦ hD t (mem_Iio.1 ht).le⟩)
    (continuousOn_const.add (continuousOn_const.mul hDc)).neg
    (Fin.forall_fin_two.2 ⟨continuousOn_const,
      (((continuousOn_const.mul (hDc.pow 2)).add (continuousOn_const.mul hDc)).add
        continuousOn_const).neg⟩)
    (hC T le_rfl).continuousAt.continuousWithinAt
    (Fin.forall_fin_two.2 ⟨continuousWithinAt_const, (hD T le_rfl).continuousAt.continuousWithinAt⟩)
    (by
      filter_upwards [hV] with ω h2
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsT _
      exact riccati_drift hρ u D s (X s ω) (h2 s hsT.2))
    (integrable_const _) (by
      filter_upwards [hV] with ω h2 s hsT
      rw [driftPath_const, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
      exact (congrArg norm (he s (X s ω) (V s ω))).trans_le
        (globalAffineTransform_norm_le_one p u w hξ hρ hu hw hκ hθ _ _ _ (h2 s hsT)
          (sub_nonneg.2 (NNReal.coe_le_coe.2 hsT)))) ht
  simp only [driftPath_const, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
  refine (condExp_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans
    (h1.trans (ae_of_all _ fun ω ↦ he t (X t ω) (V t ω)))
  refine ((he T (X T ω) (V T ω)).trans ?_).symm
  rw [sub_self, globalAffineTransform_initial]

/-- **The joint transform of the Heston log-price and variance at time zero**: for `Re u = 0` and
`Re w ≤ 0`, `E[e^{u X_T + w V_T}]` is the global affine transform at `(x₀, v₀)` and maturity `T`. -/
theorem integral_transform (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hκ : 0 ≤ p.kappa)
    (hθ : 0 ≤ p.theta) (hv₀ : 0 ≤ v₀) {u w : ℂ} (hu : u.re = 0) (hw : w.re ≤ 0) :
    ∫ ω, Complex.exp (u * (X T ω : ℂ) + w * (V T ω : ℂ)) ∂μ
      = globalAffineTransform p u w x₀ v₀ T := by
  have h1 : μ[fun ω ↦ Complex.exp (u * (X T ω : ℂ) + w * (V T ω : ℂ)) | ℱ 0]
      =ᵐ[μ] fun _ ↦ globalAffineTransform p u w x₀ v₀ T := by
    filter_upwards [h.condExp_transform hBc hξ hρ hκ hθ hv₀ hu hw zero_le, h.zero_ae hBc]
      with ω h2 h3
    rw [h2, h3.1, h3.2, NNReal.coe_zero, sub_zero]
  exact integral_eq_of_condExp_ae_eq_const (ℱ.le 0) h1

/-- The transform along a state given by its Itô differential, on a filtration that contains the
null sets at time zero. -/
private lemma exists_isLocalMartingale_aux (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : ∀ i, HasItoDifferential hB T (fun t ω ↦ ![X t ω, V t ω] i)
      (fun s ω ↦ hestonDrift p ![X s ω, V s ω] i) fun j s ω ↦ hestonDiffusion p ![X s ω, V s ω] i j)
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω) (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) {u w : ℂ}
    (hu : inClosedLaplaceStrip u) (hw : w.re ≤ 0) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, ℓ (globalAffineTransform p u w (X t ω) (V t ω) (T - t))
        = ℓ (globalAffineTransform p u w (X 0 ω) (V 0 ω) T) + M t ω := by
  let D (t : ℝ) : ℂ := globalLaplaceD p u w (T - t)
  have hD (t : ℝ) (ht : t ≤ T) := (hasDerivAt_reversed (p := p) hξ hρ hu hw ht).2
  have hDc : ContinuousOn D (Icc 0 T) := fun t ht ↦ (hD t ht.2).continuousAt.continuousWithinAt
  obtain ⟨M, hM, hMa, hMc, hM0, h1⟩ := HasItoDifferential.exists_isLocalMartingale_affineExp
    (X := fun i t ω ↦ ![X t ω, V t ω] i) (ρ := fun _ _ ↦ 0)
    (φ := fun t ↦ globalLaplaceC p u w (T - t)) (ψ := ![fun _ ↦ u, D])
    (φ' := fun t ↦ -(laplaceCarry p u + modelA p * D t))
    (ψ' := ![fun _ ↦ 0, fun t ↦ -laplaceRhs p u (D t)]) hBc h0 hX (PredictableMemLp.const 0)
    (fun t ht ↦ (hasDerivAt_reversed hξ hρ hu hw ht.2).1.hasDerivWithinAt)
    (Fin.forall_fin_two.2 ⟨fun t _ ↦ hasDerivWithinAt_const t _ u,
      fun t ht ↦ (hD t ht.2).hasDerivWithinAt⟩)
    (continuousOn_const.add (continuousOn_const.mul hDc)).neg
    (Fin.forall_fin_two.2 ⟨continuousOn_const,
      (((continuousOn_const.mul (hDc.pow 2)).add (continuousOn_const.mul hDc)).add
        continuousOn_const).neg⟩)
    (by
      filter_upwards [hV] with ω h2
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact riccati_drift hρ u D s (X s ω) (h2 s hs.2)) ℓ
  refine ⟨M, hM, hMa, hMc, hM0, h1.mono fun ω h2 t ht ↦ ?_⟩
  have h3 := h2 t ht
  have h4 := affineExp_eq p u w T 0 (X 0 ω) (V 0 ω)
  rw [sub_zero] at h4
  rw [driftPath_const, mul_zero, neg_zero, Real.exp_zero, one_mul] at h3
  exact (congrArg ℓ (affineExp_eq p u w T t (X t ω) (V t ω))).symm.trans
    (h3.trans (congrArg (ℓ · + M t ω) h4))

/-- **The transform is a local martingale on the closed strip.** Let `κθ ≥ 0`, `0 ≤ Re u ≤ 1` and
`Re w ≤ 0`, and let `ℱ_0` contain the null sets. A real linear functional `ℓ` of
`exp(C(T - t) + u X_t + D(T - t) V_t)`, such as its real or its imaginary part, moves on `[0, T]` by
a continuous local martingale that starts at zero. For `Re u > 0` the transform need not be bounded,
and nothing is said about whether it is a martingale. -/
theorem exists_isLocalMartingale_transform (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (h : IsHestonState hB T p x₀ v₀ X V) (hξ : 0 < p.xi)
    (hρ : |p.rho| ≤ 1) (hκθ : 0 ≤ p.kappa * p.theta) (hv₀ : 0 ≤ v₀) {u w : ℂ}
    (hu : inClosedLaplaceStrip u) (hw : w.re ≤ 0) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, ℓ (globalAffineTransform p u w (X t ω) (V t ω) (T - t))
        = ℓ (globalAffineTransform p u w x₀ v₀ T) + M t ω := by
  obtain ⟨M, hM, hMa, hMc, hM0, h1⟩ := exists_isLocalMartingale_aux hBc h0
    (h.hasItoDifferential hBc) (h.ae_forall_nonneg hBc hκθ hv₀) hξ hρ hu hw ℓ
  refine ⟨M, hM, hMa, hMc, hM0, ?_⟩
  filter_upwards [h1, h.zero_ae hBc] with ω h2 h3
  rwa [h3.1, h3.2] at h2

/-- **The mean of the transform at a stopping time, on the closed strip.** Let `κθ ≥ 0`,
`0 ≤ Re u ≤ 1` and `Re w ≤ 0`, and let `τ ≤ T` be a stopping time before which the log-price stays
below a constant.
Then `E[exp(C(T - τ) + u X_τ + D(T - τ) V_τ)] = exp(C(T) + u x₀ + D(T) v₀)`. The filtration need not
contain the null sets. -/
theorem integral_transform_stopped (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1)
    (hκθ : 0 ≤ p.kappa * p.theta) (hv₀ : 0 ≤ v₀) {u w : ℂ} (hu : inClosedLaplaceStrip u)
    (hw : w.re ≤ 0) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, X t ω ≤ K) :
    ∫ ω, globalAffineTransform p u w (X (τ ω) ω) (V (τ ω) ω) (T - τ ω) ∂μ
      = globalAffineTransform p u w x₀ v₀ T := by
  have hV := h.ae_forall_nonneg hBc hκθ hv₀
  let C : ℝ := Real.exp (|p.r - p.q| * T + |K|)
  -- before `τ` the transform is bounded
  have hG : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, ‖globalAffineTransform p u w (X t ω) (V t ω) (T - t)‖ ≤ C := by
    filter_upwards [hV, hK] with ω h1 h2 t ht
    have htT : t ≤ T := ht.trans (hτT ω)
    have hs : (0 : ℝ) ≤ T - t := sub_nonneg.2 (NNReal.coe_le_coe.2 htT)
    refine (globalAffineTransform_norm_bound p u w hξ hρ hu hw hκθ _ _ _ (h1 t htT) hs).trans
      (Real.exp_le_exp.2 (add_le_add ?_ ?_))
    · calc (p.r - p.q) * u.re * (T - t) ≤ |p.r - p.q| * u.re * (T - t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hu.1) hs
        _ ≤ |p.r - p.q| * 1 * T := mul_le_mul (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))
            (sub_le_self _ t.coe_nonneg) hs (by positivity)
        _ = |p.r - p.q| * T := by rw [mul_one]
    · calc u.re * X t ω ≤ u.re * |K| :=
            mul_le_mul_of_nonneg_left ((h2 t ht).trans (le_abs_self K)) hu.1
        _ ≤ 1 * |K| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg K)
        _ = |K| := one_mul _
  -- so the local martingale, stopped at `τ`, is a martingale
  have key (ℓ : ℂ →L[ℝ] ℝ) :
      Integrable (fun ω ↦ ℓ (globalAffineTransform p u w (X (τ ω) ω) (V (τ ω) ω) (T - τ ω))) μ ∧
        ∫ ω, ℓ (globalAffineTransform p u w (X (τ ω) ω) (V (τ ω) ω) (T - τ ω)) ∂μ
          = ℓ (globalAffineTransform p u w x₀ v₀ T) := by
    obtain ⟨M, hM, hMa, hMc, hM0, h1⟩ := exists_isLocalMartingale_aux (hB := hB.nullAugmentation)
      hBc le_sup_right (fun i ↦ (h.hasItoDifferential hBc i).nullAugmentation hBc) hV hξ hρ hu hw ℓ
    let σ (ω : Ω) : WithTop ℝ≥0 := τ ω
    have hσ : IsStoppingTime (nullAugmentation ℱ μ) σ := fun t ↦
      (le_sup_left : ℱ t ≤ nullAugmentation ℱ μ t) _ (hτ t)
    have hMσ (t : ℝ≥0) (ω : Ω) : stoppedProcess M σ t ω = M (min t (τ ω)) ω := by
      simp only [stoppedProcess, σ, ← WithTop.coe_min, WithTop.untopA_coe]
    have hN : Martingale (stoppedProcess M σ) (nullAugmentation ℱ μ) μ := by
      refine Locally.martingale_of_dominated (Locally.mono (fun _ h2 ↦ h2.1)
        (isLocalMartingale_stoppedProcess hM (hMa 0) hσ))
        (stronglyAdapted_stoppedProcess hMa (fun ω ↦ (hMc ω).isCadlag.isRightContinuous) hσ)
        fun t ↦ ⟨fun _ ↦ ‖ℓ‖ * C + ‖ℓ‖ * C, integrable_const _, ?_⟩
      filter_upwards [h1, hG] with ω h2 h3 s _
      have h4 : min s (τ ω) ≤ τ ω := min_le_right _ _
      have h5 := h3 0 zero_le
      rw [NNReal.coe_zero, sub_zero] at h5
      rw [hMσ, eq_sub_of_add_eq' (h2 _ (h4.trans (hτT ω))).symm]
      exact (norm_sub_le _ _).trans (add_le_add
        ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h3 _ h4) (norm_nonneg _)))
        ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))))
    have h2 : (fun ω ↦ ℓ (globalAffineTransform p u w (X (τ ω) ω) (V (τ ω) ω) (T - τ ω)))
        =ᵐ[μ] fun ω ↦ ℓ (globalAffineTransform p u w x₀ v₀ T) + stoppedProcess M σ T ω := by
      filter_upwards [h1, h.zero_ae hBc] with ω h3 h4
      rw [hMσ, min_eq_right (hτT ω), h3 _ (hτT ω), h4.1, h4.2]
    have h3 : ∫ ω, stoppedProcess M σ T ω ∂μ = 0 := by
      have h4 := hN.setIntegral_eq (zero_le : 0 ≤ T) MeasurableSet.univ
      simp only [setIntegral_univ, hMσ, min_eq_left (zero_le (a := τ _)), hM0, integral_zero] at h4
      simpa only [hMσ] using h4.symm
    have hi := hN.integrable T
    refine ⟨((integrable_const _).add hi).congr h2.symm, ?_⟩
    rw [integral_congr_ae h2, integral_add (integrable_const _) hi, h3, integral_const,
      probReal_univ, one_smul, add_zero]
  have hi : Integrable
      (fun ω ↦ globalAffineTransform p u w (X (τ ω) ω) (V (τ ω) ω) (T - τ ω)) μ :=
    Integrable.re_im_iff.1 ⟨(key Complex.reCLM).1, (key Complex.imCLM).1⟩
  exact Complex.ext ((Complex.reCLM.integral_comp_comm hi).symm.trans (key Complex.reCLM).2)
    ((Complex.imCLM.integral_comp_comm hi).symm.trans (key Complex.imCLM).2)

/-- **The characteristic function of the Heston log-price** at maturity `T`, by the solution of the
Riccati equations on the whole half-line. -/
theorem charFun_logSpot (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hκ : 0 ≤ p.kappa)
    (hθ : 0 ≤ p.theta) (hv₀ : 0 ≤ v₀) (k : ℝ) :
    charFun (μ.map (X T)) k = globalAffineTransform p (Complex.I * k) 0 x₀ v₀ T := by
  have hf : Continuous fun x : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I) := by fun_prop
  rw [← h.integral_transform hBc hξ hρ hκ hθ hv₀ (by simp) (by simp), charFun_apply_real,
    integral_map ((h.measurable_logSpot T).mono (ℱ.le T) le_rfl).aemeasurable
      hf.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ congrArg Complex.exp ?_)
  ring

/-- **The characteristic function of the Heston log-price, by the trap formula**: the
little-Heston-trap transform with its principal square root and the difference of its two principal
logarithms. -/
theorem charFun_logSpot_trap (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hκ : 0 ≤ p.kappa)
    (hθ : 0 ≤ p.theta) (hv₀ : 0 ≤ v₀) (k : ℝ) :
    let u := Complex.I * (k : ℂ)
    charFun (μ.map (X T)) k = hestonTrapTransform (p.r - p.q) p.kappa p.theta p.xi p.rho u
      (hestonDisc p.kappa p.xi p.rho u).sqrt T 0 x₀ v₀ := by
  by_cases hk : k = 0
  · subst k
    have hd : (hestonDisc p.kappa p.xi p.rho 0).sqrt = (p.kappa : ℂ) := by
      simp only [hestonDisc, hestonCoeff, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
        sub_self, add_zero]
      rcases hκ.eq_or_lt with h | h
      · rw [← h]
        simp
      · exact Complex.sq_cpow_two_inv h
    simp [hd, hestonTrapTransform, hestonProfileC, hestonTrapC, hestonTrapD, hestonTrapG,
      hestonCoeff, charFun_zero]
  · rw [h.charFun_logSpot hBc hξ hρ hκ hθ hv₀]
    exact globalAffineTransform_eq_trap_characteristic p hk T.coe_nonneg hξ hκ hρ x₀ v₀

/-- **The characteristic function of a traded Heston log-price solves the Heston equation**: its
derivative in the maturity, within the horizon of the model, is the Heston generator applied to the
affine transform at the initial state. The drift uses the carry $r-q$. -/
theorem hasDerivWithinAt_charFun_logAsset {ι : Type*} (M : Market ι Ω) (i : ι)
    {hB : IsBrownianFamily B M.𝓕 μ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V)
    (hasset : ∀ s ≤ T, M.asset i s =ᵐ[μ] fun ω ↦ Real.exp (X s ω)) (hξ : 0 < p.xi)
    (hρ : |p.rho| ≤ 1) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hv₀ : 0 ≤ v₀) (k : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ charFun (μ.map fun ω ↦ Real.log (M.asset i s.toNNReal ω)) k)
      (hestonGenerator (p.r - p.q) p.kappa p.theta p.xi p.rho
        (fun x v ↦ globalAffineTransform p (Complex.I * k) 0 x v t) x₀ v₀)
      (Icc 0 (T : ℝ)) t := by
  have hu : inClosedLaplaceStrip (Complex.I * k) := by simp [inClosedLaplaceStrip, Complex.mul_re]
  have hw : (0 : ℂ).re ≤ 0 := by simp
  have hd := hasDerivAt_globalAffineTransform p _ 0 hξ hρ hu hw x₀ v₀ t ht.1
  rw [← globalAffineTransform_generator_pde p _ 0 hξ hρ hu hw x₀ v₀ t ht.1, hd.deriv]
  have he (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
      charFun (μ.map fun ω ↦ Real.log (M.asset i s.toNNReal ω)) k
        = globalAffineTransform p (Complex.I * k) 0 x₀ v₀ s := by
    have hsT := Real.toNNReal_le_iff_le_coe.2 hs.2
    have heq : (fun ω ↦ Real.log (M.asset i s.toNNReal ω)) =ᵐ[μ] X s.toNNReal := by
      filter_upwards [hasset _ hsT] with ω hω
      rw [hω, Real.log_exp]
    rw [Measure.map_congr heq]
    simpa only [Real.coe_toNNReal _ hs.1] using
      (h.mono_horizon hBc hsT).charFun_logSpot hBc hξ hρ hκ hθ hv₀ k
  exact hd.hasDerivWithinAt.congr he (he t ht)

end IsHestonState

end MathFinLib.Heston
