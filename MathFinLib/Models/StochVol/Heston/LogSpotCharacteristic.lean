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

For a Heston state `(X, V)` on `[0, T]`, an exponent `u` with real part zero and an exponent `w`
with nonpositive real part,

`E[e^{u X_T + w V_T} | ℱ_t] = exp(C(T - t) + u X_t + D(T - t) V_t)`,

where `C` and `D` solve the Heston Riccati equations (`globalLaplaceC`, `globalLaplaceD`). This is
the exponential-affine transform of `ExponentialAffine.lean`: the drift and the covariance of a
Heston state are affine in its variance, and the Riccati equations say that the drift of the
right-hand side is zero. The right-hand side is at most one in norm, so no moment of the state is
needed.

At `t = 0`, `u = ik` and `w = 0` it is the characteristic function of the log-price, in the form
without a branch of the logarithm. The little-Heston-trap formula with principal values is the same
function.

## Main results

* `IsHestonState.condExp_transform`: the joint transform of log-price and variance given `ℱ_t`.
* `IsHestonState.integral_transform`: the joint transform at time zero.
* `IsHestonState.charFun_logSpot`, `IsHestonState.charFun_logSpot_trap`: the characteristic function
  of the log-price, by the global Riccati solution and by the trap formula.
* `IsHestonState.map_logPrice_eq`: the parameters and the start determine the law of the log-price.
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
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : Parameters} {x₀ v₀ : ℝ}
  {X V : ℝ≥0 → Ω → ℝ}

namespace IsHestonState

variable {hB : IsBrownianFamily B ℱ μ}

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
  have he (t x v : ℝ) : affineExp C ![fun _ ↦ u, D] (t, ![x, v])
      = globalAffineTransform p u w x v (T - t) := by
    rw [affineExp, globalAffineTransform, Fin.sum_univ_two, ← add_assoc]
    rfl
  have hD (t : ℝ) (ht : t ≤ T) : HasDerivAt D (-laplaceRhs p u (D t)) t :=
    HasDerivAt.comp_const_sub (T : ℝ) t
      (hasDerivAt_globalLaplaceD p u w hξ hρ hs hw _ (sub_nonneg.2 ht))
  have hC (t : ℝ) (ht : t ≤ T) : HasDerivAt C (-(laplaceCarry p u + modelA p * D t)) t :=
    HasDerivAt.comp_const_sub (T : ℝ) t
      (hasDerivAt_globalLaplaceC p u w hξ hρ hs hw _ (sub_nonneg.2 ht))
  have hDc : ContinuousOn D (Iio T) := fun t ht ↦ (hD t (mem_Iio.1 ht).le).continuousAt
    |>.continuousWithinAt
  have h1 := HasItoDifferential.condExp_affineExp (X := fun i t ω ↦ ![X t ω, V t ω] i)
    (ρ := fun _ _ ↦ 0) (I := Iio (T : ℝ)) (φ := C) (ψ := ![fun _ ↦ u, D])
    (φ' := fun t ↦ -(laplaceCarry p u + modelA p * D t))
    (ψ' := ![fun _ ↦ 0, fun t ↦ -laplaceRhs p u (D t)]) (G := fun _ ↦ 1) hBc
    (IsSDESolution.hasItoDifferential (b := fun _ ↦ hestonDrift p) hBc
      ((continuous_hestonDrift p).measurable.comp measurable_snd) h)
    (fun i t _ ↦ ((measurable_pi_apply i).comp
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
      have h3 (i k : Fin 2) := sum_hestonDiffusion_mul hρ (z := ![X s ω, V s ω]) (h2 s hsT.2) i k
      simp only [h3]
      simp only [Fin.sum_univ_two]
      change -(laplaceCarry p u + modelA p * D s)
          + (0 * (X s ω : ℂ) + -laplaceRhs p u (D s) * (V s ω : ℂ))
          + (u * ((p.r - p.q - V s ω / 2 : ℝ) : ℂ)
            + D s * ((p.kappa * (p.theta - V s ω) : ℝ) : ℂ))
          + 1 / 2 * (u * u * ((1 * V s ω : ℝ) : ℂ)
            + u * D s * ((p.rho * p.xi * V s ω : ℝ) : ℂ)
            + (D s * u * ((p.rho * p.xi * V s ω : ℝ) : ℂ)
              + D s * D s * ((p.xi ^ 2 * V s ω : ℝ) : ℂ))) = ((0 : ℝ) : ℂ)
      simp only [laplaceRhs, laplaceA, laplaceB, laplaceConstant, laplaceCarry, modelA]
      push_cast
      ring)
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

/-- **The characteristic function of the Heston log-price** at maturity `T`, by the solution of the
Riccati equations on the whole half-line. -/
theorem charFun_logSpot (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hκ : 0 ≤ p.kappa)
    (hθ : 0 ≤ p.theta) (hv₀ : 0 ≤ v₀) (k : ℝ) :
    charFun (μ.map (X T)) k = globalAffineTransform p (Complex.I * k) 0 x₀ v₀ T := by
  have hf : Continuous fun x : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I) := by fun_prop
  rw [← h.integral_transform hBc hξ hρ hκ hθ hv₀ (by simp) (by simp), charFun_apply_real,
    integral_map ((h.measurable_logPrice T).mono (ℱ.le T) le_rfl).aemeasurable
      hf.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ congrArg Complex.exp ?_)
  ring

/-- **The parameters and the start determine the law of the log-price.** Two Heston states with the
same parameters and the same start, on any two probability spaces, have log-prices with one law at
time `T`. So the price of a European claim does not depend on how the model is constructed. -/
theorem map_logPrice_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ≥0 mΩ'}
    {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB' : IsBrownianFamily B' ℱ' μ'} {X' V' : ℝ≥0 → Ω' → ℝ}
    (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω) (h' : IsHestonState hB' T p x₀ v₀ X' V')
    (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hv₀ : 0 ≤ v₀) :
    μ.map (X T) = μ'.map (X' T) :=
  Measure.ext_of_charFun <| funext fun k ↦
    (h.charFun_logSpot hBc hξ hρ hκ hθ hv₀ k).trans
      (h'.charFun_logSpot hBc' hξ hρ hκ hθ hv₀ k).symm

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
