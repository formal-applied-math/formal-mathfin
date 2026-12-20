/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.BivariateNormalCDF
public import MathFinLib.Risk.Credit.TrancheLoss
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Correlation monotonicity of the LHP expected losses

In the large homogeneous portfolio (LHP) of the one-factor Gaussian threshold model, the
stop-loss expectation of the loss fraction equals `π − N₂(Φ⁻¹(π), Φ⁻¹(K); √(1 − ρ))`
(`integral_posPart_oneFactorPD_sub`), and every tranche expected loss is a difference of two
such terms over `d − a` (`integral_tranchePayoff_oneFactorPD`). Plackett's identity makes
`N₂(a, b; ·)` strictly increasing in the correlation
(`hasDerivAt_bivariateNormalCDF_corr`), and the chain rule through `ρ ↦ √(1 − ρ)` turns that
into strict monotonicity of the LHP expected losses in the asset correlation `ρ` on `(0, 1)`:

* the stop-loss expectation is strictly increasing, hence injective, in `ρ`;
* the base tranche `[0, K]` is strictly decreasing in `ρ`: its payoff is
  `(L − (L − K)⁺)/K` on `[0, 1]`, so its expected loss is `(π − SL)/K` with `SL` strictly
  increasing;
* a tranche `[a, d]` is strictly increasing in `ρ` once both thresholds sit on the decreasing
  ray of the conditional Gaussian density `y ↦ ϕ(y)·ϕ((Φ⁻¹(π) − √(1 − ρ)·y)/√ρ)`, which
  `max π (1/2) ≤ a` forces, and strictly decreasing once both sit on the increasing ray,
  which `0 < a` and `d ≤ min π (1/2)` force.

## Main results

* `strictMonoOn_integral_posPart_oneFactorPD_sub`,
  `injOn_integral_posPart_oneFactorPD`: the LHP stop-loss expectation is strictly increasing,
  hence injective, in the asset correlation.
* `strictAntiOn_integral_tranchePayoff_base`: the base-tranche expected loss is strictly
  decreasing in the asset correlation.
* `strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge`,
  `strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le`: regime monotonicity of a tranche
  expected loss when the thresholds are at or above `max π (1/2)`, resp. at or below
  `min π (1/2)`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 25
* [O. Vasicek, *Loan portfolio value*][Vasicek2002]

## Tags

large homogeneous portfolio, asset correlation, base correlation, stop-loss, base tranche,
tranche expected loss, Vasicek model, bivariate normal, monotonicity, MSC 91G40, MSC 60E05,
JEL G24, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### The mean of the conditional default probability -/

/-- The conditional default probability is Gaussian-integrable: it is `Φ` of a measurable
map, hence bounded by `1`. -/
private lemma integrable_oneFactorPD (π ρ : ℝ) :
    Integrable (oneFactorPD π ρ) (gaussianReal 0 1) :=
  .of_bound ((measurable_oneFactorPD π ρ).aestronglyMeasurable) 1
    (ae_of_all _ fun f ↦ by
      rw [oneFactorPD, Real.norm_of_nonneg (Phi_nonneg _)]
      exact Phi_le_one _)

/-- The stop-loss integrand `(p − K)⁺` is Gaussian-integrable for `0 ≤ K`: it is bounded by
`1`, since `p ≤ 1` and `K ≥ 0`. -/
private lemma integrable_posPart_oneFactorPD_sub {π ρ K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun f ↦ (oneFactorPD π ρ f - K)⁺) (gaussianReal 0 1) :=
  .of_bound (((measurable_oneFactorPD π ρ).sub_const K).posPart.aestronglyMeasurable) 1
    (ae_of_all _ fun f ↦ by
      rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
      exact max_le (by linarith [(Phi_mem_Ioo ((PhiInv π - √ρ * f) / √(1 - ρ))).2,
        show oneFactorPD π ρ f = Phi ((PhiInv π - √ρ * f) / √(1 - ρ)) from rfl]) zero_le_one)

/-- The conditional default probability averages to the unconditional default probability
`π`: with `ε` standard normal independent of the standard normal factor `F`, the mean of
`p(F) = Φ((Φ⁻¹(π) − √ρ F)/√(1 − ρ))` is the law of `√ρ F + √(1 − ρ) ε` evaluated on the
threshold event, which is `π` (`oneFactor_measureReal_default`). The proof is the Fubini
argument of `integral_posPart_oneFactorPD_sub`. -/
private lemma integral_oneFactorPD {π ρ : ℝ} (hπ : π ∈ Ioo 0 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ f, oneFactorPD π ρ f ∂gaussianReal 0 1 = π := by
  set μ := gaussianReal 0 1
  set T : ℝ → ℝ := fun f ↦ (PhiInv π - √ρ * f) / √(1 - ρ)
  have hT : Measurable T := by fun_prop
  have hpay (f : ℝ) : oneFactorPD π ρ f =
      μ.real (Prod.mk f ⁻¹' {p : ℝ × ℝ | p.2 ≤ T p.1}) := by
    rw [oneFactorPD, Phi_def]
    rfl
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ T p.1}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_snd (hT.comp measurable_fst)
  have hfub : ∫ f, oneFactorPD π ρ f ∂μ = (μ.prod μ).real S := by
    simp_rw [hpay]
    rw [measureReal_def, Measure.prod_apply hS, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ measureReal_nonneg)
      (measurable_measure_prodMk_left hS).ennreal_toReal.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun f ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  set A : Set (ℝ × ℝ) := {p | √ρ * p.1 + √(1 - ρ) * p.2 ≤ PhiInv π}
  have hSA : S = A := by
    ext p
    simp only [S, A, T, mem_ofPred_eq]
    exact (oneFactor_asset_le_iff hρ1 p.1 p.2).symm
  have hdef : (μ.prod μ).real A = π := by
    have hind : IndepFun Prod.fst Prod.snd (μ.prod μ) :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    exact oneFactor_measureReal_default (P := μ.prod μ) (F := Prod.fst) (e := Prod.snd)
      ⟨measurable_fst.aemeasurable, by simp [μ]⟩ ⟨measurable_snd.aemeasurable, by simp [μ]⟩
      hind hπ hρ0 hρ1.le
  rw [hfub, hSA, hdef]

/-! ### The stop-loss expectation is strictly increasing in the asset correlation -/

/-- The stop-loss expectation has derivative
`ϕ(Φ⁻¹(K))·ϕ((Φ⁻¹(π) − √(1 − ρ)·Φ⁻¹(K))/√ρ)/(2·√ρ·√(1 − ρ))` in the correlation at every
`ρ ∈ (0, 1)`: the chain rule through `ρ ↦ √(1 − ρ)` on the LHP closed form, with
Plackett's identity `hasDerivAt_bivariateNormalCDF_corr`. -/
private lemma hasDerivAt_integral_posPart_oneFactorPD_sub {π K : ℝ} (hπ : π ∈ Ioo 0 1)
    (hK : K ∈ Ioo 0 1) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    HasDerivAt (fun ρ' : ℝ ↦ ∫ f, (oneFactorPD π ρ' f - K)⁺ ∂gaussianReal 0 1)
      (gaussianPDFReal 0 1 (PhiInv K) *
          gaussianPDFReal 0 1 ((PhiInv π - Real.sqrt (1 - ρ) * PhiInv K) / Real.sqrt ρ)
        / (2 * Real.sqrt ρ * Real.sqrt (1 - ρ))) ρ := by
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x))
      (-(1 / (2 * Real.sqrt (1 - ρ)))) ρ := by
    have hne : (1:ℝ) - ρ ≠ 0 := ne_of_gt (sub_pos.2 hρ.2)
    have hc := (Real.hasDerivAt_sqrt hne).comp ρ
      ((hasDerivAt_const (c := (1:ℝ)) (x := ρ)).sub (hasDerivAt_id ρ))
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  have hr1 : (Real.sqrt (1 - ρ)) ^ 2 < 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le)]
    linarith [hρ.1]
  have hN₂ := (hasDerivAt_bivariateNormalCDF_corr (PhiInv π) (PhiInv K) hr1).comp ρ hsqrt
  have hfunc : (fun ρ' : ℝ ↦ ∫ f, (oneFactorPD π ρ' f - K)⁺ ∂gaussianReal 0 1)
      =ᶠ[𝓝 ρ] (fun ρ' : ℝ ↦ π -
        bivariateNormalCDF (PhiInv π) (PhiInv K) (Real.sqrt (1 - ρ'))) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun ρ' hρ' ↦
      integral_posPart_oneFactorPD_sub hπ hρ'.1.le hρ'.2 hK
  refine ((hasDerivAt_const ρ π).sub hN₂).congr_of_eventuallyEq hfunc |>.congr_deriv ?_
  have hrw : Real.sqrt (1 - (Real.sqrt (1 - ρ)) ^ 2) = Real.sqrt ρ := by
    rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le), sub_sub_cancel]
  rw [hrw]
  have hs0 : Real.sqrt ρ ≠ 0 := (Real.sqrt_ne_zero' (x := ρ)).2 hρ.1
  have ht0 : Real.sqrt (1 - ρ) ≠ 0 :=
    (Real.sqrt_ne_zero' (x := 1 - ρ)).2 (sub_pos.2 hρ.2)
  field_simp
  ring

/-- **The stop-loss expectation is strictly increasing in the asset correlation**: for
`π, K ∈ (0, 1)`, `ρ ↦ ∫ f, (oneFactorPD π ρ f - K)⁺ ∂gaussianReal 0 1` is strictly
monotone on `(0, 1)`, by `strictMonoOn_of_deriv_pos` and the positivity of
`hasDerivAt_integral_posPart_oneFactorPD_sub`. -/
theorem strictMonoOn_integral_posPart_oneFactorPD_sub {π K : ℝ} (hπ : π ∈ Ioo 0 1)
    (hK : K ∈ Ioo 0 1) :
    StrictMonoOn (fun ρ ↦ ∫ f, (oneFactorPD π ρ f - K)⁺ ∂gaussianReal 0 1) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (0:ℝ) (1:ℝ)) ?_ ?_
  · intro ρ hρ
    exact (hasDerivAt_integral_posPart_oneFactorPD_sub hπ hK hρ).differentiableAt
      |>.differentiableWithinAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    rw [HasDerivAt.deriv (hasDerivAt_integral_posPart_oneFactorPD_sub hπ hK ⟨hρ.1, hρ.2⟩)]
    exact div_pos (mul_pos (gaussianPDFReal_pos 0 1 (PhiInv K) one_ne_zero)
      (gaussianPDFReal_pos 0 1 ((PhiInv π - Real.sqrt (1 - ρ) * PhiInv K) / Real.sqrt ρ)
        one_ne_zero))
      (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hρ.1))
        (Real.sqrt_pos.2 (sub_pos.2 hρ.2)))

/-- **The stop-loss expectation is injective in the asset correlation**: strictly
monotone on `(0, 1)` by `strictMonoOn_integral_posPart_oneFactorPD_sub`. -/
theorem injOn_integral_posPart_oneFactorPD {π K : ℝ} (hπ : π ∈ Ioo 0 1) (hK : K ∈ Ioo 0 1) :
    Set.InjOn (fun ρ ↦ ∫ f, (oneFactorPD π ρ f - K)⁺ ∂gaussianReal 0 1) (Ioo 0 1) :=
  (strictMonoOn_integral_posPart_oneFactorPD_sub hπ hK).injOn

/-! ### The base tranche is strictly decreasing in the asset correlation -/

/-- On `[0, 1]` the base tranche `[0, K]` is the excess-over-`K` complement:
`tranchePayoff 0 K L = (L − (L − K)⁺)/K`, since `(L − 0)⁺ = L` there. -/
private lemma tranchePayoff_zero_eq (K L : ℝ) (hL0 : 0 ≤ L) :
    tranchePayoff 0 K L = (L - (L - K)⁺) / K := by
  rw [tranchePayoff]
  simp only [sub_zero, posPart_eq_self.2 hL0]

/-- The base-tranche expected loss is `(π − SL)/K`: the pointwise identity
`tranchePayoff_zero_eq`, linearity of the integral, the mean `integral_oneFactorPD` and the
stop-loss closed form. -/
private lemma integral_tranchePayoff_base_eq {π ρ K : ℝ} (hπ : π ∈ Ioo 0 1) (hK : K ∈ Ioo 0 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ f, tranchePayoff 0 K (oneFactorPD π ρ f) ∂gaussianReal 0 1 =
      (π - ∫ f, (oneFactorPD π ρ f - K)⁺ ∂gaussianReal 0 1) / K := by
  rw [integral_congr_ae (ae_of_all _ fun f ↦
      tranchePayoff_zero_eq K (oneFactorPD π ρ f) (Phi_nonneg _)),
    integral_div, integral_sub (integrable_oneFactorPD π ρ)
      (integrable_posPart_oneFactorPD_sub hK.1.le), integral_oneFactorPD hπ hρ0 hρ1]

/-- The base-tranche expected loss has derivative the negative of the stop-loss derivative
over `K` at every `ρ ∈ (0, 1)`. -/
private lemma hasDerivAt_integral_tranchePayoff_base {π K : ℝ} (hπ : π ∈ Ioo 0 1)
    (hK : K ∈ Ioo 0 1) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    HasDerivAt (fun ρ' : ℝ ↦ ∫ f, tranchePayoff 0 K (oneFactorPD π ρ' f) ∂gaussianReal 0 1)
      (-(gaussianPDFReal 0 1 (PhiInv K) *
            gaussianPDFReal 0 1 ((PhiInv π - Real.sqrt (1 - ρ) * PhiInv K) / Real.sqrt ρ)
          / (2 * Real.sqrt ρ * Real.sqrt (1 - ρ) * K))) ρ := by
  have hfunc : (fun ρ' : ℝ ↦ ∫ f, tranchePayoff 0 K (oneFactorPD π ρ' f) ∂gaussianReal 0 1)
      =ᶠ[𝓝 ρ] (fun ρ' : ℝ ↦
        (π - ∫ f, (oneFactorPD π ρ' f - K)⁺ ∂gaussianReal 0 1) / K) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun ρ' hρ' ↦
      integral_tranchePayoff_base_eq hπ hK hρ'.1.le hρ'.2
  refine ((hasDerivAt_const ρ π).sub
    (hasDerivAt_integral_posPart_oneFactorPD_sub hπ hK hρ)).div_const K
    |>.congr_of_eventuallyEq hfunc |>.congr_deriv ?_
  have hs0 : Real.sqrt ρ ≠ 0 := (Real.sqrt_ne_zero' (x := ρ)).2 hρ.1
  have ht0 : Real.sqrt (1 - ρ) ≠ 0 := (Real.sqrt_ne_zero' (x := 1 - ρ)).2 (sub_pos.2 hρ.2)
  field_simp
  ring

/-- **The base-tranche expected loss is strictly decreasing in the asset correlation**: for
`π, K ∈ (0, 1)`, `ρ ↦ ∫ f, tranchePayoff 0 K (oneFactorPD π ρ f) ∂gaussianReal 0 1` is
strictly antitone on `(0, 1)`, by `strictAntiOn_of_deriv_neg` and the negativity of
`hasDerivAt_integral_tranchePayoff_base`. -/
theorem strictAntiOn_integral_tranchePayoff_base {π K : ℝ} (hπ : π ∈ Ioo 0 1)
    (hK : K ∈ Ioo 0 1) :
    StrictAntiOn (fun ρ ↦ ∫ f, tranchePayoff 0 K (oneFactorPD π ρ f) ∂gaussianReal 0 1)
      (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (0:ℝ) (1:ℝ)) ?_ ?_
  · intro ρ hρ
    exact (hasDerivAt_integral_tranchePayoff_base hπ hK hρ).differentiableAt
      |>.differentiableWithinAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    rw [HasDerivAt.deriv (hasDerivAt_integral_tranchePayoff_base hπ hK ⟨hρ.1, hρ.2⟩)]
    refine neg_lt_zero.2 ?_
    exact div_pos (mul_pos (gaussianPDFReal_pos 0 1 (PhiInv K) one_ne_zero)
      (gaussianPDFReal_pos 0 1 ((PhiInv π - Real.sqrt (1 - ρ) * PhiInv K) / Real.sqrt ρ)
        one_ne_zero))
      (mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hρ.1))
        (Real.sqrt_pos.2 (sub_pos.2 hρ.2))) hK.1)

/-! ### Regime monotonicity of a tranche expected loss -/

/-- The tranche expected loss has derivative

    `(ϕ(Φ⁻¹(a))·ϕ((Φ⁻¹(π) − √(1 − ρ)·Φ⁻¹(a))/√ρ)
        − ϕ(Φ⁻¹(d))·ϕ((Φ⁻¹(π) − √(1 − ρ)·Φ⁻¹(d))/√ρ)) / (2·√ρ·√(1 − ρ)·(d − a))`

in the correlation at every `ρ ∈ (0, 1)`: the chain rule through `ρ ↦ √(1 − ρ)` on the LHP
closed form, with Plackett's identity `hasDerivAt_bivariateNormalCDF_corr`. -/
private lemma hasDerivAt_integral_tranchePayoff {π a d : ℝ} (hπ : π ∈ Ioo 0 1) (ha : 0 < a)
    (had : a < d) (hd : d < 1) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    HasDerivAt (fun ρ' : ℝ ↦ ∫ f, tranchePayoff a d (oneFactorPD π ρ' f) ∂gaussianReal 0 1)
      ((gaussianPDFReal 0 1 (PhiInv a) *
            gaussianPDFReal 0 1 ((PhiInv π - Real.sqrt (1 - ρ) * PhiInv a) / Real.sqrt ρ)
          - gaussianPDFReal 0 1 (PhiInv d) *
            gaussianPDFReal 0 1 ((PhiInv π - Real.sqrt (1 - ρ) * PhiInv d) / Real.sqrt ρ))
        / (2 * Real.sqrt ρ * Real.sqrt (1 - ρ) * (d - a))) ρ := by
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x))
      (-(1 / (2 * Real.sqrt (1 - ρ)))) ρ := by
    have hne : (1:ℝ) - ρ ≠ 0 := ne_of_gt (sub_pos.2 hρ.2)
    have hc := (Real.hasDerivAt_sqrt hne).comp ρ
      ((hasDerivAt_const (c := (1:ℝ)) (x := ρ)).sub (hasDerivAt_id ρ))
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  have hr1 : (Real.sqrt (1 - ρ)) ^ 2 < 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le)]
    linarith [hρ.1]
  have hNd := (hasDerivAt_bivariateNormalCDF_corr (PhiInv π) (PhiInv d) hr1).comp ρ hsqrt
  have hNa := (hasDerivAt_bivariateNormalCDF_corr (PhiInv π) (PhiInv a) hr1).comp ρ hsqrt
  have hfunc : (fun ρ' : ℝ ↦ ∫ f, tranchePayoff a d (oneFactorPD π ρ' f) ∂gaussianReal 0 1)
      =ᶠ[𝓝 ρ] (fun ρ' : ℝ ↦ (bivariateNormalCDF (PhiInv π) (PhiInv d) (Real.sqrt (1 - ρ'))
          - bivariateNormalCDF (PhiInv π) (PhiInv a) (Real.sqrt (1 - ρ'))) / (d - a)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun ρ' hρ' ↦
      integral_tranchePayoff_oneFactorPD hπ hρ'.1.le hρ'.2 ha had hd
  refine (hNd.sub hNa).div_const (d - a) |>.congr_of_eventuallyEq hfunc |>.congr_deriv ?_
  have hrw : Real.sqrt (1 - (Real.sqrt (1 - ρ)) ^ 2) = Real.sqrt ρ := by
    rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le), sub_sub_cancel]
  rw [hrw]
  have hs0 : Real.sqrt ρ ≠ 0 := (Real.sqrt_ne_zero' (x := ρ)).2 hρ.1
  have ht0 : Real.sqrt (1 - ρ) ≠ 0 := (Real.sqrt_ne_zero' (x := 1 - ρ)).2 (sub_pos.2 hρ.2)
  have hda0 : d - a ≠ 0 := ne_of_gt (sub_pos.2 had)
  field_simp
  ring

/-- **Regime monotonicity, both thresholds at or above `max π (1/2)`**: for `π ∈ (0, 1)`,
`max π (1/2) ≤ a < d < 1`, the LHP tranche expected loss of `[a, d]` is strictly increasing
in the asset correlation `ρ` on `(0, 1)`. Both threshold quantiles `Φ⁻¹(a), Φ⁻¹(d)` lie on
the decreasing ray `[√(1 − ρ)·Φ⁻¹(π), ∞)` of the conditional density
`strictAntiOn_bivariateNormalCondPDF_Ici`, making the numerator of
`hasDerivAt_integral_tranchePayoff` positive. -/
theorem strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge {π a d : ℝ} (hπ : π ∈ Ioo 0 1)
    (ha : max π (1 / 2) ≤ a) (had : a < d) (hd : d < 1) :
    StrictMonoOn (fun ρ ↦ ∫ f, tranchePayoff a d (oneFactorPD π ρ f) ∂gaussianReal 0 1)
      (Ioo 0 1) := by
  have ha0 : (0:ℝ) < a :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (le_trans (le_max_right π (1 / 2)) ha)
  have ha01 : a ∈ Ioo (0:ℝ) 1 := ⟨ha0, lt_trans had hd⟩
  have hd01 : d ∈ Ioo (0:ℝ) 1 := ⟨lt_trans ha0 had, hd⟩
  have hap : (0:ℝ) ≤ PhiInv a :=
    (PhiInv_nonneg_iff ha01).2 (le_trans (le_max_right π (1 / 2)) ha)
  have had' : PhiInv a < PhiInv d := strictMonoOn_PhiInv ha01 hd01 had
  refine strictMonoOn_of_deriv_pos (convex_Ioo (0:ℝ) (1:ℝ)) ?_ ?_
  · intro ρ hρ
    exact (hasDerivAt_integral_tranchePayoff hπ ha0 had hd hρ).differentiableAt
      |>.differentiableWithinAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    have hrπa : Real.sqrt (1 - ρ) * PhiInv π ≤ PhiInv a := by
      rcases lt_or_ge π (1 / 2) with hπlt | hπge
      · have hπ' : PhiInv π < 0 :=
          lt_of_not_ge ((PhiInv_nonneg_iff hπ).not.2 (not_le.2 hπlt))
        exact le_trans (le_of_lt
          (mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (sub_pos.2 hρ.2)) hπ')) hap
      · have hπ' : (0:ℝ) ≤ PhiInv π := (PhiInv_nonneg_iff hπ).2 hπge
        have h1 : Real.sqrt (1 - ρ) * PhiInv π ≤ PhiInv π := by
          have h := mul_le_mul_of_nonneg_right
            (Real.sqrt_le_one.2 (by linarith [hρ.1] : (1:ℝ) - ρ ≤ 1)) hπ'
          rwa [one_mul] at h
        exact le_trans h1
          ((strictMonoOn_PhiInv : StrictMonoOn PhiInv (Ioo 0 1)).le_iff_le hπ ha01
            |>.2 (le_trans (le_max_left π (1 / 2)) ha))
    have hr1 : (Real.sqrt (1 - ρ)) ^ 2 < 1 := by
      rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le)]
      linarith [hρ.1]
    have hkey := strictAntiOn_bivariateNormalCondPDF_Ici (PhiInv π) (Real.sqrt (1 - ρ)) hr1
      (Set.mem_Ici.2 hrπa) (Set.mem_Ici.2 (le_trans hrπa (le_of_lt had'))) had'
    have hrw : Real.sqrt (1 - (Real.sqrt (1 - ρ)) ^ 2) = Real.sqrt ρ := by
      rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le), sub_sub_cancel]
    rw [hrw] at hkey
    rw [HasDerivAt.deriv (hasDerivAt_integral_tranchePayoff hπ ha0 had hd ⟨hρ.1, hρ.2⟩)]
    refine div_pos (sub_pos.2 hkey) ?_
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hρ.1))
      (Real.sqrt_pos.2 (sub_pos.2 hρ.2))) (sub_pos.2 had)

/-- **Regime monotonicity, detachment at or below `min π (1/2)`**: for `π ∈ (0, 1)`,
`0 < a < d` with `d ≤ min π (1/2)`, the LHP tranche expected loss of `[a, d]` is strictly
decreasing in the asset correlation `ρ` on `(0, 1)`. Both threshold quantiles `Φ⁻¹(a),
Φ⁻¹(d)` lie on the increasing ray `(-∞, √(1 − ρ)·Φ⁻¹(π)]` of the conditional density
`strictMonoOn_bivariateNormalCondPDF_Iic`, making the numerator of
`hasDerivAt_integral_tranchePayoff` negative. -/
theorem strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le {π a d : ℝ} (hπ : π ∈ Ioo 0 1)
    (ha : 0 < a) (had : a < d) (hd : d ≤ min π (1 / 2)) :
    StrictAntiOn (fun ρ ↦ ∫ f, tranchePayoff a d (oneFactorPD π ρ f) ∂gaussianReal 0 1)
      (Ioo 0 1) := by
  have hd1 : d < (1:ℝ) := lt_of_le_of_lt hd (lt_of_le_of_lt (min_le_left π (1 / 2)) hπ.2)
  have ha01 : a ∈ Ioo (0:ℝ) 1 := ⟨ha, lt_trans had hd1⟩
  have hd01 : d ∈ Ioo (0:ℝ) 1 := ⟨ha.trans had, hd1⟩
  have had' : PhiInv a < PhiInv d := strictMonoOn_PhiInv ha01 hd01 had
  refine strictAntiOn_of_deriv_neg (convex_Ioo (0:ℝ) (1:ℝ)) ?_ ?_
  · intro ρ hρ
    exact (hasDerivAt_integral_tranchePayoff hπ ha had hd1 hρ).differentiableAt
      |>.differentiableWithinAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    have hrd : PhiInv d ≤ Real.sqrt (1 - ρ) * PhiInv π := by
      rcases lt_or_ge π (1 / 2) with hπlt | hπge
      · have hπ' : PhiInv π ≤ 0 :=
          le_of_lt (lt_of_not_ge ((PhiInv_nonneg_iff hπ).not.2 (not_le.2 hπlt)))
        have hdle : PhiInv d ≤ PhiInv π :=
          ((strictMonoOn_PhiInv : StrictMonoOn PhiInv (Ioo 0 1)).le_iff_le hd01 hπ
            |>.2 (le_trans hd (min_le_left π (1 / 2))))
        exact le_trans hdle
          (by nlinarith [hπ', Real.sqrt_le_one.2 (by linarith [hρ.1] : (1:ℝ) - ρ ≤ 1),
            Real.sqrt_nonneg (1 - ρ)])
      · have hdle : d ≤ (1:ℝ) / 2 := le_trans hd (min_le_right π (1 / 2))
        have hπ' : (0:ℝ) ≤ PhiInv π := (PhiInv_nonneg_iff hπ).2 hπge
        have hmul : (0:ℝ) ≤ Real.sqrt (1 - ρ) * PhiInv π :=
          mul_nonneg (Real.sqrt_nonneg (1 - ρ)) hπ'
        rcases lt_or_eq_of_le hdle with hdl | hdl
        · exact le_trans (le_of_lt
            (lt_of_not_ge ((PhiInv_nonneg_iff hd01).not.2 (not_le.2 hdl)))) hmul
        · rw [hdl, PhiInv_half]
          exact hmul
    have hr1 : (Real.sqrt (1 - ρ)) ^ 2 < 1 := by
      rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le)]
      linarith [hρ.1]
    have hkey := strictMonoOn_bivariateNormalCondPDF_Iic (PhiInv π) (Real.sqrt (1 - ρ)) hr1
      (Set.mem_Iic.2 (le_trans (le_of_lt had') hrd)) (Set.mem_Iic.2 hrd) had'
    have hrw : Real.sqrt (1 - (Real.sqrt (1 - ρ)) ^ 2) = Real.sqrt ρ := by
      rw [Real.sq_sqrt (sub_nonneg.2 hρ.2.le), sub_sub_cancel]
    rw [hrw] at hkey
    rw [HasDerivAt.deriv (hasDerivAt_integral_tranchePayoff hπ ha had hd1 ⟨hρ.1, hρ.2⟩)]
    refine div_neg_of_neg_of_pos (sub_neg.2 hkey) ?_
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hρ.1))
      (Real.sqrt_pos.2 (sub_pos.2 hρ.2))) (sub_pos.2 had)

end MathFinLib
