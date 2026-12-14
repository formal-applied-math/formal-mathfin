/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFin.Models.Rates.HJMDriftCondition
public import MathFin.Models.Rates.GaussianShortRateSDE
public import MathFin.Models.Rates.HullWhiteBond
public import MathFin.Probability.Brownian.Wiener.WienerIntegralProcess

/-!
# Exponential HJM volatility and Gaussian short rates

The drift accumulated up to observation time `t` cancels the initial convexity correction
except for the correction over the remaining maturity. The stochastic integral factors into
the Vasicek diffusion at `t` times the exponential maturity loading. The diagonal therefore
has the Hull–White rate as a modification. Integrating over maturities gives the affine bond.

## Main definitions

* `HJMModel.HasExponentialVol`: exponential volatility, the integrated drift restriction
  with maturity continuity, and the initial curve induced by the forcing function.

## Main results

* `HasExponentialVol.forward_eq`: the forward curve at a fixed time and maturity.
* `HasExponentialVol.shortRate_eq`: identification with the Hull–White Wiener representation.
* `HasExponentialVol.bond_eq_hullWhite`: the HJM bond agrees with conditional discount pricing.
* `HasExponentialVol.bond_eq_vasicek`: constant forcing gives the existing Vasicek formula.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §3.3

## Tags

Heath–Jarrow–Morton, Vasicek, Hull–White, affine term structure, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFin.HJM.HJMModel

open ItoIntegralL2 WienerIntegralL2 ItoIntegralProcessGeneral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBm : ∀ s, Measurable (B s)}
  {H : ℝ≥0} (M : HJMModel μ hB hBm H)

/-- Exponential HJM data with initial curve induced by the forcing `θ`. The drift restriction
is integrated in maturity. Neither a short-rate equation nor a bond price is assumed. -/
structure HasExponentialVol (θ : ℝ → ℝ) (κ σ r₀ : ℝ) : Prop where
  /-- Forward volatility on the maturity triangle. -/
  vol : ∀ s u ω, s ≤ u → M.vol s u ω = σ * Real.exp (-(κ * ((u : ℝ) - s)))
  /-- Maturity regularity for differentiation of the drift restriction. -/
  continuous : ∀ s ω, ContinuousOn (fun u ↦ M.drift s u ω) (Ici s)
  /-- Integrated HJM drift restriction. -/
  drift : ∀ s ω u, s ≤ u → M.starDrift s u ω = M.starVol s u ω ^ 2 / 2
  /-- The initial forward is the deterministic rate less the convexity correction. -/
  initial : ∀ u ω, M.fwd 0 u ω = HullWhite.deterministic θ κ r₀ u -
    σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * u))) ^ 2

namespace HasExponentialVol

variable {M} {θ : ℝ → ℝ} {κ σ r₀ : ℝ} (h : M.HasExponentialVol θ κ σ r₀)
  (hκ : 0 < κ)

include h hκ

private lemma drift_integral {t u : ℝ≥0} (htu : t ≤ u) (ω : Ω) :
    ∫ s in Ioc 0 t, M.drift s u ω ∂timeMeasure =
      σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * u))) ^ 2 -
      σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * ((u : ℝ) - t)))) ^ 2 := by
  let g := fun x : ℝ ↦ σ ^ 2 * Real.exp (-(κ * ((u : ℝ) - x))) *
    vasicekBondB κ ((u : ℝ) - x)
  have he : EqOn (fun s ↦ M.drift s u ω) (fun s : ℝ≥0 ↦ g s) (Ioc 0 t) :=
    fun s hs ↦ M.drift_of_exp_vol hκ.ne' (fun v hv ↦ h.vol s v ω hv)
      (h.continuous s ω) (h.drift s ω) (hs.2.trans htu)
  have hd (x : ℝ) : HasDerivAt (fun y ↦ -(σ ^ 2 / (2 * κ ^ 2)) *
      (1 - Real.exp (-(κ * ((u : ℝ) - y)))) ^ 2) (g x) x := by
    refine ((((hasDerivAt_neg_mul_sub κ u x).exp.const_sub 1).pow 2).const_mul
      (-(σ ^ 2 / (2 * κ ^ 2)))).congr_deriv ?_
    dsimp [g, vasicekBondB]
    field_simp
  have hg : Continuous g := by unfold g vasicekBondB; fun_prop
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_timeMeasure_Ioc_eq_intervalIntegral
    (zero_le (a := t)) g, NNReal.coe_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd x) (hg.intervalIntegrable _ _), sub_zero]
  ring

/-- At fixed maturity the random forward component is the Vasicek diffusion scaled by
the exponential loading from observation to maturity. -/
theorem forward_eq {t u : ℝ≥0} (htu : t ≤ u) (htH : t ≤ H) :
    M.fwd t u =ᵐ[μ] fun ω ↦ HullWhite.deterministic θ κ r₀ u -
      σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * ((u : ℝ) - t)))) ^ 2 +
      Real.exp (-(κ * ((u : ℝ) - t))) * vasicekDiffusionTerm hB κ σ hκ.le t ω := by
  let c := Real.exp (-(κ * ((u : ℝ) - t))) * σ
  let f := vasicekKernelLp κ hκ.le t
  have hf : ⇑(c • f) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
      fun s ↦ c * vasicekKernel κ t s := by
    filter_upwards [Lp.coeFn_smul c f, vasicekKernelLp_coeFn κ hκ.le t] with s hs he
    rw [hs, Pi.smul_apply, smul_eq_mul, show f s = _ from he]
  have hI := WienerIntegralIto.itoProcessCLM_eq_wiener_of_det hB hBm htH (M.volLp u)
    (c • f) _ hf (by
      filter_upwards [M.volLp_ae u] with p hp hs
      rw [hp, h.vol _ _ _ (hs.trans htu)]
      dsimp [c, vasicekKernel]
      rw [mul_comm _ σ, mul_assoc, ← Real.exp_add]
      congr 2
      ring)
  rw [map_smul] at hI
  have he := M.fwd_ito u t htu htH
  rw [hI] at he
  filter_upwards [he, Lp.coeFn_smul c (wienerIntegralLp B hB t f)] with ω hω hc
  rw [hω, hc, Pi.smul_apply, smul_eq_mul, h.initial, h.drift_integral hκ htu]
  dsimp [c, f, vasicekDiffusionTerm]
  ring

/-- The diagonal forward equals the Hull–White short rate almost surely at each fixed time. -/
theorem shortRate_eq {t : ℝ≥0} (ht : t ≤ H) :
    M.shortRate t =ᵐ[μ] HullWhite.shortRate hB θ κ σ r₀ hκ t := by
  filter_upwards [h.forward_eq hκ le_rfl ht] with ω he
  simpa [shortRate, HullWhite.shortRate, vasicekDiffusionTerm] using he

/-- On continuous Brownian paths the HJM diagonal admits the library's Gaussian rate
as a modification. The latter solves the Hull–White SDE on the whole horizon. -/
theorem shortRate_sde (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) :
    (∀ t, t ≤ H → M.shortRate t =ᵐ[μ] Rates.gaussRatePath θ κ σ r₀ μ hBm H t) ∧
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) H,
      Rates.gaussRatePath θ κ σ r₀ μ hBm H t ω =
        r₀ + ∫ s in Ioc 0 t, (θ s - κ * Rates.gaussRatePath θ κ σ r₀ μ hBm H s ω) ∂timeMeasure
          + ItoIntegralLocalised.predItoIntegral (μ := μ) H hBm
            (isStronglyPredictable_const hBm σ) t ω := by
  refine ⟨fun t ht ↦ ?_, Rates.gaussRatePath_solves_sde hB hBm hBc H θ hθ κ σ r₀⟩
  filter_upwards [h.shortRate_eq hκ ht, Rates.shortRate_ae_eq_driver hB θ κ σ r₀ hκ t,
    Rates.gaussDriver_ae_eq_wienerIntegralLp hB hBm hBc hκ.le ht] with ω he hd hw
  rw [he, hd, Rates.gaussRatePath, hw]

omit h in
private lemma integral_forward (hθ : Continuous θ) (σ r₀ z : ℝ) {t T : ℝ≥0} (ht : t ≤ T) :
    (∫ u in (t : ℝ)..T, HullWhite.deterministic θ κ r₀ u -
      σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * (u - t)))) ^ 2 +
      Real.exp (-(κ * (u - t))) * z) =
      vasicekBondB κ ((T : ℝ) - t) * (HullWhite.deterministic θ κ r₀ t + z) +
      (∫ s in (t : ℝ)..T, θ s * vasicekBondB κ (T - s)) -
      σ ^ 2 / 2 * vasicekBondV κ ((T : ℝ) - t) := by
  have hc : Continuous fun u : ℝ ↦ σ ^ 2 / (2 * κ ^ 2) *
      (1 - Real.exp (-(κ * (u - t)))) ^ 2 := by fun_prop
  have he : Continuous fun u : ℝ ↦ Real.exp (-(κ * (u - t))) * z := by fun_prop
  have hm := Rates.continuous_deterministic θ hθ κ r₀
  have shift (g : ℝ → ℝ) :
      (∫ u in (t : ℝ)..T, g (u - t)) = ∫ s in (0 : ℝ)..((T - t : ℝ≥0) : ℝ), g s := by
    rw [intervalIntegral.integral_comp_sub_right, sub_self, NNReal.coe_sub ht]
  have hd := HullWhite.integratedMean_sub θ hθ κ r₀ t T hκ.ne'
  unfold HullWhite.integratedMean at hd
  rw [← intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable 0 t)
    (hm.intervalIntegrable t T), add_sub_cancel_left] at hd
  rw [intervalIntegral.integral_add (f := fun u : ℝ ↦ HullWhite.deterministic θ κ r₀ u -
      σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * (u - t)))) ^ 2)
      ((hm.sub hc).intervalIntegrable t T) (he.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hm.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hd,
    shift (fun s ↦ σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * s))) ^ 2),
    HullWhite.calibCorrection_integral κ σ hκ.ne', intervalIntegral.integral_mul_const,
    shift (fun s ↦ Real.exp (-(κ * s))), HullWhite.integral_exp_neg_eq_bondB κ _ hκ.ne',
    NNReal.coe_sub ht]
  ring

/-- Integrating the forward curve gives the affine bond at any observation time.
Joint measurability allows the exceptional set for each maturity to depend on maturity. -/
theorem bond_affine (hθ : Continuous θ) {t T : ℝ≥0} (ht : t ≤ T) (htH : t ≤ H)
    (hm : Measurable fun p : ℝ≥0 × Ω ↦ M.fwd t p.1 p.2) :
    M.bond t T =ᵐ[μ] fun ω ↦ HullWhite.bondA (fun s ↦ θ ((t : ℝ) + s)) σ κ ((T - t : ℝ≥0) : ℝ)
      * Real.exp (-(vasicekBondB κ ((T - t : ℝ≥0) : ℝ) *
        HullWhite.shortRate hB θ κ σ r₀ hκ t ω)) := by
  let G := fun (u z : ℝ) ↦ HullWhite.deterministic θ κ r₀ u -
    σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * (u - t)))) ^ 2 +
    Real.exp (-(κ * (u - t))) * z
  let Z := vasicekDiffusionTerm hB κ σ hκ.le t
  have hz : Measurable Z := measurable_const.mul (Lp.stronglyMeasurable _).measurable
  have hG : Measurable (fun p : ℝ≥0 × Ω ↦ G p.1 (Z p.2)) := by
    have hd := (Rates.continuous_deterministic θ hθ κ r₀).measurable
    unfold G
    fun_prop
  have hs : ∀ᵐ ω ∂μ, ∀ᵐ u ∂timeMeasure.restrict (Ioc t T), M.fwd t u ω = G u (Z ω) := by
    refine (Measure.ae_ae_comm (p := fun u ω ↦ M.fwd t u ω = G u (Z ω))
      (measurableSet_eq_fun hm hG)).mp ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ h.forward_eq hκ hu.1.le htH
  filter_upwards [hs] with ω hw
  have he : (∫ u in Ioc t T, M.fwd t u ω ∂timeMeasure) = ∫ u in (t : ℝ)..T, G u (Z ω) :=
    (integral_congr_ae hw).trans
      (setIntegral_timeMeasure_Ioc_eq_intervalIntegral ht (fun x ↦ G x (Z ω)))
  rw [bond, he, NNReal.coe_sub ht, HullWhite.bondA_shift, ← Real.exp_add]
  dsimp only [G]
  rw [integral_forward hκ hθ σ r₀ (Z ω) ht]
  unfold HullWhite.shortRate Z vasicekDiffusionTerm
  congr 1
  ring

/-- The HJM bond is the conditional price under the Hull–White discount process. -/
theorem bond_eq_hullWhite (hθ : Continuous θ) {t T : ℝ≥0} (ht : t ≤ T) (htH : t ≤ H)
    (hm : Measurable fun p : ℝ≥0 × Ω ↦ M.fwd t p.1 p.2) :
    M.bond t T =ᵐ[μ] Contracts.bondPrice μ (Filtration.natural B fun s ↦
      (hBm s).stronglyMeasurable) (Contracts.shortRateDiscount
        (HullWhite.integratedRate hB θ κ σ r₀ hκ)) t T :=
  (h.bond_affine hκ hθ ht htH hm).trans
    (Contracts.bondPrice_hullWhite hB hBm hθ κ σ r₀ hκ ht).symm

omit h in
/-- Constant forcing gives the Vasicek affine formula evaluated at the HJM short rate. -/
theorem bond_eq_vasicek {a : ℝ} (hv : M.HasExponentialVol (fun _ ↦ κ * a) κ σ r₀)
    {t T : ℝ≥0} (ht : t ≤ T) (htH : t ≤ H)
    (hm : Measurable fun p : ℝ≥0 × Ω ↦ M.fwd t p.1 p.2) :
    M.bond t T =ᵐ[μ] fun ω ↦ vasicekBondFormula a σ κ ((T - t : ℝ≥0) : ℝ)
      (M.shortRate t ω) := by
  filter_upwards [hv.bond_affine hκ continuous_const ht htH hm,
    hv.shortRate_eq hκ htH] with ω he hr
  rw [he, hr, HullWhite.bondA_const a σ hκ.ne', vasicekBondFormula]

omit h in
/-- Restarting Vasicek from the observed short rate prices the same remaining cash flow.
The integration variable belongs to the restarted model. -/
theorem bond_eq_vasicek_discount {a : ℝ} (hv : M.HasExponentialVol (fun _ ↦ κ * a) κ σ r₀)
    {t T : ℝ≥0} (ht : t ≤ T) (htH : t ≤ H)
    (hm : Measurable fun p : ℝ≥0 × Ω ↦ M.fwd t p.1 p.2) :
    M.bond t T =ᵐ[μ] fun ω ↦ ∫ η,
      Real.exp (-(vasicekIntegratedRate hB (M.shortRate t ω) a σ hκ (T - t) η)) ∂μ := by
  filter_upwards [hv.bond_eq_vasicek hκ ht htH hm] with ω he
  rw [he, vasicekBondPrice_affine hB _ a σ hκ (T - t)]

omit h in
/-- The unit payment at remaining maturity has exactly the HJM bond value when
discounted from the observed rate under the restarted Vasicek model. -/
theorem bond_eq_vasicek_value {ι : Type*} {a : ℝ}
    (hv : M.HasExponentialVol (fun _ ↦ κ * a) κ σ r₀) {t T : ℝ≥0} (ht : t ≤ T) (htH : t ≤ H)
    (hm : Measurable fun p : ℝ≥0 × Ω ↦ M.fwd t p.1 p.2) (X : ι → ℝ≥0 → Ω → ℝ) :
    M.bond t T =ᵐ[μ] fun ω ↦ (Contracts.zeroCouponBond (T - t) : Contracts.Contract ι).value μ
      (Contracts.shortRateDiscount (vasicekIntegratedRate hB (M.shortRate t ω) a σ hκ)) X := by
  filter_upwards [hv.bond_eq_vasicek_discount hκ ht htH hm] with ω he
  rw [he, Contracts.zeroCouponBond, Contracts.Contract.value_pay]
  simp [Contracts.shortRateDiscount, Contracts.Payoff.eval]

end HasExponentialVol

end MathFin.HJM.HJMModel
