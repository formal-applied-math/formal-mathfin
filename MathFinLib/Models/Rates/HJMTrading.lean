/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMHoLee
public import MathFinLib.Pricing.ContinuousSelfFinancing
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonClock
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaAdaptedProcess

/-!
# Bank account and bond trading under HJM

An HJM bank account with a continuous short-rate path accrues at that rate times its unit
price. In the zero-volatility Ho–Lee model the forward curve is deterministic and can vary with
maturity. A zero-coupon bond has the same accrual rate as the account, so one may buy it using
cash borrowed from the account and repay the loan with its maturity payment.

## Main definitions

* `hoLeeZeroVolMarket` trades the HJM zero-coupon bond and uses the HJM bank account.
* `hoLeeZeroVolItoMarket` supplies the two price dynamics on the bond's horizon.

## Main results

* `HJMModel.bankAccount_eq_integral`: the HJM account has absolutely continuous dynamics
  for continuous short-rate paths.
* `hoLee_zeroVol_bond_financed`: borrowing the quoted initial bond price to buy one bond is
  self-financing. The marked wealth is zero throughout the trading interval.

## References

* [D. Heath et al., *Bond pricing and the term structure of interest rates*][HeathJarrowMorton1992]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §10.3

## Tags

HJM, Ho–Lee model, zero-coupon bond, bank account, self-financing strategy, MSC 91G30, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.Contracts MathFinLib.ContinuousMarket MathFinLib.ItoIntegralL2
open MathFinLib.ItoIntegralProcessGeneral (timeMeasure_Ioc_eq_interval)
open MathFinLib.FilteredIto.CommonClock (itoContinuousMod_zero_kernel)
open MathFinLib.FilteredIto.CommonIto (setIntegral_Ioc_sub integrableOn_of_continuousOn)
open MathFinLib.ItoFormulaAdapted (continuous_driftPath_of_continuous)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal

namespace MathFinLib.HJM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBm : ∀ t, Measurable (B t)} {H : ℝ≥0}

/-- The short rate is the proportional growth rate of the HJM bank account on each
continuous short-rate path. -/
theorem HJMModel.bankAccount_eq_integral (J : HJMModel μ hB hBm H) {ω : Ω}
    (h : Continuous fun s ↦ J.shortRate s ω) (t : ℝ≥0) :
    J.bankAccount t ω = 1 + ∫ s in Ioc 0 t, J.shortRate s ω * J.bankAccount s ω ∂timeMeasure := by
  let ρ : ℝ → ℝ := fun s ↦ J.shortRate s.toNNReal ω
  have hc : Continuous ρ := h.comp continuous_real_toNNReal
  let A : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, ρ s
  have hA (u : ℝ) : HasDerivAt A (ρ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have heq (u : ℝ≥0) : J.bankAccount u ω = Real.exp (A u) :=
    congrArg Real.exp (timeMeasure_Ioc_eq_interval u)
  have hd (u : ℝ) : HasDerivAt (fun s ↦ Real.exp (A s)) (ρ u * Real.exp (A u)) u := by
    simpa only [mul_comm] using (hA u).exp
  have hi : Continuous fun u ↦ ρ u * Real.exp (A u) :=
    hc.mul (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun u ↦ (hA u).continuousAt))
  calc
    J.bankAccount t ω = Real.exp (A t) := heq t
    _ = 1 + ∫ s in (0 : ℝ)..(t : ℝ), ρ s * Real.exp (A s) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hi.intervalIntegrable _ _)]
      simp [A]
    _ = _ := by
      simp_rw [heq]
      rw [timeMeasure_Ioc_eq_interval]
      congr 1
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx₀ : 0 ≤ x := ((uIcc_of_le (NNReal.coe_nonneg t)) ▸ hx).1
      simp only [ρ, Real.coe_toNNReal x hx₀]

variable (hB) (hBm) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
  (U : ℝ≥0) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀)

/-- At zero volatility the HJM short rate follows the initial forward curve. -/
theorem hoLee_zeroVol_rate (t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBm hBc U 0 f₀ hf₀).shortRate t ω = f₀ t := by
  simp [HJMModel.shortRate, hoLee, hoLeeFwd]

/-- The bank account of zero-volatility Ho–Lee is the accumulation of the initial curve. -/
theorem hoLee_zeroVol_bank (t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBm hBc U 0 f₀ hf₀).bankAccount t ω =
      Real.exp (∫ s in Ioc 0 t, f₀ s ∂timeMeasure) := by
  simp [HJMModel.bankAccount, HJMModel.integratedRate, hoLee_zeroVol_rate]

/-- The bond price discounts the remaining span of the initial curve. -/
theorem hoLee_zeroVol_bond (t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBm hBc U 0 f₀ hf₀).bond t U ω = Real.exp (-∫ s in Ioc t U, f₀ s ∂timeMeasure) := by
  simp [HJMModel.bond, hoLee, hoLeeFwd]

/-- The deterministic bond grows with the bank account until maturity and is constant after. -/
theorem hoLee_zeroVol_bond_eq_bank (t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBm hBc U 0 f₀ hf₀).bond t U ω = Real.exp (-∫ s in Ioc 0 U, f₀ s ∂timeMeasure)
      * (hoLee hB hBm hBc U 0 f₀ hf₀).bankAccount (min t U) ω := by
  have hi : IntegrableOn f₀ (Ioc 0 U) timeMeasure := integrableOn_of_continuousOn hf₀.continuousOn
  rw [hoLee_zeroVol_bond, hoLee_zeroVol_bank, ← Real.exp_add]
  by_cases ht : t ≤ U
  · rw [min_eq_left ht, ← setIntegral_Ioc_sub hi ht le_rfl]
    congr 1
    ring
  · rw [min_eq_right (not_le.mp ht).le, Ioc_eq_empty_of_le (not_le.mp ht).le, setIntegral_empty,
      neg_zero, neg_add_cancel]

/-- The HJM bond maturing at `U` is the single traded asset. The bank account is
the same HJM model's money market. The forward curve can be any continuous deterministic curve. -/
noncomputable def hoLeeZeroVolMarket : Market Unit Ω where
  P := μ
  𝓕 := natFiltration hBm
  asset _ t := (hoLee hB hBm hBc U 0 f₀ hf₀).bond t U
  numeraire := (hoLee hB hBm hBc U 0 f₀ hf₀).bankAccount
  numeraire_pos := (hoLee hB hBm hBc U 0 f₀ hf₀).bankAccount_pos
  asset_adapted _ t := by
    change StronglyMeasurable[natFiltration hBm t]
      (fun ω ↦ (hoLee hB hBm hBc U 0 f₀ hf₀).bond t U ω)
    simp_rw [hoLee_zeroVol_bond]
    exact stronglyMeasurable_const
  numeraire_adapted t := by
    change StronglyMeasurable[natFiltration hBm t]
      (fun ω ↦ (hoLee hB hBm hBc U 0 f₀ hf₀).bankAccount t ω)
    simp_rw [hoLee_zeroVol_bank]
    exact stronglyMeasurable_const

/-- The deterministic-curve bond and bank account accrue at the HJM short rate, with
zero diffusion. The bank dynamics and the model's bond definition give both price equations. -/
noncomputable def hoLeeZeroVolItoMarket :
    @ItoMarket Ω mΩ (hoLeeZeroVolMarket hB hBm hBc U f₀ hf₀) B U ‹IsProbabilityMeasure μ› := by
  let M := hoLeeZeroVolMarket hB hBm hBc U f₀ hf₀
  letI : IsProbabilityMeasure M.P := ‹IsProbabilityMeasure μ›
  let N := (hoLee hB hBm hBc U 0 f₀ hf₀).bankAccount
  let p := Real.exp (-∫ s in Ioc 0 U, f₀ s ∂timeMeasure)
  let b (t : ℝ≥0) (ω : Ω) := f₀ t * M.asset () t ω
  let a (t : ℝ≥0) (ω : Ω) := f₀ t * N t ω
  let z : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  have hz : MemLp (Function.uncurry z) 2 (trimMeasureT (μ := μ) U (natFiltration hBm)) :=
    MemLp.zero
  have ha (t : ℝ≥0) (ω : Ω) : a t ω =
      f₀ t * Real.exp (∫ s in Ioc 0 t, f₀ s ∂timeMeasure) := by
    simp [a, N, hoLee_zeroVol_bank]
  have hb (t : ℝ≥0) (ω : Ω) : b t ω =
      f₀ t * (p * Real.exp (∫ s in Ioc 0 (min t U), f₀ s ∂timeMeasure)) := by
    simp only [b, M, hoLeeZeroVolMarket, hoLee_zeroVol_bond_eq_bank, hoLee_zeroVol_bank, p]
  have hdet : Continuous (fun t ↦ Real.exp (∫ s in Ioc 0 t, f₀ s ∂timeMeasure)) :=
    Real.continuous_exp.comp (continuous_driftPath_of_continuous (b := fun t (_ : Unit) ↦ f₀ t)
      (ω := ()) hf₀)
  have hbcont : Continuous (fun t ↦
      f₀ t * (p * Real.exp (∫ s in Ioc 0 (min t U), f₀ s ∂timeMeasure))) :=
    hf₀.mul (continuous_const.mul (hdet.comp (continuous_id.min continuous_const)))
  have hacont : Continuous (fun t ↦ f₀ t * Real.exp (∫ s in Ioc 0 t, f₀ s ∂timeMeasure)) :=
    hf₀.mul hdet
  have hN (t : ℝ≥0) (ω : Ω) : N t ω = 1 + ∫ s in Ioc 0 t, a s ω ∂timeMeasure := by
    refine ((hoLee hB hBm hBc U 0 f₀ hf₀).bankAccount_eq_integral ?_ t).trans ?_
    · simpa only [hoLee_zeroVol_rate] using hf₀
    · simp only [hoLee_zeroVol_rate, a, N]
  refine
    { driver := hB.isFilteredPreBrownian hBm
      driver_measurable := hBm
      driver_continuous := hBc
      stockDrift := b
      stockVol := z
      bankRate := a
      stockDrift_predictable := by
        rw [show b = _ from funext fun t ↦ funext (hb t)]
        exact isStronglyPredictable_deterministic hBm hbcont
      stockVol_predictable := stronglyMeasurable_const
      bankRate_predictable := by
        rw [show a = _ from funext fun t ↦ funext (ha t)]
        exact isStronglyPredictable_deterministic hBm hacont
      stockDrift_integrable := ae_of_all _ fun ω ↦ by
        simp_rw [hb]
        exact integrableOn_of_continuousOn hbcont.continuousOn
      bankRate_integrable := ae_of_all _ fun ω ↦ by
        simp_rw [ha]
        exact integrableOn_of_continuousOn hacont.continuousOn
      stockVol_memLp := hz
      asset_eq := ?_
      numeraire_eq := ae_of_all _ fun ω t _ ↦ by
        simpa only [M, hoLeeZeroVolMarket, HJMModel.bankAccount_zero, N] using hN t ω }
  have hzLp : hz.toLp _ = 0 := by
    refine Lp.ext (hz.coeFn_toLp.trans ?_)
    exact (Lp.coeFn_zero ℝ 2 _).symm
  filter_upwards [itoContinuousMod_zero_kernel (hB.isFilteredPreBrownian hBm) hBc U] with ω hZ t ht
  change M.asset () t ω = M.asset () 0 ω + (∫ s in Ioc 0 t, b s ω ∂timeMeasure)
    + FilteredIto.CommonContinuous.itoContinuousMod (μ := μ) U hBm (hz.toLp _) t ω
  have hzero : FilteredIto.CommonContinuous.itoContinuousMod (μ := μ) U hBm
      (0 : Lp ℝ 2 (trimMeasureT (μ := μ) U (natFiltration hBm))) t ω = 0 := hZ t ht
  rw [hzLp, hzero, add_zero]
  change (hoLee hB hBm hBc U 0 f₀ hf₀).bond t U ω
    = (hoLee hB hBm hBc U 0 f₀ hf₀).bond 0 U ω + _
  rw [hoLee_zeroVol_bond_eq_bank, min_eq_left ht, hoLee_bond_zero]
  change p * N t ω = p + _
  rw [hN t ω, mul_add, mul_one, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hsU : s ≤ U := hs.2.trans ht
  simp only [hb, hoLee_zeroVol_bank, N, a, min_eq_left hsU]
  ring

/-- Buying the HJM bond by borrowing its initial price finances the maturity payment.
This applies to every continuous deterministic initial curve in the zero-volatility model. -/
theorem hoLee_zeroVol_bond_financed :
    let M := hoLeeZeroVolMarket hB hBm hBc U f₀ hf₀
    let J := hoLee hB hBm hBc U 0 f₀ hf₀
    let p := ∫ ω, J.discount U ω ∂μ
    letI : IsProbabilityMeasure M.P := ‹IsProbabilityMeasure μ›
    IsSelfFinancing (hoLeeZeroVolItoMarket hB hBm hBc U f₀ hf₀) (fun _ _ ↦ 1) (fun _ _ ↦ -p) ∧
      ∀ ω t, t ≤ U → portfolioValue M (fun _ _ ↦ 1) (fun _ _ ↦ -p) t ω = 0 := by
  intro M J p
  let : IsProbabilityMeasure M.P := ‹IsProbabilityMeasure μ›
  have hp : p = Real.exp (-∫ s in Ioc 0 U, f₀ s ∂timeMeasure) :=
    hoLee_integral_discount hB hBm hBc U 0 f₀ hf₀ le_rfl
  refine ⟨(hoLeeZeroVolItoMarket hB hBm hBc U f₀ hf₀).isSelfFinancing_const 1 (-p), ?_⟩
  intro ω t ht
  change 1 * J.bond t U ω + (-p) * J.bankAccount t ω = 0
  rw [hoLee_zeroVol_bond_eq_bank, min_eq_left ht, hp]
  ring

end MathFinLib.HJM
