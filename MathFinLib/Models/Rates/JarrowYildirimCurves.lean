/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.JarrowYildirimVariance
public import MathFinLib.Probability.Gaussian.GaussianMoments

/-!
# Inflation caplets on the nominal and real discount curves

Huishu Xue's `JYDrivers.zcCaplet` derives a Black value from the two short-rate
paths. The nominal discount is a Gaussian moment under the given pricing law.
The real discount is the same moment after the exchange tilt, which changes
the log account's mean by its covariance with the exchange driver. Both are
values of unit payments under the corresponding measures.

## Main results

* `integral_inv_jyAccount_real` evaluates the real discount under the exchange tilt.
* `JYDrivers.zcCaplet_eq_curves` expresses the contract value in terms of the two
  bond values and the variance computed from the three correlated drivers.

The real short rate uses its nominal-measure drift. No forward-index process
equation is needed to value the terminal payment.

## References

* [R. Jarrow and Y. Yildirim, *Pricing Treasury Inflation Protected Securities and Related
  Derivatives using an HJM Model*][JarrowYildirim2003], §VII
* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §§15.3 and 17.1
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §17.3, eq. 17.6
* [H. Dam, A. Macrina, D. Skovmand and D. Sloth, *Rational Models for Inflation-Linked
  Derivatives*][DamMacrinaSkovmandSloth2020], §2.2 of the preprint

## Tags

inflation, Jarrow–Yildirim, discount curve, caplet, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib.WienerIntegralL2
open scoped NNReal InnerProductSpace

namespace MathFinLib.Inflation.JarrowYildirim

open Contracts Rates ItoIntegralL2 ItoIntegralLocalised ItoFormulaAdapted

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)

/-- The inverse real account under the real measure has a Gaussian exponential
moment with the exchange covariance subtracted from the exponent. -/
theorem integral_inv_jyAccount_real (T : ℝ≥0) (a : ℝ)
    (g r : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    (∫ ω, (jyAccount hB T a r ω)⁻¹ ∂forwardMeasure P (jyRealMeasureAccount hB T g)) =
      Real.exp (-a + ‖r‖ ^ 2 / 2 - ⟪g, r⟫_ℝ) := by
  have hl := hasLaw_forwardMeasure_wienerIntegralLp_stopped hB T (⟪g, g⟫_ℝ / 2)
    (-1) g r a 1 T
  rw [stoppedKernel_self, real_inner_comm g r] at hl
  have he := integral_exp_mul_of_hasLaw_gaussianReal hl (-1)
  unfold jyRealMeasureAccount
  simp only [jyAccount, ← Real.exp_neg, sub_eq_add_neg,
    neg_one_mul, one_mul, one_pow, neg_sq, Real.coe_toNNReal _ (sq_nonneg _)] at he ⊢
  convert he using 2
  ring

namespace JYDrivers
variable {hB} {T : ℝ≥0} {ρrI ρnI ρnr : ℝ} (d : JYDrivers hB T ρrI ρnI ρnr)
  {ar an : ℝ} (hr : 0 < ar) (hn : 0 < an) (σI σr σn : ℝ)
  (θn θr : ℝ → ℝ) (hθn : Continuous θn) (hθr : Continuous θr) (n₀ r₀ I : ℝ)

local notation "G₀" u:arg h:arg => d.J u h 0 (σI • expKernelLp 0 u)
local notation "N₀" u:arg h:arg => d.J u h 2 (σn • vasicekIntegratedKernelLp hn u)
local notation "R₀" u:arg h:arg => d.J u h 1 (σr • vasicekIntegratedKernelLp hr u)
local notation "θᵣ" => (fun s ↦ θr s - ρrI * σr * σI)
local notation "nPath" => gaussRatePath θn an σn n₀ P (d.meas 2) T
local notation "rPath" => gaussRatePath θᵣ ar σr r₀ P (d.meas 1) T
local notation "Y" => jyPathIndex nPath rPath (d.X 0) I σI
local notation "Mn" => HullWhite.integratedMean θn an n₀
local notation "Mr" => HullWhite.integratedMean θᵣ ar r₀

include hr hn hθn hθr in
/-- The zero-coupon caplet equals the nominal bond value times Black's formula on
the initial index scaled by the ratio of real and nominal bond values. -/
theorem zcCaplet_eq_curves (K : ℝ) (hI : 0 < I) (hK : 0 < K)
    (hv : 0 < jyVariance ar an σI σr σn ρrI ρnI ρnr T) :
    let Dn := shortRateDiscount (fun u ω ↦ ∫ s in Set.Ioc 0 u, nPath s ω ∂timeMeasure)
    let Dr := shortRateDiscount (fun u ω ↦ ∫ s in Set.Ioc 0 u, rPath s ω ∂timeMeasure)
    let Qr := forwardMeasure P (jyRealMeasureAccount hB T (G₀ T le_rfl))
    let Pn := (zeroCouponBond T : Contract Unit).value P Dn (fun _ _ _ ↦ 0)
    let Pr := (zeroCouponBond T : Contract Unit).value Qr Dr (fun _ _ _ ↦ 0)
    0 < Pn ∧ 0 < Pr ∧ (europeanCall K T).value P Dn (fun _ t ω ↦ Y t ω) =
      Pn * blackCaplet (I * Pr / Pn) K
        (Real.sqrt (jyVariance ar an σI σr σn ρrI ρnI ρnr T)) 1 1 := by
  intro Dn Dr Qr Pn Pr
  have hn' : Pn = Real.exp (-Mn T + ‖N₀ T le_rfl‖ ^ 2 / 2) := by
    simp only [Pn, Contract.value_pay, Payoff.eval, mul_one]
    have he := integral_exp_neg_add_mul_wienerIntegralLp hB T (Mn T) 1 (N₀ T le_rfl)
    simp only [one_mul, one_pow, ← lp_two_norm_sq] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [JYChannel.account hB _ (d.meas 2) (d.cont 2) le_rfl
      (d.channel T le_rfl 2) θn hθn hn σn n₀] with ω hw
    simp only [Dn, shortRateDiscount, Real.exp_neg, hw, jyAccount]
  have hr' : Pr = Real.exp (-Mr T + ‖R₀ T le_rfl‖ ^ 2 / 2 -
      ⟪G₀ T le_rfl, R₀ T le_rfl⟫_ℝ) := by
    simp only [Pr, Contract.value_pay, Payoff.eval, mul_one]
    refine Eq.trans (integral_congr_ae ?_)
      (integral_inv_jyAccount_real hB T (Mr T) (G₀ T le_rfl) (R₀ T le_rfl))
    have hac : Qr ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hac.ae_le (JYChannel.account hB _ (d.meas 1) (d.cont 1) le_rfl
      (d.channel T le_rfl 1) θᵣ (hθr.sub continuous_const) hr σr r₀)] with ω hw
    simp only [Dr, shortRateDiscount, Real.exp_neg, hw]
  rw [hn', hr']
  exact ⟨Real.exp_pos _, Real.exp_pos _,
    d.zcCaplet hr hn σI σr σn θn θr hθn hθr n₀ r₀ I K hI hK hv⟩

end JYDrivers
end MathFinLib.Inflation.JarrowYildirim
