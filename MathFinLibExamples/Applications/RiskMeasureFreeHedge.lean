/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Does the choice of risk measure change the hedge?

A desk holds a loss `Y` with volatility 20% and can sell `h` units of a centred hedging instrument
`Z` with volatility 10% and covariance `0.012` with `Y`. The pair is jointly Gaussian. A committee
argues over value-at-risk, expected shortfall and other measures. Under joint normality the hedge
ratio `6/5` is optimal for every law-invariant, cash-additive, positively homogeneous risk
functional that is nonnegative on a standard normal loss, and it cuts the volatility from 20% to
16%: the risk charge above the mean loss falls by exactly one fifth, whichever such measure is
chosen. Value-at-risk at levels of at least `1/2` and expected shortfall are instances.

The joint normality of `(Y, Z)` is an assumption about the reference law, not a market fact.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Theorem 8.28

## Tags

hedge ratio, law invariance, value at risk, expected shortfall, Gaussian, JEL G32, MSC 91G70
-/

@[expose] public section

namespace MathFinLib.Examples.RiskMeasureFreeHedge

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y Z : Ω → ℝ}

/-- **One hedge ratio for every such risk measure**: `h = 6/5` minimizes `ρ(Y − h Z)`, and the
minimal risk is `E Y + (4/25) κ` against `E Y + (1/5) κ` unhedged, where `κ` is the value of `ρ`
on a standard normal loss. -/
theorem hedge_any_measure {ρ : (Ω → ℝ) → ℝ} {κ : ℝ} (hρ : IsLawInvariant P ρ)
    (hcash : ∀ L, Integrable L P → ∀ c : ℝ, ρ (fun ω ↦ L ω + c) = ρ L + c)
    (hhom : ∀ L, Integrable L P → ∀ c : ℝ, 0 ≤ c → ρ (fun ω ↦ c * L ω) = c * ρ L)
    (hκ : ∀ N, HasLaw N (gaussianReal 0 1) P → ρ N = κ) (hκ0 : 0 ≤ κ)
    (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, Z ω)) P) (hZmean : P[Z] = 0)
    (hY : Var[Y; P] = 1 / 25) (hZ : Var[Z; P] = 1 / 100) (hcov : cov[Y, Z; P] = 3 / 250) :
    IsMinOn (fun h : ℝ ↦ ρ (fun ω ↦ Y ω - h * Z ω)) univ (6 / 5) ∧
      ρ (fun ω ↦ Y ω - 6 / 5 * Z ω) = P[Y] + 4 / 25 * κ ∧ ρ Y = P[Y] + 1 / 5 * κ := by
  have := hYZ.isProbabilityMeasure
  have hL (h : ℝ) : HasGaussianLaw (fun ω ↦ Y ω - h * Z ω) P := by
    simpa using hYZ.map_fun
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) - h • (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hF (h : ℝ) : ρ (fun ω ↦ Y ω - h * Z ω) =
      P[Y] + √Var[fun ω ↦ Y ω - h * Z ω; P] * κ := by
    rw [hρ.eq_of_hasGaussianLaw hcash hhom hκ (hL h),
      integral_sub hYZ.fst.integrable (hYZ.snd.integrable.const_mul h), integral_const_mul,
      hZmean, mul_zero, sub_zero]
  have hβ : beta cov[Y, Z; P] Var[Z; P] = 6 / 5 := by
    rw [hcov, hZ, beta]
    norm_num
  refine ⟨hβ ▸ isMinOn_hedged_beta_of_meanStdDev hYZ hF hκ0 (by rw [hZ]; norm_num), ?_, ?_⟩
  · have hv : Var[fun ω ↦ Y ω - 6 / 5 * Z ω; P] = (4 / 25) ^ 2 := by
      rw [variance_fun_sub hYZ.fst.memLp_two (hYZ.snd.memLp_two.const_mul _), variance_const_mul,
        covariance_const_mul_right, hY, hZ, hcov]
      norm_num
    rw [hF, hv, Real.sqrt_sq (by norm_num)]
  · rw [hρ.eq_of_hasGaussianLaw hcash hhom hκ (L := Y) hYZ.fst, hY,
      show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The same hedge for value-at-risk and expected shortfall**: at any level `α ∈ [1/2, 1)` for
value-at-risk and any level `β ∈ (0, 1)` for expected shortfall. -/
theorem hedge_valueAtRisk_and_expectedShortfall {α β : ℝ} (hα : α ∈ Ico (1 / 2) 1)
    (hβ : β ∈ Ioo 0 1) (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, Z ω)) P) (hZmean : P[Z] = 0)
    (hY : Var[Y; P] = 1 / 25) (hZ : Var[Z; P] = 1 / 100) (hcov : cov[Y, Z; P] = 3 / 250) :
    IsMinOn (fun h : ℝ ↦ valueAtRisk (fun ω ↦ Y ω - h * Z ω) P α) univ (6 / 5) ∧
      IsMinOn (fun h : ℝ ↦ expectedShortfall (fun ω ↦ Y ω - h * Z ω) P β) univ (6 / 5) := by
  have := hYZ.isProbabilityMeasure
  have hα' : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  have hVaR := hedge_any_measure (isLawInvariant_valueAtRisk (P := P) α)
    (fun _ hL m ↦ valueAtRisk_add_const hL.aemeasurable hα' m)
    (fun _ hL _ hc ↦ valueAtRisk_const_mul hL.aemeasurable hα' hc)
    (fun _ hN ↦ valueAtRisk_eq_quantile hN) ((PhiInv_nonneg_iff hα').2 hα.1)
    hYZ hZmean hY hZ hcov
  refine ⟨hVaR.1, ?_⟩
  have hβZ : beta cov[Y, Z; P] Var[Z; P] = 6 / 5 := by
    rw [hcov, hZ, beta]
    norm_num
  exact hβZ ▸ isMinOn_expectedShortfall_hedged_beta hYZ hβ hZmean (by rw [hZ]; norm_num)

end MathFinLib.Examples.RiskMeasureFreeHedge
