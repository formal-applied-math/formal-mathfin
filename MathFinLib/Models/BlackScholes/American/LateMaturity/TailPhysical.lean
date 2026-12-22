/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.BoundaryPhysicalUnits
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailRecovery

/-!
# Physical maturities for all nonnegative yields

For strike `K > 0`, rate `r > 0`, dividend yield `q ≥ 0` and volatility `σ > 0`, the exercise
boundary `brownianUsualExerciseBoundary K r q σ` of the Brownian stopping problem at time to
expiry `τ > 0` equals `K` times the canonical boundary with normalized rates `2 r / σ ^ 2`,
`2 q / σ ^ 2` at time `σ ^ 2 τ / 2`. Statements about the canonical boundary therefore
transfer to physical time.

## Main results

* `physical_normalization`, `physical_stock_normalization`, `physical_log_normalization`: the
  change of units between the physical and the canonical boundary.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, convexity, physical units, time to expiry, dividend yield,
MSC 35R35, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem physical_normalization {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal =
      K*Real.exp
        (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ)) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  let b := canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ)
  let B := K*Real.exp (b (σ^2/2*τ))
  have ht : 0 < σ^2/2*τ := by positivity
  have hBpos : 0 < B := mul_pos hK (Real.exp_pos _)
  have hBK : B ≤ K := by
    have he := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (Hyper.weak_log_neg hk hh ht).le) hK.le
    simpa only [mul_one] using he
  have hcontact (S : ℝ) (hS : 0 < S) :
      brownianUsualAmericanPut K r q σ S τ.toNNReal = max (K-S) 0 ↔ S ≤ B := by
    rw [brownianUsualAmericanPut_normalization hK hr.le hσ hS,
      Real.coe_toNNReal _ hτ.le,← putPayoff_in_stock_units hK hS,mul_right_inj' hK.ne',
      Hyper.weak_contact hk hh ht]
    rw [← Real.exp_le_exp,Real.exp_log (div_pos hS hK),div_le_iff₀ hK]
    dsimp [B,b]
    rw [mul_comm K]
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ path ∂μ, brownian 0 path = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  letI : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  change exerciseThreshold μ brownianUsualFiltration brownian K r q σ τ.toNNReal = B
  have hmem : B ∈ exerciseSet μ brownianUsualFiltration brownian K r q σ τ.toNNReal := by
    refine ⟨hBpos.le,hBK,?_⟩
    have he := (hcontact B hBpos).mpr le_rfl
    rw [max_eq_left (sub_nonneg.mpr hBK)] at he
    convert! he using 1
  apply le_antisymm _ (le_csSup exerciseSet_bddAbove hmem)
  apply csSup_le ⟨0,zero_mem_exerciseSet brownian_completed_measurable hz hK.le hr.le⟩
  intro S hS
  by_cases hSpos : 0 < S
  · apply (hcontact S hSpos).mp
    exact hS.2.2.trans (max_eq_left (sub_nonneg.mpr hS.2.1)).symm
  · exact (le_of_not_gt hSpos).trans hBpos.le

theorem physical_stock_normalization {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal =
      K*canonicalStockBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  rw [physical_normalization hK hr hq hσ hτ,
    Hyper.weak_exp_boundary hk hh (by positivity)]

theorem physical_log_normalization {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal/K) =
      canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ) := by
  rw [physical_normalization hK hr hq hσ hτ,
    mul_div_cancel_left₀ _ hK.ne',Real.log_exp]

variable {K r q σ L : ℝ}

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
