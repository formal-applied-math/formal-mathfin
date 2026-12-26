/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Credit.DVA
public import MathFinLib.Probability.Dependence.HoeffdingCovariance

/-!
# Default losses under a joint pricing law

The exposure, default time and deflator can all depend on the same outcome. We value the
existing `DefaultLossClaim` on that space. A default on the horizon pays on that date, and a
time beyond the horizon represents survival through the horizon. No time interpolation is
needed if all defaults by maturity lie on a finite grid.

On the grid, the discounted positive exposure at a date contributes only on that date's
default event. The difference from multiplying marginal expected exposure by default mass
is a covariance, computed here with the **discounted** exposure. With a stochastic deflator,
independence of the undiscounted exposure and default does not suffice for factorization.

## Main definitions

* `valueOfDefaultLoss`: the value of the default-loss claim on a common outcome space.

## Main results

* `valueOfDefaultLoss_eq_integral`: valuation by loss at the actual default time.
* `valueOfDefaultLoss_mono`: monotonicity in the exposure and in the set of counted defaults.
* `valueOfDefaultLoss_eq_grid`: valuation by exact default-date events on a finite grid.
* `valueOfDefaultLoss_eq_grid_add_covariance`: the marginal estimate plus a covariance
  correction on each grid date.
* `valueOfDefaultLoss_eq_cdsParSpread_add_covariance`: on a single accrual period,
  use the marginal par CDS spread and risky annuity to compute the marginal estimate.
* `valueOfDefaultLoss_prod`, `valueOfDefaultLoss_neg_prod`: the existing independent CVA
  and DVA are product-law specializations.
* `valueOfDefaultLoss_prod_eq_density`: the independent continuous-hazard reduction.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §§9.1, 24.7 and 25.2.
* [A. Pallavicini, D. Perini and D. Brigo, *Funding Valuation Adjustment: a consistent framework
  including CVA, DVA, collateral, netting rules and re-hypothecation*][PallaviciniPeriniBrigo2011],
  §1.2 and §3.3, equation (4), for deflating the close-out at default. This module includes
  default at maturity and derives its covariance decomposition from the exact date-event sum.

## Tags

credit valuation adjustment, wrong-way risk, default time, exposure at default, covariance,
MSC 91G40, JEL G32
-/

@[expose] public section

namespace MathFinLib.CVA

open MeasureTheory ProbabilityTheory Set Contracts
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- Value of the default-loss claim on a common outcome space, with contemporaneous exposure
and a possibly stochastic deflator. For pricing, use a pricing law and integrable deflated
cashflows. The time `τ` is nonnegative and loss is paid only if `τ ≤ T`. -/
noncomputable def valueOfDefaultLoss (Q : Measure Ω) (D V : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0) (T : ℝ≥0) (LGD : ℝ) : ℝ :=
  HasCashflows.value Q D
    (fun (i : Bool) t ω ↦ if i then V t ω else defaultIndicator (fun v ↦ (τ v : ℝ)) () t ω)
    (⟨T, LGD, fun x ↦ x false, fun _ x ↦ x true⟩ : DefaultLossClaim Bool)

/-- The claim makes one payment, at the actual default date, after taking the positive
part of the exposure read at that date. -/
theorem valueOfDefaultLoss_eq_integral (D V : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (T : ℝ≥0) (LGD : ℝ) :
    valueOfDefaultLoss Q D V τ T LGD =
      LGD * ∫ ω, {v | τ v ≤ T}.indicator (fun v ↦ D (τ v) v * max (V (τ v) v) 0) ω ∂Q := by
  rw [valueOfDefaultLoss, HasCashflows.value, HasCashflows.valueOf, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  let c : DefaultLossClaim Bool := ⟨T, LGD, fun x ↦ x false, fun _ x ↦ x true⟩
  let s : Scenario Bool :=
    fun i t ↦ if i then V t ω else defaultIndicator (fun v ↦ (τ v : ℝ)) () t ω
  have hs : c.signalPath s = scenarioAt (defaultIndicator (fun v ↦ (τ v : ℝ))) ω := rfl
  have ht : (c.signalPath s).hitTime () (Ici 1) = (τ ω : WithTop ℝ≥0) := by
    rw [hs, hitTime_defaultIndicator, Real.toNNReal_coe]
  have hhit : 1 ≤ c.signalPath s () (τ ω) := by
    rw [hs]
    simp [scenarioAt, defaultIndicator]
  change HasCashflows.pathPV (fun t ↦ D t ω) s c = _
  rw [c.pathPV_of_hit _ s ht hhit]
  by_cases hτ : τ ω ≤ T <;> simp [c, s, indicator, hτ, mul_left_comm]

/-- A default-loss value is monotone: if every default counted by `σ` is counted by `τ` at the
same time, and the exposure read at that time is no larger, the value is no larger. Only the
larger discounted loss needs to be integrable. -/
theorem valueOfDefaultLoss_mono {D V W : ℝ≥0 → Ω → ℝ} {σ τ : Ω → ℝ≥0} {T : ℝ≥0} {LGD : ℝ}
    (hD : ∀ t ω, 0 ≤ D t ω) (hLGD : 0 ≤ LGD)
    (hτ : ∀ᵐ ω ∂Q, σ ω ≤ T → τ ω = σ ω)
    (hV : ∀ᵐ ω ∂Q, σ ω ≤ T → V (σ ω) ω ≤ W (σ ω) ω)
    (hint : Integrable
      ({v | τ v ≤ T}.indicator fun v ↦ D (τ v) v * max (W (τ v) v) 0) Q) :
    valueOfDefaultLoss Q D V σ T LGD ≤ valueOfDefaultLoss Q D W τ T LGD := by
  have hnonneg (U : ℝ≥0 → Ω → ℝ) (θ : Ω → ℝ≥0) (ω : Ω) :
      0 ≤ {v | θ v ≤ T}.indicator (fun v ↦ D (θ v) v * max (U (θ v) v) 0) ω :=
    indicator_nonneg (fun v _ ↦ mul_nonneg (hD _ v) (le_max_right _ _)) ω
  rw [valueOfDefaultLoss_eq_integral, valueOfDefaultLoss_eq_integral]
  refine mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (.of_forall (hnonneg V σ)) hint ?_) hLGD
  filter_upwards [hτ, hV] with ω hω hle
  by_cases h : σ ω ≤ T
  · have h' : τ ω ≤ T := (hω h).symm ▸ h
    rw [indicator_of_mem (show ω ∈ {v | σ v ≤ T} from h),
      indicator_of_mem (show ω ∈ {v | τ v ≤ T} from h'), hω h]
    exact mul_le_mul_of_nonneg_left (max_le_max (hle h) le_rfl) (hD _ ω)
  · rw [indicator_of_notMem (show ω ∉ {v | σ v ≤ T} from h)]
    exact hnonneg W τ ω

/-- With all defaults by maturity on the finite grid, discounting and exposure are evaluated
on each exact date event. Integrability is required only for the datewise deflated positive
exposures. -/
theorem valueOfDefaultLoss_eq_grid {D V : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}
    {T : ℝ≥0} (LGD : ℝ) (grid : Finset ℝ≥0) (hτ : Measurable τ)
    (hT : ∀ t ∈ grid, t ≤ T) (hgrid : ∀ᵐ ω ∂Q, τ ω ≤ T → τ ω ∈ grid)
    (hint : ∀ t ∈ grid, Integrable (fun ω ↦ D t ω * max (V t ω) 0) Q) :
    valueOfDefaultLoss Q D V τ T LGD =
      LGD * ∑ t ∈ grid, ∫ ω in {v | τ v = t}, D t ω * max (V t ω) 0 ∂Q := by
  classical
  rw [valueOfDefaultLoss_eq_integral]
  congr 1
  have hm (t : ℝ≥0) : MeasurableSet {ω | τ ω = t} := measurableSet_eq_fun hτ measurable_const
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum grid fun t ht ↦ (hint t ht).indicator (hm t)]
  refine integral_congr_ae ?_
  filter_upwards [hgrid] with ω hω
  by_cases hd : τ ω ≤ T
  · rw [indicator_of_mem hd, Finset.sum_eq_single (τ ω)]
    · rw [indicator_of_mem (show ω ∈ {v | τ v = τ ω} from rfl)]
    · intro t _ ht
      exact indicator_of_notMem (Ne.symm ht) _
    · exact fun ht ↦ (ht (hω hd)).elim
  · rw [indicator_of_notMem hd, Finset.sum_eq_zero]
    intro t ht
    exact indicator_of_notMem (fun he : τ ω = t ↦ hd (he ▸ hT t ht)) _

/-- The dependence correction to the marginal estimate is the sum of covariances of
discounted positive exposure with the indicators of default on the respective dates.
Square integrability allows the centered-covariance identity under the pricing law. -/
theorem valueOfDefaultLoss_eq_grid_add_covariance [IsProbabilityMeasure Q]
    {D V : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {T : ℝ≥0} (LGD : ℝ)
    (grid : Finset ℝ≥0) (hτ : Measurable τ)
    (hT : ∀ t ∈ grid, t ≤ T) (hgrid : ∀ᵐ ω ∂Q, τ ω ≤ T → τ ω ∈ grid)
    (hL : ∀ t ∈ grid, MemLp (fun ω ↦ D t ω * max (V t ω) 0) 2 Q) :
    valueOfDefaultLoss Q D V τ T LGD = LGD * ∑ t ∈ grid,
      ((∫ ω, D t ω * max (V t ω) 0 ∂Q) * Q.real {ω | τ ω = t} +
        cov[fun ω ↦ D t ω * max (V t ω) 0, {ω | τ ω = t}.indicator 1; Q]) := by
  rw [valueOfDefaultLoss_eq_grid LGD grid hτ hT hgrid
    (fun t ht ↦ (hL t ht).integrable one_le_two)]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  let A : Set Ω := {ω | τ ω = t}
  let L : Ω → ℝ := fun ω ↦ D t ω * max (V t ω) 0
  have hm : MeasurableSet A := measurableSet_eq_fun hτ measurable_const
  change (∫ ω in A, L ω ∂Q) =
    (∫ ω, L ω ∂Q) * Q.real A + cov[L, A.indicator 1; Q]
  have hprod : L * A.indicator 1 = A.indicator L := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [Pi.mul_apply, indicator, hω]
  rw [covariance_eq_sub (show MemLp L 2 Q from hL t ht) (memLp_indicator_one hm),
    hprod, integral_indicator hm, integral_indicator_one hm]
  ring

/-- For a single accrual period starting at zero, when any default by maturity occurs on
its last date, the marginal estimate is the name's CDS par spread times its risky annuity
times expected exposure. The covariance corrects that estimate. A nonzero risky annuity
is needed for a par spread, and deterministic discounting is needed for this calibration. -/
theorem valueOfDefaultLoss_eq_cdsParSpread_add_covariance [IsProbabilityMeasure Q]
    {D : ℝ≥0 → ℝ} {V : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {T : ℝ≥0} {S : ℝ → ℝ}
    (dates : ℕ → ℝ≥0) (hzero : dates 0 = 0) (hlast : dates 1 = T) (hT : 0 < T)
    (R : ℝ) (hτ : Measurable τ) (hgrid : ∀ᵐ ω ∂Q, τ ω ≤ T → τ ω = T)
    (hS : ∀ u : ℝ≥0, Q.real {ω | (τ ω : ℝ) ≤ u} = 1 - S u)
    (hA : cdsAnnuityGrid D S dates 1 ≠ 0)
    (hL : MemLp (fun ω ↦ D T * max (V T ω) 0) 2 Q) :
    valueOfDefaultLoss Q (fun t _ ↦ D t) V τ T (1 - R) =
      (cdsParSpreadGrid D S dates R 1 * cdsAnnuityGrid D S dates 1) *
        expectedExposure (fun s ↦ V s.toNNReal) Q T +
      (1 - R) * cov[fun ω ↦ D T * max (V T ω) 0, {ω | τ ω = T}.indicator 1; Q] := by
  have hz : {ω | (τ ω : ℝ) ≤ (0 : ℝ≥0)} =ᵐ[Q] (∅ : Set Ω) := by
    filter_upwards [hgrid] with ω hω
    change ((τ ω : ℝ) ≤ ((0 : ℝ≥0) : ℝ)) ↔ False
    refine iff_false_intro fun h ↦ ?_
    have hp : τ ω ≤ 0 := NNReal.coe_le_coe.mp h
    rw [hω (hp.trans hT.le)] at hp
    exact hT.not_ge hp
  have hS0 : S 0 = 1 := by
    have h := hS 0
    rw [measureReal_congr hz, measureReal_empty] at h
    simp only [NNReal.coe_zero] at h
    linarith
  have hdate : {ω | (τ ω : ℝ) ≤ T} =ᵐ[Q] {ω | τ ω = T} := by
    filter_upwards [hgrid] with ω hω
    exact ⟨fun h ↦ hω (NNReal.coe_le_coe.mp h),
      fun (h : τ ω = T) ↦ NNReal.coe_le_coe.mpr h.le⟩
  have hp := (measureReal_congr hdate).symm.trans (hS T)
  have hspread : cdsParSpreadGrid D S dates R 1 * cdsAnnuityGrid D S dates 1 =
      (1 - R) * D T * Q.real {ω | τ ω = T} := by
    rw [cdsParSpreadGrid, div_mul_cancel₀ _ hA, cdsLossesGrid, Finset.sum_range_one]
    simp only [zero_add, hzero, hlast, NNReal.coe_zero, hS0, hp]
    ring
  have hgrid' : ∀ᵐ ω ∂Q, τ ω ≤ T → τ ω ∈ ({T} : Finset ℝ≥0) :=
    hgrid.mono fun _ hω h ↦ Finset.mem_singleton.mpr (hω h)
  rw [valueOfDefaultLoss_eq_grid_add_covariance (1 - R) {T} hτ
    (fun t ht ↦ (Finset.mem_singleton.mp ht).le) hgrid'
    (fun t ht ↦ (Finset.mem_singleton.mp ht).symm ▸ hL), Finset.sum_singleton, integral_const_mul,
    hspread]
  simp only [expectedExposure, Real.toNNReal_coe]
  ring

section Product

variable {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {ν : Measure Ω₁} {μ : Measure Ω₂}

/-- With the deterministic deflator and separate factors used by `cva`, the joint-law
valuation is exactly the existing CVA. Both claim interpreters clip negative dates to zero. -/
theorem valueOfDefaultLoss_prod (D : ℝ → ℝ) (V : ℝ → Ω₁ → ℝ) (τ : Ω₂ → ℝ)
    (T : ℝ≥0) (LGD : ℝ) :
    valueOfDefaultLoss (ν.prod μ) (fun t _ ↦ D t) (fun t p ↦ V t p.1)
      (fun p ↦ (τ p.2).toNNReal) T LGD = cva LGD D V τ T ν μ := by
  unfold valueOfDefaultLoss cva
  congr 1
  funext i t p
  cases i
  · by_cases h : τ p.2 ≤ (t : ℝ) <;> simp [defaultIndicator, h]
  · rfl

/-- Reversing the sign of exposure and using the bank's default factor recovers the
existing independent DVA. -/
theorem valueOfDefaultLoss_neg_prod (D : ℝ → ℝ) (V : ℝ → Ω₁ → ℝ) (τBank : Ω₂ → ℝ)
    (T : ℝ≥0) (LGD : ℝ) :
    valueOfDefaultLoss (ν.prod μ) (fun t _ ↦ D t) (fun t p ↦ -V t p.1)
      (fun p ↦ (τBank p.2).toNNReal) T LGD = dva LGD D V τBank T ν μ :=
  valueOfDefaultLoss_prod D (fun t ω ↦ -V t ω) τBank T LGD

/-- Under the existing independent continuous-hazard hypotheses, the joint-loss claim
prices by integrating expected exposure against the default density. -/
theorem valueOfDefaultLoss_prod_eq_density [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    {τ : Ω₂ → ℝ} (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → μ {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (survivalFromIntensity h a))
    {D : ℝ → ℝ} (hD : Measurable D) {V : ℝ → Ω₁ → ℝ}
    (hV : Measurable (Function.uncurry V)) (T : ℝ≥0) (LGD : ℝ)
    (hint : Integrable
      (fun p : Ω₁ × Ω₂ ↦ (Iic (T : ℝ)).indicator D (τ p.2) * max (V (τ p.2) p.1) 0)
      (ν.prod μ)) :
    valueOfDefaultLoss (ν.prod μ) (fun t _ ↦ D t) (fun t p ↦ V t p.1)
      (fun p ↦ (τ p.2).toNNReal) T LGD =
      LGD * ∫ s in (0 : ℝ)..(T : ℝ), D s * expectedExposure V ν s *
        DefaultDensity.defaultDensity h s := by
  rw [valueOfDefaultLoss_prod, cva_eq_integral _ _ _ _ _
    (DefaultDensity.ae_nonneg_of_cdf_zero (hcdf 0 le_rfl)),
    integral_exposure_eq hh hnn hτ hcdf hD hV T.coe_nonneg hint]

end Product

end MathFinLib.CVA
