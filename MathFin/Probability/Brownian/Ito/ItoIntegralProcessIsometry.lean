/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.IntegralBase
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessGeneral
public import MathFin.Probability.Analysis.LpIndicator
public import Mathlib.Probability.CondVar
public import MathFin.Probability.Brownian.Ito.Filtered.CommonLift
public import MathFin.Probability.Brownian.Ito.Filtered.CommonProcessIsometry
public import MathFin.Probability.Brownian.Ito.Filtered.CommonProcessMartingale

/-! # The time-indexed Itô isometry for the general Itô integral (B1b)

B1b built the general Itô integral `(φ●B)_t = ∫₀ᵗ φ dB` and proved it a continuous
L² martingale, with the contraction `‖(φ●B)_t‖ ≤ ‖φ‖` and the terminal isometry
`‖(φ●B)_T‖ = ‖φ‖`. This file proves the **explicit time-indexed Itô isometry**

`E[(φ●B)_t²] = ∫_{(0,t]×Ω} φ² d(trimMeasureT T)`  (= `∫₀ᵗ E[φ_s²] ds`),

the L²-energy law that B1b deferred. It is the natural-filtration reading of the filtered
isometry `FilteredIto.CommonProcessIsometry.itoProcessCLM_norm_sq`, through
`CommonLift.process_natural_eq`; the band additivity and the band energy of an increment follow.

## Main results

* `itoProcessCLM_norm_sq`: for `t ≤ T` and a predictable `φ ∈ L²([0,T])`,
  `E[(φ●B)_t²] = ∫_{(0,t]×Ω} φ² d(trimMeasureT T)`.
* `setIntegral_Ioc_prod_add`: the band integral of an integrable space-time function is additive
  over adjacent time bands.
* `clm_band_energy`: for `u ≤ v ≤ T`, `𝔼[((φ●B)_v − (φ●B)_u)²]` is the band energy
  `∫_{(u,v]×Ω} φ² d(trimMeasureT T)`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7

## Tags

time-indexed Itô isometry, Itô isometry, energy identity, stochastic integral, L² martingale,
MSC 60H05, MSC 60G44
-/

@[expose] public section

open MathFin.ItoIntegralL2 (natFiltration)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT)
open MathFin.FilteredIto.CommonLift (process_natural_eq)
namespace MathFin
namespace ItoIntegralProcessGeneral

open MeasureTheory ProbabilityTheory ItoIntegralL2 ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

include hB

/-- **The time-indexed Itô isometry (B1b, general integrand).** For `t ≤ T` and any predictable
`φ ∈ L²([0,T])`, `E[(φ●B)_t²] = ∫_{(0,t]×Ω} φ² d(predictable measure)` (`= ∫₀ᵗ E[φ_s²] ds`).
The natural-filtration reading of `FilteredIto.CommonProcessIsometry.itoProcessCLM_norm_sq`. -/
theorem itoProcessCLM_norm_sq {t T : ℝ≥0} (htT : t ≤ T) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ‖itoProcessCLM hB T t hBmeas φ‖ ^ 2
      = ∫ z in (Set.Ioc 0 t ×ˢ (Set.univ : Set Ω)), (φ z) ^ 2
          ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
  rw [← process_natural_eq hB hBmeas T t]
  exact FilteredIto.CommonProcessIsometry.itoProcessCLM_norm_sq (hB.isFilteredPreBrownian hBmeas)
    htT hBmeas φ

omit hB [IsProbabilityMeasure μ] in
/-- **The band integral is additive in the time band**: for an integrable space-time function the
integral over `(a,c] × Ω` of the predictable trim measure is the sum of the integrals over the
adjacent bands `(a,b] × Ω` and `(b,c] × Ω`. -/
theorem setIntegral_Ioc_prod_add {T : ℝ≥0} (hBmeas : ∀ t, Measurable (B t)) {F : ℝ≥0 × Ω → ℝ}
    (hF : Integrable F (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {a b c : ℝ≥0} (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∫ z in Set.Ioc a c ×ˢ (Set.univ : Set Ω), F z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas))
      = ∫ z in Set.Ioc a b ×ˢ (Set.univ : Set Ω), F z ∂(trimMeasureT (μ := μ) T
          (natFiltration hBmeas))
        + ∫ z in Set.Ioc b c ×ˢ (Set.univ : Set Ω), F z
            ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc, Set.union_prod]
  exact setIntegral_union (Set.Disjoint.set_prod_left (Set.Ioc_disjoint_Ioc_of_le le_rfl) _ _)
    (measurableSet_predictable_Ioc_prod b c MeasurableSet.univ) hF.integrableOn hF.integrableOn

/-- **The band-energy law of the Itô integral process**: the `L²` energy of the increment of
`(φ●B)` over a band `(u,v]`, `v ≤ T`, is the band energy of the integrand,

  `𝔼[((φ●B)_v − (φ●B)_u)²] = ∫_{(u,v]×Ω} φ² d(trimMeasureT T)`.

Pythagoras for the martingale `itoProcessCLM` (`(φ●B)_u` is the conditional expectation of
`(φ●B)_v`: `condVar_ae_eq_condExp_sq_sub_sq_condExp`), then the time-indexed isometry
`itoProcessCLM_norm_sq` at `v` and at `u` and the band additivity `setIntegral_Ioc_prod_add`. -/
theorem clm_band_energy (hBmeas : ∀ t, Measurable (B t)) {T : ℝ≥0}
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {u v : ℝ≥0} (huv : u ≤ v)
        (hvT : v ≤ T) :
    ∫ ω, ((itoProcessCLM hB T v hBmeas φ : Ω → ℝ) ω
        - (itoProcessCLM hB T u hBmeas φ : Ω → ℝ) ω) ^ 2 ∂μ
      = ∫ z in Set.Ioc u v ×ˢ (Set.univ : Set Ω), (φ z) ^ 2
          ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
  set A := itoProcessCLM hB T v hBmeas φ
  set b := itoProcessCLM hB T u hBmeas φ
  have hm := (natFiltration hBmeas).le u
  have hmart : μ[(A : Ω → ℝ) | natFiltration hBmeas u] =ᵐ[μ] (b : Ω → ℝ) :=
    itoIntegralProcessGen_isMartingale hB T hBmeas φ huv
  have hnrm (w : ℝ≥0) (hw : w ≤ T) : ∫ ω, (itoProcessCLM hB T w hBmeas φ : Ω → ℝ) ω ^ 2 ∂μ
      = ∫ z in Set.Ioc 0 w ×ˢ (Set.univ : Set Ω), (φ z) ^ 2
          ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
    (lp_two_norm_sq _).symm.trans (itoProcessCLM_norm_sq hB hw hBmeas φ)
  have hpyth : ∫ ω, ((A : Ω → ℝ) ω - μ[(A : Ω → ℝ) | natFiltration hBmeas u] ω) ^ 2 ∂μ
      = ∫ ω, (A : Ω → ℝ) ω ^ 2 ∂μ - ∫ ω, μ[(A : Ω → ℝ) | natFiltration hBmeas u] ω ^ 2 ∂μ := by
    have hA := Lp.memLp A
    have hsq : Integrable (μ[(A : Ω → ℝ) | natFiltration hBmeas u] ^ 2) μ :=
      (hA.condExp one_le_two).integrable_sq
    have h := integral_congr_ae (condVar_ae_eq_condExp_sq_sub_sq_condExp hm hA)
    rw [condVar, integral_condExp hm, integral_sub' integrable_condExp hsq,
      integral_condExp hm] at h
    exact h
  calc _ = ∫ ω, ((A : Ω → ℝ) ω - μ[(A : Ω → ℝ) | natFiltration hBmeas u] ω) ^ 2 ∂μ :=
        integral_congr_ae (by filter_upwards [hmart] with ω hω using by rw [hω])
    _ = ∫ ω, (A : Ω → ℝ) ω ^ 2 ∂μ - ∫ ω, (b : Ω → ℝ) ω ^ 2 ∂μ := by
        rw [hpyth, show ∫ ω, μ[(A : Ω → ℝ) | natFiltration hBmeas u] ω ^ 2 ∂μ
          = ∫ ω, (b : Ω → ℝ) ω ^ 2 ∂μ from
          integral_congr_ae (by filter_upwards [hmart] with ω hω using by rw [hω])]
    _ = _ := by
        rw [hnrm v hvT, hnrm u (huv.trans hvT),
          setIntegral_Ioc_prod_add hBmeas (Lp.memLp φ).integrable_sq zero_le huv]
        ring

end ItoIntegralProcessGeneral
end MathFin
