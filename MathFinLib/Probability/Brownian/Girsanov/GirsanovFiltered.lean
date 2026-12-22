/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov

/-! # Girsanov's theorem for the filtration: bounded market price of risk

A bounded predictable `θ` satisfies Novikov's condition, so the theorems of `NovikovGirsanov`
apply with the class `processToLpPredictable θ`. Their density is almost surely the bounded density
`ZTpred` and their process is `BthetaPred`: under `Q = Z_T·μ` the drift-corrected process is a
Brownian motion for the natural filtration of `B`, on the whole time axis, with continuous paths
when `B` has them.

The measure `Q` depends on `T`, and the statement is for that fixed `Q` with `B^θ` on all of `ℝ≥0`
(after `T` the process continues as `B` plus the frozen drift).

## Main results

* `MathFinLib.isExpQMartingale_BthetaPredictable_all`: `IsExpQMartingale Q 𝓕 B^θ T'` for every `T'`.
* `MathFinLib.Btheta_isFilteredPreBrownian_predictable_of_bdd`: for bounded predictable `θ`,
  `B^θ` is an `𝓕`-pre-Brownian motion under `Q`.
* `MathFinLib.Btheta_isBrownianReal_predictable_of_bdd`: if `B` has a.s. continuous paths, `B^θ`
  is a Brownian motion (`IsBrownianReal`) under `Q`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.8
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.5.1

## Tags

Girsanov theorem, filtered Brownian motion, Novikov condition, exponential martingale,
independent increments, continuous paths, MSC 60H05, MSC 60J65, MSC 60G44
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open scoped NNReal ENNReal
open ItoIntegralL2 ItoIntegralCLM ItoIsometryAdapted ItoIntegralBrownian
open ItoIntegralRiemannBridge SimpleDoleansMoments ItoIntegralProcessContinuousModification

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)

omit hB in
/-- A bounded `θ` satisfies Novikov's condition. -/
lemma lintegral_exp_sq_ne_top_of_bdd {θ : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤ := by
  have hfin : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hle (ω : Ω) : ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure
      ≤ ∫ _ in Set.Ioc (0 : ℝ≥0) T, C ^ 2 ∂timeMeasure := by
    refine integral_mono_of_nonneg (ae_of_all _ fun s ↦ sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun s ↦ ?_)
    exact sq_le_sq' (abs_le.1 (hbdd s ω)).1 (abs_le.1 (hbdd s ω)).2
  refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ _ in Set.Ioc (0 : ℝ≥0) T, C ^ 2 ∂timeMeasure)) ∂μ) ?_ (lintegral_mono fun ω ↦ ?_)
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_ne_top
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hle ω) (by norm_num)))

include hB in
/-- **The bounded Girsanov measure is the Novikov measure.** -/
lemma withDensity_ZTpred_eq (hBmeas : ∀ t, Measurable (B t)) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) {C : ℝ}
    (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) :
    (μ.withDensity fun ω ↦ ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω))
      = μ.withDensity fun ω ↦ ENNReal.ofReal (contDoleansExp
        (⇑(itoIntegralCLM hB T hBmeas (processToLpPredictable (μ := μ) T hBmeas hpred hbdd)))
        θ T ω) :=
  withDensity_congr_ae ((ZTpred_ae_eq_contDoleansExp_itoIntPred hB T hBmeas hpred hbdd).mono
    fun _ h ↦ congrArg ENNReal.ofReal h)

include hB in
/-- **The exponential martingale step past the horizon** for the bounded density
(`setIntegral_expDrift_tail`). -/
theorem setIntegral_expBthetaPred_tail (hBmeas : ∀ t, Measurable (B t)) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) {C : ℝ}
    (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) (a : ℝ) {s t : ℝ≥0} (hTs : T ≤ s) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[natFiltration hBmeas s] A) :
    ∫ ω in A, Real.exp (a * BthetaPred (μ := μ) T hBmeas hpred hbdd t ω - a ^ 2 * (t : ℝ) / 2)
        ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω))
      = ∫ ω in A, Real.exp (a * BthetaPred (μ := μ) T hBmeas hpred hbdd s ω
          - a ^ 2 * (s : ℝ) / 2)
        ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω)) :=
  setIntegral_expDrift_tail hB hBmeas T _
    (aestronglyMeasurable_ZTpred hB hBmeas hpred hbdd T)
    (fun _ ↦ (contDoleansExp_pos _ _ _ _).le) a hTs hst hA

include hB in
/-- **The exponential-martingale data for `B^θ` under `Q = Z_T·μ` at every horizon**
(`isExpQMartingale_of_novikov_all`). -/
theorem isExpQMartingale_BthetaPredictable_all (hBmeas : ∀ t, Measurable (B t))
    {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) {C : ℝ}
    (hbdd : ∀ t ω, |θ t ω| ≤ C) (T T' : ℝ≥0) :
    IsExpQMartingale (μ.withDensity fun ω ↦ ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω))
      (natFiltration hBmeas) (BthetaPred (μ := μ) T hBmeas hpred hbdd) T' := by
  rw [withDensity_ZTpred_eq hB hBmeas hpred hbdd T]
  exact isExpQMartingale_of_novikov_all hB hBmeas T hpred _
    (processToLpPredictable_coeFn (μ := μ) T hBmeas hpred hbdd)
    (lintegral_exp_sq_ne_top_of_bdd hbdd T) T'

include hB in
/-- **Girsanov's theorem for the filtration (bounded predictable `θ`).** For a bounded predictable
market price of risk `θ`, under `Q = μ.withDensity(Z_T)` with
`Z_T = exp(−∫₀ᵀθdB − ½∫₀ᵀθ²ds)`, the drift-corrected process `B^θ_u = B_u + driftContinuousMod θ̂ u`
is an `𝓕`-pre-Brownian motion for the natural filtration `𝓕` of `B`: adapted, starting at `0`,
with `N(0, t−s)` increments, and with every increment `B^θ_t − B^θ_s` independent of `𝓕_s`, on all
of `ℝ≥0` (past `T` it continues as `B` plus the frozen drift). It is the bounded case of
`isFilteredPreBrownian_of_novikov`. Path continuity is
`Btheta_isBrownianReal_predictable_of_bdd`. -/
theorem Btheta_isFilteredPreBrownian_predictable_of_bdd (hBmeas : ∀ t, Measurable (B t))
    {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) {C : ℝ}
    (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) :
    IsFilteredPreBrownian (BthetaPred (μ := μ) T hBmeas hpred hbdd) (natFiltration hBmeas)
      (μ.withDensity fun ω ↦ ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω)) := by
  rw [withDensity_ZTpred_eq hB hBmeas hpred hbdd T]
  exact isFilteredPreBrownian_of_novikov hB hBmeas T hpred _
    (processToLpPredictable_coeFn (μ := μ) T hBmeas hpred hbdd)
    (lintegral_exp_sq_ne_top_of_bdd hbdd T)

include hB in
/-- **Girsanov's theorem with continuous paths (bounded predictable `θ`).** If `B` has almost surely
continuous paths (so is a Brownian motion), then under `Q = μ.withDensity(Z_T)` the drift-corrected
process `B^θ` is a Brownian motion (`IsBrownianReal`): the bounded case of
`isBrownianReal_of_novikov`. -/
theorem Btheta_isBrownianReal_predictable_of_bdd (hBmeas : ∀ t, Measurable (B t))
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ B t ω) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) {C : ℝ}
    (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) :
    IsBrownianReal (BthetaPred (μ := μ) T hBmeas hpred hbdd)
      (μ.withDensity fun ω ↦ ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω)) := by
  rw [withDensity_ZTpred_eq hB hBmeas hpred hbdd T]
  exact isBrownianReal_of_novikov hB hBmeas hcont T hpred _
    (processToLpPredictable_coeFn (μ := μ) T hBmeas hpred hbdd)
    (lintegral_exp_sq_ne_top_of_bdd hbdd T)

end MathFinLib
