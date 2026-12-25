/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral

/-!
# Processes with finite mean energy

The mean energy of a real process `σ` on `(0, T]` is `E ∫₀ᵀ σ_s² ds`, written here with lower
integrals so that it always has a value in `[0, ∞]`. This file shows that finite mean energy is
stable under sums and products with bounded weights, and that a process with finite
mean energy is an element of `L²` of time and probability. `IsSquareIntegrableDrift` collects the
conditions under which a process can be the drift of an Itô process with second moments.

## Main definitions

* `IsSquareIntegrableDrift`: jointly measurable, adapted, integrable on bounded time intervals for
  every outcome, and of finite mean energy.

## Main results

* `energy_const_mul_lt_top`, `energy_add_lt_top`, `energy_bdd_mul_lt_top`: the processes of finite
  mean energy.
* `memLp_prod_of_energy_lt_top`: the process is in `L²` of the product measure.
* `memLp_trimMeasureT_of_energy_lt_top`: a predictable process is in `L²` of the predictable
  `σ`-algebra, the space on which the Itô integral is an isometry.
* `memLp_trimMeasureT_of_integral_sq_le`: so is a predictable process with bounded second moments.
* `IsSquareIntegrableDrift.add`, `.neg`, `.sub`, `.bdd_mul`: operations on drifts.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

Itô integral, square integrable process, predictable process, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal

namespace MathFinLib.FilteredIto.LocalIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {σ ψ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### Operations -/

/-- A multiple of an integrand of finite mean energy has finite mean energy. -/
theorem energy_const_mul_lt_top (a : ℝ)
    (hσ : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (σ s ω ^ 2) ∂timeMeasure ∂μ < ∞) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((a * σ s ω) ^ 2) ∂timeMeasure ∂μ < ∞ := by
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg a),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hσ

/-- The product with a bounded weight has finite mean energy. -/
theorem energy_bdd_mul_lt_top {v : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC : ∀ s ω, |v s ω| ≤ C)
    (hσ : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (σ s ω ^ 2) ∂timeMeasure ∂μ < ∞) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((v s ω * σ s ω) ^ 2) ∂timeMeasure ∂μ < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
    ENNReal.ofReal_le_ofReal ?_) (energy_const_mul_lt_top C hσ)
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hC s ω).trans (le_abs_self C))) (sq_nonneg _)

/-- The sum of two integrands of finite mean energy has finite mean energy. -/
theorem energy_add_lt_top (hσm : Measurable fun p : ℝ≥0 × Ω ↦ σ p.1 p.2)
    (hσ : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (σ s ω ^ 2) ∂timeMeasure ∂μ < ∞)
    (hψ : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (ψ s ω ^ 2) ∂timeMeasure ∂μ < ∞) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((σ s ω + ψ s ω) ^ 2) ∂timeMeasure ∂μ < ∞ := by
  have hm : Measurable fun p : Ω × ℝ≥0 ↦ ENNReal.ofReal ((√2 * σ p.2 p.1) ^ 2) :=
    (((hσm.comp measurable_swap).const_mul √2).pow_const 2).ennreal_ofReal
  have h2 (x : ℝ) : (√2 * x) ^ 2 = 2 * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  refine lt_of_le_of_lt (b := ∫⁻ ω, ((∫⁻ s in Ioc 0 T, ENNReal.ofReal ((√2 * σ s ω) ^ 2)
    ∂timeMeasure) + ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((√2 * ψ s ω) ^ 2) ∂timeMeasure) ∂μ) ?_ ?_
  · refine lintegral_mono fun ω ↦ ?_
    have hmω : Measurable fun s ↦ ENNReal.ofReal ((√2 * σ s ω) ^ 2) :=
      hm.comp measurable_prodMk_left
    rw [← lintegral_add_left hmω]
    refine lintegral_mono fun s ↦ ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h2, h2]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (σ s ω - ψ s ω)])
  · rw [lintegral_add_left hm.lintegral_prod_right']
    exact ENNReal.add_lt_top.mpr ⟨energy_const_mul_lt_top _ hσ, energy_const_mul_lt_top _ hψ⟩

/-! ### Square integrability in time and probability -/

/-- A jointly measurable process of finite mean energy is in `L²` of time and probability. -/
lemma memLp_prod_of_energy_lt_top [IsProbabilityMeasure μ]
    (hσm : StronglyMeasurable (Function.uncurry σ))
    (hσ : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (σ s ω ^ 2) ∂timeMeasure ∂μ < ∞) :
    MemLp (Function.uncurry σ) 2 ((timeMeasureT T).prod μ) := by
  refine (memLp_two_iff_integrable_sq hσm.aestronglyMeasurable).mpr
    ⟨(hσm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ sq_nonneg _),
    lintegral_prod_symm' _ (hσm.measurable.pow_const 2).ennreal_ofReal]
  exact hσ

/-- A predictable process of finite mean energy is in `L²` of the predictable `σ`-algebra. -/
lemma memLp_trimMeasureT_of_energy_lt_top [IsProbabilityMeasure μ]
    (hσp : IsStronglyPredictable ℱ σ)
    (hσ : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (σ s ω ^ 2) ∂timeMeasure ∂μ < ∞) :
    MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ) := by
  refine memLp_iff.mpr ?_
  rw [trimMeasureT, eLpNorm_trim ℱ.predictable_le_prod hσp]
  exact (memLp_prod_of_energy_lt_top (hσp.mono ℱ.predictable_le_prod) hσ).eLpNorm_lt_top

/-- A predictable process whose second moments on `(0, T]` are bounded by one constant is in `L²`
of the predictable `σ`-algebra. -/
lemma memLp_trimMeasureT_of_integral_sq_le [IsProbabilityMeasure μ]
    (hσp : IsStronglyPredictable ℱ σ) {C : ℝ}
    (hC : ∀ s ∈ Ioc 0 T, Integrable (fun ω ↦ σ s ω ^ 2) μ ∧ ∫ ω, σ s ω ^ 2 ∂μ ≤ C) :
    MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ) := by
  refine memLp_trimMeasureT_of_energy_lt_top hσp ?_
  have hm : Measurable (Function.uncurry σ) := (hσp.mono ℱ.predictable_le_prod).measurable
  rw [lintegral_lintegral_swap
    ((hm.comp measurable_swap).pow_const 2).ennreal_ofReal.aemeasurable]
  refine (setLIntegral_mono measurable_const fun s hs ↦
    (ofReal_integral_eq_lintegral_ofReal (hC s hs).1 (ae_of_all _ fun _ ↦ sq_nonneg
        _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hC s hs).2)).trans_lt ?_
  rw [setLIntegral_const, timeMeasure_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-! ### Drifts -/

/-- A real process that can be the drift of an Itô process on `[0, T]` with second moments: jointly
measurable, adapted, integrable on bounded time intervals for every outcome, and of finite mean
energy on `(0, T]`. -/
structure IsSquareIntegrableDrift (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (α : ℝ≥0 → Ω → ℝ) : Prop where
  measurable : Measurable fun p : ℝ≥0 × Ω ↦ α p.1 p.2
  adapted : ∀ s, Measurable[ℱ s] (α s)
  integrableOn : ∀ ω t, IntegrableOn (fun s ↦ α s ω) (Ioc 0 t) timeMeasure
  lintegral_sq_lt_top : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (α s ω ^ 2) ∂timeMeasure ∂P < ∞

namespace IsSquareIntegrableDrift

variable {P : Measure Ω} {α β v : ℝ≥0 → Ω → ℝ}

/-- The sum of two drifts is a drift. -/
lemma add (hα : IsSquareIntegrableDrift ℱ P T α) (hβ : IsSquareIntegrableDrift ℱ P T β) :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ α s ω + β s ω where
  measurable := hα.measurable.add hβ.measurable
  adapted s := (hα.adapted s).add (hβ.adapted s)
  integrableOn ω t := (hα.integrableOn ω t).add (hβ.integrableOn ω t)
  lintegral_sq_lt_top :=
    energy_add_lt_top hα.measurable hα.lintegral_sq_lt_top hβ.lintegral_sq_lt_top

/-- The negative of a drift is a drift. -/
lemma neg (hα : IsSquareIntegrableDrift ℱ P T α) :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ -α s ω where
  measurable := hα.measurable.neg
  adapted s := (hα.adapted s).neg
  integrableOn ω t := (hα.integrableOn ω t).neg
  lintegral_sq_lt_top := by simpa only [neg_sq] using hα.lintegral_sq_lt_top

/-- The difference of two drifts is a drift. -/
lemma sub (hα : IsSquareIntegrableDrift ℱ P T α) (hβ : IsSquareIntegrableDrift ℱ P T β) :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ α s ω - β s ω := by
  simpa only [sub_eq_add_neg] using hα.add hβ.neg

/-- The product of a drift with a bounded adapted weight is a drift. -/
lemma bdd_mul (hα : IsSquareIntegrableDrift ℱ P T α)
    (hv : Measurable fun p : ℝ≥0 × Ω ↦ v p.1 p.2) (hva : ∀ s, Measurable[ℱ s] (v s)) {C : ℝ}
    (hC : ∀ s ω, |v s ω| ≤ C) : IsSquareIntegrableDrift ℱ P T fun s ω ↦ v s ω * α s ω where
  measurable := hv.mul hα.measurable
  adapted s := (hva s).mul (hα.adapted s)
  integrableOn ω t := (hα.integrableOn ω t).bdd_mul (c := C)
    (hv.comp measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ fun s ↦ hC s ω)
  lintegral_sq_lt_top := energy_bdd_mul_lt_top hC hα.lintegral_sq_lt_top

end IsSquareIntegrableDrift

end MathFinLib.FilteredIto.LocalIto
