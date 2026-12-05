/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Integration

/-!
# Independence survives null sets and pointwise limits

Two facts that let independence from a raw past pass to an enlarged past. Adding the
`μ`-null sets to a σ-algebra changes no probability, so independence from `𝒢` is independence
from `𝒢` together with the null sets. And a pointwise limit of real random variables, each
independent of `𝒢`, is independent of `𝒢`: the integrals of bounded continuous functions pass
to the limit, and they determine a finite measure.

Together they show that a Brownian increment is independent of the null-augmented, right
continuous past (`MathFin.BlackScholes.AmericanPut.Stopping.brownian_usual_filtered`): the
increment after `s + ε` is independent of the augmented past at `s + ε`, and the paths are
continuous as `ε ↓ 0`.

## Main results

* `MathFin.indep_sup_nullsAlg`: independence from `m₂` is independence from `m₂` together with
  the `μ`-null measurable sets.
* `MathFin.indep_comap_of_tendsto`: a pointwise limit of real random variables independent of
  `G` is independent of `G`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.7 (augmentation of the filtration)

## Tags

independence, null sets, augmented filtration, pointwise limit, MSC 60G51
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-- Independence from `m₂` is independence from `m₂` together with the `μ`-null sets. -/
theorem indep_sup_nullsAlg {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (h : Indep m₁ m₂ μ) :
    Indep m₁ (m₂ ⊔ ItoLocalMartingale.nullsAlg m0 μ) μ := by
  rw [Indep_iff] at h ⊢
  intro t₁ t₂ h₁ h₂
  obtain ⟨t, ht, hst⟩ := ItoLocalMartingale.exists_ae_eq_of_sup_nulls (m₁ := m₂) h₂
  rw [measure_congr (ae_eq_set_inter (rfl : t₁ = t₁).eventuallyEqSet hst), measure_congr hst]
  exact h t₁ t h₁ ht

/-- **Independence passes to pointwise limits.** If real random variables `Y n` converge
pointwise to `Y'` and each is independent of a sub-σ-algebra `G`, so is `Y'`. -/
theorem indep_comap_of_tendsto {Ω : Type*} {G : MeasurableSpace Ω} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {Y' : Ω → ℝ}
    (hG : G ≤ m0) (hY : ∀ n, Measurable (Y n)) (hY' : Measurable Y')
    (hlim : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y' ω)))
    (hind : ∀ n, Indep (MeasurableSpace.comap (Y n) inferInstance) G μ) :
    Indep (MeasurableSpace.comap Y' inferInstance) G μ := by
  rw [Indep_iff]
  rintro _ A ⟨B, hB, rfl⟩ (hA : MeasurableSet[G] A)
  have hA0 : MeasurableSet[m0] A := hG _ hA
  have hint (f : ℝ →ᵇ ℝ) : ∫ ω in A, f (Y' ω) ∂μ = (μ A).toReal * ∫ ω, f (Y' ω) ∂μ := by
    have hn (n : ℕ) : ∫ ω in A, f (Y n ω) ∂μ = (μ A).toReal * ∫ ω, f (Y n ω) ∂μ := by
      have h1 : IndepFun (Y n) (A.indicator fun _ ↦ (1 : ℝ)) μ := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_right (hind n)
          ((measurable_const.indicator hA : Measurable[G] _).comap_le)
      have h2 := (h1.comp f.continuous.measurable measurable_id).integral_mul_eq_mul_integral
        (f.continuous.measurable.comp (hY n)).aestronglyMeasurable
        (measurable_const.indicator hA0).aestronglyMeasurable
      have e : ((f ∘ Y n) * (id ∘ A.indicator fun _ ↦ (1 : ℝ))) =
          A.indicator (fun ω ↦ f (Y n ω)) := by
        funext ω; by_cases h : ω ∈ A <;> simp [h]
      simp only [e, integral_indicator hA0] at h2
      simpa [integral_indicator_const _ hA0, Measure.real, mul_comm] using h2
    have hd (ν : Measure Ω) [IsFiniteMeasure ν] : Tendsto (fun n ↦ ∫ ω, f (Y n ω) ∂ν) atTop
        (𝓝 (∫ ω, f (Y' ω) ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp (hY n)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
        (Eventually.of_forall fun ω ↦ f.continuous.continuousAt.tendsto.comp (hlim ω))
    exact tendsto_nhds_unique (hd (μ.restrict A)) (by simpa only [hn] using (hd μ).const_mul _)
  have key : (μ.restrict A).map Y' = μ A • μ.map Y' := by
    have : IsFiniteMeasure (μ A • μ.map Y') := Measure.smul_finite _ (measure_ne_top _ _)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map hY'.aemeasurable f.continuous.aestronglyMeasurable,
      integral_smul_measure, integral_map hY'.aemeasurable f.continuous.aestronglyMeasurable,
      smul_eq_mul]
    exact hint f
  have := congrArg (· B) key
  simpa [Measure.map_apply hY' hB, Measure.restrict_apply (hY' hB), mul_comm] using this

end MathFin
