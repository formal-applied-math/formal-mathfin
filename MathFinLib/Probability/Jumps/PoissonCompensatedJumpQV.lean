/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.PoissonCompensatedMartingale

/-!
# The realized jump quadratic variation of the compensated-Poisson integral

For a marked simple integrand `V` with integrand function `H(ω, z) = ∑_b φ_b(ω) 𝟙_{box b}(z)`
(`embFun`), the **realized jump quadratic variation** of `∫ V dÑ` is the `N`-integral of `H²`,
`[∫ V dÑ] = ∫ H(ω, z)² dN(ω)(z)`; for the counting measure `N(ω)` it is the sum of the squared
jumps `∑_{jumps (τ, y)} H(ω, (τ, y))²`. Its mean is the isometry value `𝔼[(∫ V dÑ)²]` and the
predictable quadratic variation `⟨∫ V dÑ⟩ = ∫ H² dν̂` is its compensator: the difference
`[·] − ⟨·⟩` has mean zero.

The proof expands `H²` as a double sum over the box family, so that `∫ H² dN(ω)` is
`∑_{a,b} φ_a φ_b · N(box a ∩ box b)`; the intersection is again a box that starts after
`max(s_a, s_b)`, where the product `φ_a φ_b` is adapted, so each term has mean
`𝔼[φ_a φ_b] · ν̂(box a ∩ box b)` (independence of the future count from the past). That is the
pairing that the isometry sums.

## Main definitions

* `jumpQV`: the realized jump quadratic variation `ω ↦ ∫ H(ω, z)² dN(ω)(z)` of a marked simple
  integrand.

## Main results

* `jumpQV_ae_eq`: almost surely `jumpQV` is the double sum `∑_{a,b} φ_a φ_b · N(box a ∩ box b)`.
* `integral_jumpQV_eq_integral_sq`: `𝔼[[∫ V dÑ]] = 𝔼[(∫ V dÑ)²]`.
* `integral_jumpQV_eq_prod`: `𝔼[[∫ V dÑ]] = ∫ H² d(P ⊗ ν̂)`.
* `integral_jumpQV_sub_compensator`: `𝔼[[∫ V dÑ] − ∫ H(ω, ·)² dν̂] = 0`.

## References

* [Applebaum (2009)][Applebaum2009], Thm 4.2.3

## Tags

compensated Poisson integral, jump quadratic variation, realized variance, predictable
compensator, Lévy stochastic integral, MSC 60G51, MSC 60H05, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- The **realized jump quadratic variation** of the compensated integral of a marked simple
integrand: `ω ↦ ∫ H(ω, z)² dN(ω)(z)`, where `H(ω, ·) = ∑_b φ_b(ω) 𝟙_{box b}` is the integrand
(`embFun`). Along a path whose counting measure `N(ω)` has atoms at the jumps `(τ, y)` it is the sum
of the squared jumps `∑ H(ω, (τ, y))²`. -/
noncomputable def jumpQV (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) (ω : Ω) : ℝ :=
  ∫ z, (embFun N V (ω, z)) ^ 2 ∂(N.N ω)

omit [MeasurableSpace E] in
/-- The intersection of two boxes is a box. -/
lemma indexBox_inter (a b : ℝ × ℝ × Set E) :
    indexBox a ∩ indexBox b = Set.Ioc (a.1 ⊔ b.1) (a.2.1 ⊓ b.2.1) ×ˢ (a.2.2 ∩ b.2.2) := by
  unfold indexBox
  rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc]

/-- A product of two coefficients of a marked simple integrand is in `L²(P)`. -/
lemma IsLevySimple.memLp_mul {N : PoissonRandomMeasure P ν} {V : (ℝ × ℝ × Set E) →₀ (Ω → ℝ)}
    (hV : IsLevySimple N V) (a b : ℝ × ℝ × Set E) : MemLp (fun ω ↦ V a ω * V b ω) 2 P := by
  obtain ⟨C, hC0, hC⟩ := hV.bound_coe
  have hm : Measurable (fun ω ↦ V a ω * V b ω) :=
    ((hV.measurable_coe a).mono (N.pastFiltration.le a.1) le_rfl).mul
      ((hV.measurable_coe b).mono (N.pastFiltration.le b.1) le_rfl)
  exact (memLp_top_of_bound hm.aestronglyMeasurable (C * C) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC a ω) (hC b ω) (abs_nonneg _) hC0)).mono_exponent le_top

/-- **A past-adapted factor times a future count**: for `ψ` adapted at `s` and in `L²`, the product
`ψ · N((s,t] × A)` is integrable with mean `𝔼[ψ] · ν̂((s,t] × A)`. The count is
`Ñ + ν̂`, and `ψ` is independent of the fresh increment `Ñ`. -/
lemma adapted_mul_count (N : PoissonRandomMeasure P ν) {s t : ℝ} {A : Set E}
    (hA : MeasurableSet A) (hAfin : ν A ≠ ⊤) {ψ : Ω → ℝ}
    (hψ : Measurable[N.pastFiltration s] ψ) (hψL2 : MemLp ψ 2 P) :
    Integrable (fun ω ↦ ψ ω * (N.N ω (Set.Ioc s t ×ˢ A)).toReal) P ∧
      ∫ ω, ψ ω * (N.N ω (Set.Ioc s t ×ˢ A)).toReal ∂P
        = (∫ ω, ψ ω ∂P) * (referenceIntensity ν (Set.Ioc s t ×ˢ A)).toReal := by
  have hint : Integrable (fun ω ↦ ψ ω * N.compensated (Set.Ioc s t ×ˢ A) ω) P :=
    (memLp_adapted_mul_compensated N hA hAfin hψ hψL2).integrable one_le_two
  have hψi : Integrable
      (fun ω ↦ ψ ω * (referenceIntensity ν (Set.Ioc s t ×ˢ A)).toReal) P :=
    (hψL2.integrable one_le_two).mul_const _
  have hrw : (fun ω ↦ ψ ω * (N.N ω (Set.Ioc s t ×ˢ A)).toReal)
      = fun ω ↦ ψ ω * N.compensated (Set.Ioc s t ×ˢ A) ω
          + ψ ω * (referenceIntensity ν (Set.Ioc s t ×ˢ A)).toReal := by
    funext ω; simp only [PoissonRandomMeasure.compensated]; ring
  rw [hrw]
  exact ⟨hint.add hψi, by
    rw [integral_add hint hψi, integral_adapted_mul_compensated_eq_zero N hA hAfin hψ, zero_add,
      integral_mul_const]⟩

/-- **The pair term of the realized variation**: for two boxes of a marked simple integrand,
`φ_a φ_b · N(box a ∩ box b)` is integrable with mean `𝔼[φ_a φ_b] · ν̂(box a ∩ box b)`. -/
lemma integral_pair_count (N : PoissonRandomMeasure P ν) (V : levySimpleModule N)
    {ba bb : ℝ × ℝ × Set E} (hba : ba ∈ V.1.support) (hbb : bb ∈ V.1.support) :
    Integrable (fun ω ↦ V.1 ba ω * V.1 bb ω * (N.N ω (indexBox ba ∩ indexBox bb)).toReal) P ∧
      ∫ ω, V.1 ba ω * V.1 bb ω * (N.N ω (indexBox ba ∩ indexBox bb)).toReal ∂P
        = (∫ ω, V.1 ba ω * V.1 bb ω ∂P)
          * (referenceIntensity ν (indexBox ba ∩ indexBox bb)).toReal := by
  rw [indexBox_inter]
  exact adapted_mul_count N ((V.2.markMeasurable ba hba).inter (V.2.markMeasurable bb hbb))
    (ne_top_of_le_ne_top (V.2.markFinite ba hba) (measure_mono Set.inter_subset_left))
    (ψ := fun ω ↦ V.1 ba ω * V.1 bb ω)
    (((V.2.measurable_coe ba).mono (N.pastFiltration.mono le_sup_left) le_rfl).mul
      ((V.2.measurable_coe bb).mono (N.pastFiltration.mono le_sup_right) le_rfl))
    (V.2.memLp_mul ba bb)

/-- **The realized jump quadratic variation is the double box sum**, almost surely:
`∫ H² dN(ω) = ∑_{a,b} φ_a(ω) φ_b(ω) · N(ω)(box a ∩ box b)`. (Almost surely, as the counts of the
finitely many boxes are finite.) -/
lemma jumpQV_ae_eq (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    ∀ᵐ ω ∂P, jumpQV N V ω = ∑ ba ∈ V.1.support, ∑ bb ∈ V.1.support,
      V.1 ba ω * V.1 bb ω * (N.N ω (indexBox ba ∩ indexBox bb)).toReal := by
  have hbox (b : ℝ × ℝ × Set E) (hb : b ∈ V.1.support) : MeasurableSet (indexBox b) :=
    measurableSet_Ioc.prod (V.2.markMeasurable b hb)
  have hfin : ∀ᵐ ω ∂P, ∀ b ∈ V.1.support, N.N ω (indexBox b) ≠ ⊤ :=
    (Filter.eventually_all_finset _).2 fun b hb ↦
      ae_count_ne_top N (hbox b hb) (referenceIntensity_box_ne_top (V.2.markFinite b hb))
  filter_upwards [hfin] with ω hω
  have hint (ba : ℝ × ℝ × Set E) (hba : ba ∈ V.1.support)
      (bb : ℝ × ℝ × Set E) (hbb : bb ∈ V.1.support) :
      Integrable (fun z ↦ V.1 ba ω * V.1 bb ω
        * (indexBox ba ∩ indexBox bb).indicator (fun _ ↦ (1 : ℝ)) z) (N.N ω) :=
    (((integrable_indicator_iff ((hbox ba hba).inter (hbox bb hbb))).2
      (integrableOn_const (hs := ne_top_of_le_ne_top (hω ba hba)
        (measure_mono Set.inter_subset_left)))).const_mul _)
  have hrw : (fun z ↦ (embFun N V (ω, z)) ^ 2) = fun z ↦ ∑ ba ∈ V.1.support, ∑ bb ∈ V.1.support,
      V.1 ba ω * V.1 bb ω * (indexBox ba ∩ indexBox bb).indicator (fun _ ↦ (1 : ℝ)) z := by
    funext z
    have h : embFun N V (ω, z)
        = ∑ b ∈ V.1.support, V.1 b ω * (indexBox b).indicator (fun _ ↦ (1 : ℝ)) z := by
      simp only [embFun, Finsupp.sum, Finset.sum_apply]
    rw [h, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ba _ ↦ Finset.sum_congr rfl fun bb _ ↦ ?_
    by_cases hzi : z ∈ indexBox ba <;> by_cases hzj : z ∈ indexBox bb <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff, hzi, hzj]
  unfold jumpQV
  rw [hrw, integral_finsetSum _ fun ba hba ↦ integrable_finsetSum _ fun bb hbb ↦ hint ba hba bb hbb]
  refine Finset.sum_congr rfl fun ba hba ↦ ?_
  rw [integral_finsetSum _ fun bb hbb ↦ hint ba hba bb hbb]
  refine Finset.sum_congr rfl fun bb hbb ↦ ?_
  rw [integral_const_mul, integral_indicator ((hbox ba hba).inter (hbox bb hbb)),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

/-- The realized jump quadratic variation is integrable. -/
theorem integrable_jumpQV (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    Integrable (jumpQV N V) P :=
  (integrable_finsetSum _ fun ba hba ↦ integrable_finsetSum _ fun bb hbb ↦
    (integral_pair_count N V hba hbb).1).congr ((jumpQV_ae_eq N V).mono fun _ h ↦ h.symm)

/-- **The mean of the realized jump quadratic variation** as the double box sum
`∑_{a,b} 𝔼[φ_a φ_b] · ν̂(box a ∩ box b)`. -/
theorem integral_jumpQV_eq (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    ∫ ω, jumpQV N V ω ∂P = ∑ ba ∈ V.1.support, ∑ bb ∈ V.1.support,
      (∫ ω, V.1 ba ω * V.1 bb ω ∂P)
        * (referenceIntensity ν (indexBox ba ∩ indexBox bb)).toReal := by
  rw [integral_congr_ae (jumpQV_ae_eq N V), integral_finsetSum _ fun ba hba ↦
    integrable_finsetSum _ fun bb hbb ↦ (integral_pair_count N V hba hbb).1]
  refine Finset.sum_congr rfl fun ba hba ↦ ?_
  rw [integral_finsetSum _ fun bb hbb ↦ (integral_pair_count N V hba hbb).1]
  exact Finset.sum_congr rfl fun bb hbb ↦ (integral_pair_count N V hba hbb).2

/-- **The realized jump quadratic variation has the isometry value in mean**:
`𝔼[[∫ V dÑ]] = 𝔼[(∫ V dÑ)²]`. -/
theorem integral_jumpQV_eq_integral_sq (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    ∫ ω, jumpQV N V ω ∂P = ∫ ω, (intSum N V ω) ^ 2 ∂P := by
  rw [integral_jumpQV_eq, intSum_sq_integral]
  exact Finset.sum_congr rfl fun ba hba ↦ Finset.sum_congr rfl fun bb hbb ↦
    ((pair_integral_eq N V hba hbb).trans (pair_embTerm_integral N V hba hbb)).symm

/-- **The mean of the realized jump quadratic variation is the predictable one**:
`𝔼[[∫ V dÑ]] = ∫ H² d(P ⊗ ν̂)`. -/
theorem integral_jumpQV_eq_prod (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    ∫ ω, jumpQV N V ω ∂P = ∫ p, (embFun N V p) ^ 2 ∂(P.prod (referenceIntensity ν)) := by
  rw [integral_jumpQV_eq, embFun_sq_integral]
  exact Finset.sum_congr rfl fun ba hba ↦ Finset.sum_congr rfl fun bb hbb ↦
    (pair_embTerm_integral N V hba hbb).symm

/-- **The realized jump quadratic variation minus its compensator has mean zero**:
`𝔼[[∫ V dÑ] − ∫ H(ω, ·)² dν̂] = 0`, where `∫ H(ω, ·)² dν̂` is the predictable quadratic variation
`⟨∫ V dÑ⟩`. -/
theorem integral_jumpQV_sub_compensator (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    ∫ ω, (jumpQV N V ω - ∫ z, (embFun N V (ω, z)) ^ 2 ∂(referenceIntensity ν)) ∂P = 0 := by
  have hint : Integrable (fun p ↦ (embFun N V p) ^ 2) (P.prod (referenceIntensity ν)) :=
    (memLp_embFun N V).integrable_sq
  rw [integral_sub (integrable_jumpQV N V) hint.integral_prod_left, ← integral_prod _ hint,
    ← integral_jumpQV_eq_prod, sub_self]

end MathFinLib
