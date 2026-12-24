/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.PoissonCompensatedIntegralOperator

/-!
# The compensated-Poisson integral has mean zero and conditionally mean-zero increments

The jump analogue of the martingale property of the Itô integral. Against a Poisson random measure
`N` the elementary integral of a marked simple integrand is `∑_b φ_b · Ñ((s_b, t_b] × A_b)` with
`φ_b` adapted at `s_b`. Each term is a past-adapted factor times a fresh compensated increment, so
it is independent of its factor and has mean zero; summing and passing to the `L²` closure gives
the two statements below.

## Main results

* `integral_adapted_mul_compensated_eq_zero`: `𝔼[φ · Ñ((s,t] × A)] = 0` for `φ` adapted at `s`.
* `integral_intSum_eq_zero`: the elementary integral of a marked simple integrand has mean zero.
* `condExp_intSum_eq_zero`: if every box of `V` starts at or after `s`, then
  `𝔼[∫ V dÑ | 𝓕_s] = 0` a.e., for `𝓕_s = N.pastFiltration s`.
* `itoLevyIntegralL2_embCorestrict`: the extended integral agrees with the elementary one on a
  simple integrand.
* `integral_itoLevyIntegralL2_eq_zero`: `𝔼[∫ H dÑ] = 0` for every `H` in the `L²` closure
  `levyClosure N` of the marked simple integrands.

## References

* [Applebaum (2009)][Applebaum2009], Thm 4.2.3

## Tags

compensated Poisson integral, martingale, conditional expectation, mean-zero increments,
Lévy stochastic integral, MSC 60G51, MSC 60H05, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- **A past-adapted factor times a fresh compensated increment has mean zero**:
`𝔼[φ · Ñ((s,t] × A)] = 0` for `φ` adapted at `s`, the two being independent
(`adapted_indepFun_compensated`) and `Ñ` mean-zero. -/
theorem integral_adapted_mul_compensated_eq_zero (N : PoissonRandomMeasure P ν) {s t : ℝ}
    {A : Set E} (hA : MeasurableSet A) (hAfin : ν A ≠ ⊤)
    {φ : Ω → ℝ} (hφ : Measurable[N.pastFiltration s] φ) :
    ∫ ω, φ ω * N.compensated (Set.Ioc s t ×ˢ A) ω ∂P = 0 :=
  (adapted_indepFun_compensated N hA hφ).integral_mul_eq_zero
    (hφ.mono (N.pastFiltration.le s) le_rfl).aestronglyMeasurable
    (N.measurable_compensated (measurableSet_Ioc.prod hA)).aestronglyMeasurable
    (compensated_integral_zero N (measurableSet_Ioc.prod hA) (referenceIntensity_box_ne_top hAfin))

/-- **The elementary compensated integral has mean zero.** -/
theorem integral_intSum_eq_zero (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    ∫ ω, intSum N V ω ∂P = 0 := by
  have hrw : intSum N V
      = fun ω ↦ ∑ b ∈ V.1.support, V.1 b ω * N.compensated (indexBox b) ω := by
    funext ω; simp only [intSum, Finsupp.sum, Finset.sum_apply]
  rw [hrw, integral_finsetSum _ fun b hb ↦ (memLp_intTerm N V hb).integrable one_le_two]
  exact Finset.sum_eq_zero fun b hb ↦
    integral_adapted_mul_compensated_eq_zero N (V.2.markMeasurable b hb) (V.2.markFinite b hb)
      (V.2.adapted b hb)

/-- **An integrable function whose integral vanishes over every event of a sub-`σ`-algebra has
zero conditional expectation.** -/
theorem condExp_eq_zero_of_setIntegral_eq_zero {α : Type*} {m m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} [IsFiniteMeasure μ] (hm : m ≤ m₀) {f : α → ℝ} (hf : Integrable f μ)
    (h : ∀ F, MeasurableSet[m] F → ∫ x in F, f x ∂μ = 0) : μ[f | m] =ᵐ[μ] 0 := by
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ ↦ integrableOn_zero)
    (fun F hF _ ↦ by simp [h F hF]) aestronglyMeasurable_zero

/-- **The elementary integral has zero integral over every past event.** If every box of the marked
simple integrand `V` starts at or after `s`, then `∫_F ∫ V dÑ dP = 0` for every `F` in the past
`𝓕_s`: against `F` the product `𝟙_F φ_b` of each coefficient is still adapted at the box start
`s_b ≥ s`, so the term `φ_b · Ñ((s_b, t_b] × A_b)` integrates to zero. -/
theorem setIntegral_intSum_eq_zero (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) {s : ℝ}
    (hs : ∀ b ∈ V.1.support, s ≤ b.1) {F : Set Ω} (hF : MeasurableSet[N.pastFiltration s] F) :
    ∫ ω in F, intSum N V ω ∂P = 0 := by
  have hFm : MeasurableSet F := N.pastFiltration.le s _ hF
  have hrw : intSum N V
      = fun ω ↦ ∑ b ∈ V.1.support, V.1 b ω * N.compensated (indexBox b) ω := by
    funext ω; simp only [intSum, Finsupp.sum, Finset.sum_apply]
  rw [hrw, integral_finsetSum _ fun b hb ↦
    ((memLp_intTerm N V hb).integrable one_le_two).integrableOn]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hFb : MeasurableSet[N.pastFiltration b.1] F := N.pastFiltration.mono (hs b hb) _ hF
  rw [← integral_indicator hFm]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
    (integral_adapted_mul_compensated_eq_zero N (t := b.2.1) (V.2.markMeasurable b hb)
      (V.2.markFinite b hb) (φ := F.indicator (V.1 b)) ((V.2.adapted b hb).indicator hFb))
  by_cases h : ω ∈ F
  · simp only [Set.indicator_of_mem h]; rfl
  · simp only [Set.indicator_of_notMem h, zero_mul]

/-- **Conditionally mean-zero increments.** If every box of the marked simple integrand `V` starts
at or after `s`, the integral `∫ V dÑ` has zero conditional expectation given the past `𝓕_s`. -/
theorem condExp_intSum_eq_zero (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) {s : ℝ}
    (hs : ∀ b ∈ V.1.support, s ≤ b.1) :
    P[intSum N V | N.pastFiltration s] =ᵐ[P] 0 :=
  condExp_eq_zero_of_setIntegral_eq_zero (N.pastFiltration.le s)
    ((memLp_intSum N V).integrable one_le_two) fun _ hF ↦ setIntegral_intSum_eq_zero N V hs hF

/-! ### The extension to the `L²` closure -/

/-- **The extended integral agrees with the elementary one** on a marked simple integrand. -/
theorem itoLevyIntegralL2_embCorestrict (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    itoLevyIntegralL2 N (embCorestrict N V) = intAssembly N V := by
  unfold itoLevyIntegralL2
  exact LinearMap.extendOfNorm_eq (embCorestrict_denseRange N)
    ⟨1, fun z ↦ by rw [one_mul, ← Submodule.norm_coe]; exact (assembly_isometry N z).le⟩ V

/-- **The compensated-Poisson integral has mean zero on the whole `L²` closure.** The functional
`f ↦ ⟪1, f⟫ = 𝔼[f]` is continuous on `L²(P)`, vanishes on the elementary integrals
(`integral_intSum_eq_zero`), and the marked simple integrands are dense in `levyClosure N`. -/
theorem integral_itoLevyIntegralL2_eq_zero (N : PoissonRandomMeasure P ν) (H : levyClosure N) :
    ∫ ω, itoLevyIntegralL2 N H ω ∂P = 0 := by
  set c : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : ℝ)
  have hinner (f : Lp ℝ 2 P) : ⟪c, f⟫_ℝ = ∫ ω, f ω ∂P := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top P _) f,
      Measure.restrict_univ]
  have hclosed : IsClosed {H : levyClosure N | ⟪c, itoLevyIntegralL2 N H⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner (itoLevyIntegralL2 N).continuous) continuous_const
  rw [← hinner]
  refine (embCorestrict_denseRange N).induction_on (p := fun H ↦ ⟪c, itoLevyIntegralL2 N H⟫_ℝ = 0)
    H hclosed fun V ↦ ?_
  show ⟪c, itoLevyIntegralL2 N (embCorestrict N V)⟫_ℝ = 0
  rw [itoLevyIntegralL2_embCorestrict, hinner]
  exact (integral_congr_ae (memLp_intSum N V).coeFn_toLp).trans (integral_intSum_eq_zero N V)

end MathFinLib
