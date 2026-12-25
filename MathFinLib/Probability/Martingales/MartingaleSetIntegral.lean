/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Martingale.Basic

/-!
# A martingale from set-integral identities, over any index

Mathlib proves `martingale_of_setIntegral_eq_succ` for `ℕ`-indexed processes, where one-step
identities suffice. Over a general (e.g. continuous) index there is no successor, and the
identities are over every pair `i ≤ j`: `martingale_iff_setIntegral_eq` is that statement. It is
the characterisation of conditional expectation by set integrals
(`ae_eq_condExp_of_forall_setIntegral_eq`) read off as the martingale property, with Mathlib's
`Martingale.setIntegral_eq` as the converse, and the way the
library's continuous-time martingales (the exponential martingales, the stopped price of an
equivalent martingale measure, promoted local martingales) are built.

## Main results

* `martingale_iff_setIntegral_eq`: a process is a martingale iff it is adapted, integrable, and
  for `i ≤ j` its set integrals over `𝒢 i`-measurable sets agree at times `i` and `j`.
* `Martingale.smul_add_measure`, `Martingale.of_smul_add_measure`: martingales under a mixture of
  two measures, and back to one of them.
* `setIntegral_eq_of_isPiSystem`: two functions with the same integral over the sets of a
  `π`-system, and over the whole space, have the same integral over each set it generates.
* `ae_eq_zero_of_forall_setIntegral_Iic_eq_zero`: a function whose integrals over all `(-∞, t]` are
  zero is zero almost everywhere.
* `integral_mul_sub_condExp_eq_zero`: a bounded function known to `m` is orthogonal to
  `Y - μ[Y | m]`.
* `integral_indicator_add_indicator_compl_condExp`: a payoff `f` on a `m`-measurable set `A` and
  `g` off it has the same mean as the conditional values `μ[f | m]`, `μ[g | m]` there — the tower
  property for a choice made with the information `m`.

## Tags

martingale characterisation, set integral identity, continuous-time martingale,
conditional expectation, martingale property, MSC 60G44, MSC 60G48
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {𝒢 : Filtration ι m0}
  {f : ι → Ω → E}

/-- **A process is a martingale iff it is adapted, integrable, and its set integrals over
`𝒢 i`-measurable sets are constant in time.** The forward direction is Mathlib's
`Martingale.setIntegral_eq`; the converse is the characterisation of conditional expectation by set
integrals. Over a `σ`-finite filtration (in particular any finite measure), with any index. -/
theorem martingale_iff_setIntegral_eq [SigmaFiniteFiltration μ 𝒢] :
    Martingale f 𝒢 μ ↔ StronglyAdapted 𝒢 f ∧ (∀ i, Integrable (f i) μ) ∧
      ∀ ⦃i j⦄, i ≤ j → ∀ s : Set Ω, MeasurableSet[𝒢 i] s →
        ∫ ω in s, f i ω ∂μ = ∫ ω in s, f j ω ∂μ :=
  ⟨fun hf ↦ ⟨hf.stronglyAdapted, hf.integrable, fun _ _ hij _ hs ↦ hf.setIntegral_eq hij hs⟩,
    fun ⟨hadp, hint, hf⟩ ↦ ⟨hadp, fun _ _ hij ↦
      (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le _) (hint _)
        (fun _ _ _ ↦ (hint _).integrableOn) (fun s hs _ ↦ hf hij s hs)
        (hadp _).aestronglyMeasurable).symm⟩⟩

/-- **Mixing measures preserves a martingale.** A process that is a martingale under two finite
measures is one under every finite nonnegative combination of them, since each set integral is
linear in the measure. -/
theorem Martingale.smul_add_measure {ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hμ : Martingale f 𝒢 μ) (hν : Martingale f 𝒢 ν) :
    Martingale f 𝒢 (a • μ + b • ν) := by
  have := μ.smul_finite ha
  have := ν.smul_finite hb
  refine martingale_iff_setIntegral_eq.mpr ⟨hμ.stronglyAdapted, fun i ↦
    ((hμ.integrable i).smul_measure ha).add_measure ((hν.integrable i).smul_measure hb),
    fun i j hij s hs ↦ ?_⟩
  have hsplit (k : ι) : (∫ ω in s, f k ω ∂(a • μ + b • ν)) =
      a.toReal • (∫ ω in s, f k ω ∂μ) + b.toReal • (∫ ω in s, f k ω ∂ν) := by
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure ((hμ.integrable k).integrableOn.smul_measure ha)
        ((hν.integrable k).integrableOn.smul_measure hb),
      integral_smul_measure, integral_smul_measure]
  rw [hsplit, hsplit, hμ.setIntegral_eq hij hs, hν.setIntegral_eq hij hs]

/-- **A martingale under a mixture and under one of the two laws is one under the other law**, if
the other law has a positive weight. -/
theorem Martingale.of_smul_add_measure {ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {X : ι → Ω → ℝ} {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : Martingale X 𝒢 (a • μ + b • ν)) (hν : Martingale X 𝒢 ν) : Martingale X 𝒢 μ := by
  have := μ.smul_finite ha
  have := ν.smul_finite hb
  have hi (i : ι) : Integrable (X i) μ :=
    (integrable_smul_measure ha0 ha).1 (h.integrable i).left_of_add_measure
  refine martingale_iff_setIntegral_eq.2 ⟨h.stronglyAdapted, hi, fun i j hij s hs ↦ ?_⟩
  have e (k : ι) : ∫ ω in s, X k ω ∂(a • μ + b • ν)
      = a.toReal * ∫ ω in s, X k ω ∂μ + b.toReal * ∫ ω in s, X k ω ∂ν := by
    rw [Measure.restrict_add, integral_add_measure
      ((hi k).smul_measure ha).integrableOn (((hν.integrable k).smul_measure hb).integrableOn),
      Measure.restrict_smul, Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul]
  have h1 := h.setIntegral_eq hij hs
  rw [e, e, hν.setIntegral_eq hij hs] at h1
  exact mul_left_cancel₀ (ENNReal.toReal_pos ha0 ha).ne' (add_right_cancel h1)

/-- **The tower property for a choice made with the information `m`.** If one is paid `f` on an
`m`-measurable set `A` and `g` off it, the mean payoff is that of being paid the conditional
values `μ[f | m]` on `A` and `μ[g | m]` off it. Both sides split over `A` and `Aᶜ`, and each
set integral over an `m`-measurable set is unchanged by conditioning
(`setIntegral_condExp`). -/
theorem integral_indicator_add_indicator_compl_condExp {m : MeasurableSpace Ω} (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {A : Set Ω} (hA : MeasurableSet[m] A) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, (A.indicator f ω + Aᶜ.indicator g ω) ∂μ
      = ∫ ω, (A.indicator (μ[f | m]) ω + Aᶜ.indicator (μ[g | m]) ω) ∂μ := by
  have hA' : @MeasurableSet Ω m0 A := hm _ hA
  rw [integral_add (hf.indicator hA') (hg.indicator hA'.compl),
    integral_add (integrable_condExp.indicator hA') (integrable_condExp.indicator hA'.compl),
    integral_indicator hA', integral_indicator hA'.compl, integral_indicator hA',
    integral_indicator hA'.compl, setIntegral_condExp hm hf hA, setIntegral_condExp hm hg hA.compl]

omit [CompleteSpace E] in
/-- Two integrable functions with the same integral over the sets of a `π`-system and over the whole
space have the same integral over each set of the generated σ-algebra. -/
theorem setIntegral_eq_of_isPiSystem {m : MeasurableSpace Ω} (hm : m ≤ m0) {C : Set (Set Ω)}
    (hC : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) (huniv : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ)
    (h : ∀ s ∈ C, ∫ ω in s, f ω ∂μ = ∫ ω in s, g ω ∂μ) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ ω in s, f ω ∂μ = ∫ ω in s, g ω ∂μ := by
  induction s, hs using MeasurableSpace.induction_on_inter hC hpi with
  | empty => rw [setIntegral_empty, setIntegral_empty]
  | basic s hs => exact h s hs
  | compl s hs ih =>
    have h1 := integral_add_compl (hm s hs) hf
    rw [huniv, ← integral_add_compl (hm s hs) hg, ih] at h1
    exact add_left_cancel h1
  | iUnion s hd hs ih =>
    rw [integral_iUnion (fun i ↦ hm _ (hs i)) hd hf.integrableOn,
      integral_iUnion (fun i ↦ hm _ (hs i)) hd hg.integrableOn]
    exact tsum_congr ih

/-- An integrable function on an ordered space is zero almost everywhere if its integrals over all
the sets `(-∞, t]` are zero. -/
theorem ae_eq_zero_of_forall_setIntegral_Iic_eq_zero {α : Type*} [LinearOrder α] [Nonempty α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] {ν : Measure α} {g : α → E} (hg : Integrable g ν)
    (h : ∀ t, ∫ x in Set.Iic t, g x ∂ν = 0) : g =ᵐ[ν] 0 := by
  have h0 : ∫ x, g x ∂ν = 0 := by
    refine tendsto_nhds_unique
      ((aecover_Iic (μ := ν) Filter.tendsto_id).integral_tendsto_of_countably_generated hg) ?_
    simp only [id_eq, h, tendsto_const_nhds]
  refine hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
  refine (setIntegral_eq_of_isPiSystem le_rfl
    (‹BorelSpace α›.measurable_eq.trans (borel_eq_generateFrom_Iic α)) isPiSystem_Iic hg
    (integrable_zero _ _ _) (by simpa using h0) (by rintro _ ⟨t, rfl⟩; simpa using h t) hs).trans
    (by simp)

/-- A bounded function known to `m` is orthogonal to `Y - μ[Y | m]`. -/
theorem integral_mul_sub_condExp_eq_zero {m : MeasurableSpace Ω} [IsFiniteMeasure μ] (hm : m ≤ m0)
    {G Y Z : Ω → ℝ} (hG : StronglyMeasurable[m] G) {C : ℝ} (hC : ∀ ω, |G ω| ≤ C)
    (hY : Integrable Y μ) (hZ : Z =ᵐ[μ] μ[Y | m]) :
    Integrable (fun ω ↦ G ω * (Y ω - Z ω)) μ ∧ ∫ ω, G ω * (Y ω - Z ω) ∂μ = 0 := by
  have hGm : AEStronglyMeasurable[m0] G μ := (hG.mono hm).aestronglyMeasurable
  have h1 : Integrable (fun ω ↦ G ω * Y ω) μ := hY.bdd_mul hGm (ae_of_all _ hC)
  have h2 : Integrable (fun ω ↦ G ω * Z ω) μ :=
    (integrable_condExp.congr hZ.symm).bdd_mul hGm (ae_of_all _ hC)
  simp_rw [mul_sub]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, sub_eq_zero, ← integral_condExp hm]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hG h1 hY, hZ] with ω h3 h4
  exact h3.trans (by rw [Pi.mul_apply, h4])

end MeasureTheory
