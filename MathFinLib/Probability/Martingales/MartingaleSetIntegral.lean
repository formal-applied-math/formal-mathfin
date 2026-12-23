/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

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
* `setIntegral_eq_of_piSystem`: to compare the set integrals of two functions over a σ-algebra, it
  is enough to compare them over a generating π-system.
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

/-- Two integrable functions with the same integral over the whole space and over each set of a
generating π-system have the same integral over each set of the σ-algebra. -/
theorem setIntegral_eq_of_piSystem {m : MeasurableSpace Ω} (hm : m ≤ m0) {b : Set (Set Ω)}
    (hb : m = MeasurableSpace.generateFrom b) (hπ : IsPiSystem b) (huniv : Set.univ ∈ b)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ A ∈ b, ∫ ω in A, f ω ∂μ = ∫ ω in A, g ω ∂μ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ ω in A, f ω ∂μ = ∫ ω in A, g ω ∂μ := by
  have key {B : Set Ω} (hB : B ∈ b) :
      (μ.withDensityᵥ f).trim hm B = (μ.withDensityᵥ g).trim hm B := by
    have hB' : MeasurableSet[m] B := hb ▸ MeasurableSpace.measurableSet_generateFrom hB
    rw [hf.withDensityᵥ_trim_eq_integral hm hB', hg.withDensityᵥ_trim_eq_integral hm hB', h B hB]
  rw [← hf.withDensityᵥ_trim_eq_integral hm hA, ← hg.withDensityᵥ_trim_eq_integral hm hA,
    VectorMeasure.ext_of_generateFrom b (fun _ ↦ key) hb hπ (key huniv)]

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

end MeasureTheory
