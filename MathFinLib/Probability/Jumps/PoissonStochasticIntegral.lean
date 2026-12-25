/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.LpMulIsometry
public import MathFinLib.Probability.Jumps.JumpIntensity
public import MathFinLib.Probability.Jumps.PoissonCompensatedProcess
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureCounts
public import MathFinLib.Probability.Martingales.Semimartingale.Integral

/-!
# The compensated Poisson integral is the stochastic integral

Let `N` be a Poisson random measure on `[0, ∞) × E` with the intensity `dt ν(dx)`, and let `A` be a
set of marks with `ν A < ∞`. The compensated number of the jumps with a mark in `A`,

`Ñ_t(A) = N((0, t] × A) - t ν(A)`,

is a process with paths of finite variation. The library has two integrals for it. One is the
integral `∫ H dX` of the theory of semimartingales, which exists for every locally bounded
predictable `H`. The other is the `L²` integral `itoLevyIntegralL2`, built from an isometry on the
simple integrands with marks. This file proves that they agree, and that both are computed jump by
jump:

`∫₀ᵗ H dÑ(A) = ∫_{(0, t] × A} H_s N(ds, dx) - ν(A) ∫₀ᵗ H_s ds`.

* For the integral of semimartingales this holds almost surely for all `t` at once, for every
  locally bounded predictable `H` and every complete filtration which contains the history of `N`.
* For the `L²` integral it holds for the integrand `H_s 1_{(0, T] × A}(s, x)`, if `H` is bounded and
  predictable for the history of `N`. This integrand lies in the closure of the simple ones.

So for these integrands the isometry, proved for the `L²` integral, holds for the stochastic
integral of the theory of semimartingales, which has Itô's formula and the change of measure.
For integrands that depend on the mark, and for sets of marks of infinite intensity, there are the
`L²` integral and, if the integrand is integrable, the integral in each scenario
(`compensatedMarkIntegral`). That the two agree is not proved here.

## Main definitions

* `PoissonRandomMeasure.history`: the counts of the past, as a filtration over the times `t ≥ 0`.
* `PoissonRandomMeasure.compensatedProcess`: the process `Ñ_t(A)`.

## Main results

* `PoissonRandomMeasure.exists_isPoissonProcess_compensatedProcess_eq`: it is a Poisson process
  minus its mean.
* `PoissonRandomMeasure.exists_isIntegralOperator_compensatedProcess`: it has a stochastic integral.
* `PoissonRandomMeasure.hasJumpIntensity`: `N` has the intensity `dt ν(dx)` for its history in the
  sense of `HasJumpIntensity`, so the compensated integrals of integrable predictable fields are
  martingales (`HasJumpIntensity.martingale_compensatedMarkIntegral`).
* `PoissonRandomMeasure.stochInt_compensatedProcess_ae_eq`: the stochastic integral, jump by jump.
* `PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq`: the `L²` integral, jump by jump.
* `PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq_stochInt`: the two integrals agree.
* `PoissonRandomMeasure.memLp_stochInt_compensatedProcess`,
  `PoissonRandomMeasure.integral_stochInt_compensatedProcess_eq_zero`,
  `PoissonRandomMeasure.integral_sq_stochInt_compensatedProcess`: so the stochastic integral of a
  bounded predictable `H` is in `L²`, with mean `0` and second moment `ν(A) E[∫₀ᵀ H_s² ds]`.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.2 and §4.3
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter II, §1d

## Tags

Poisson random measure, compensated Poisson integral, stochastic integral, jump process,
finite variation, predictable process, MSC 60H05, MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

section PathMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

variable {E : Type*} [MeasurableSpace E] {A : Set E} {m : Measure (ℝ × E)} {ω : Ω}

/-- If `m ((0, t] × A)` is the value of an increasing process at every time `t`, then the integrals
along the path are integrals over the boxes `(0, t] × A`. -/
theorem IsCadlagIncreasing.pathIntegral_eq_setIntegral_box (hB : IsCadlagIncreasing 𝓕 B)
    (h : ∀ t : ℝ≥0, m (Ioc (0 : ℝ) t ×ˢ A) = ENNReal.ofReal (B t ω))
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable fun s ↦ H (s, ω)) (t : ℝ≥0) :
    hB.pathIntegral H t ω = ∫ z in Ioc (0 : ℝ) t ×ˢ A, H (z.1.toNNReal, ω) ∂m := by
  have hφ : Measurable fun z : ℝ × E ↦ z.1.toNNReal := measurable_fst.real_toNNReal
  have e : hB.pathMeasure t ω
      = (m.restrict (Ioc (0 : ℝ) t ×ˢ A)).map fun z ↦ z.1.toNNReal := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [hB.pathMeasure_Iic, Measure.map_apply hφ measurableSet_Iic,
      Measure.restrict_apply (hφ measurableSet_Iic), ← h]
    congr 1
    ext ⟨s, y⟩
    simp only [mem_prod, mem_Ioc, mem_inter_iff, mem_preimage, mem_Iic, NNReal.coe_min,
      le_min_iff, Real.toNNReal_le_iff_le_coe]
    tauto
  rw [IsCadlagIncreasing.pathIntegral, e, integral_map hφ.aemeasurable hH.aestronglyMeasurable]

end PathMeasure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

namespace PoissonRandomMeasure

variable (N : PoissonRandomMeasure P ν) {A : Set E}

/-- The **history** of `N`: at the time `t` it contains the counts of all sets of jumps up to `t`.
It is the filtration `pastFiltration` over the times `t ≥ 0`. -/
def history : Filtration ℝ≥0 mΩ where
  seq t := N.pastFiltration t
  mono' _ _ h := N.pastFiltration.mono (NNReal.coe_le_coe.2 h)
  le' t := N.pastFiltration.le t

/-- **A Poisson random measure has the intensity `dt ⊗ ν`** for its history in the sense of
`HasJumpIntensity`: the compensated counts are martingales. -/
theorem hasJumpIntensity : HasJumpIntensity N.history P N.N ν :=
  .of_indep
    (fun s t _ B hB _ ↦ measurable_iff_comap_le.2 (le_iSup₂_of_le (Ioc (s : ℝ) t ×ˢ B)
      ⟨prod_mono Ioc_subset_Iic_self (subset_univ B), measurableSet_Ioc.prod hB⟩ le_rfl))
    (fun s _ _ B hB _ ↦ indep_of_indep_of_le_left
      (N.indep_of_disjoint_region (measurableSet_Ioc.prod hB))
      (show N.pastFiltration (s : ℝ) ≤ _ from iSup₂_le fun C hC ↦
        le_iSup₂_of_le C (pastSet_mem_regionSigma_index le_rfl B hC) le_rfl))
    fun s _ _ B hB _ ↦ (N.isPoissonRandomMeasure.lintegral_count (measurableSet_Ioc.prod hB)).trans
      (referenceIntensity_box (NNReal.coe_nonneg s) B)

/-- The **compensated process** `Ñ_t(A) = N((0, t] × A) - t ν(A)` of the jumps with a mark in `A`.
It has this meaning if `ν A` is finite. -/
noncomputable def compensatedProcess (A : Set E) (t : ℝ≥0) (ω : Ω) : ℝ :=
  N.compensated (Ioc (0 : ℝ) t ×ˢ A) ω

/-- The outcomes for which there are finitely many jumps with a mark in `A` in finite time. -/
private def finiteJumps (A : Set E) : Set Ω := {ω | ∀ n : ℕ, N.N ω (Ioc (0 : ℝ) n ×ˢ A) ≠ ⊤}

/-- The number of the jumps with a mark in `A`, set to `0` for the null set of outcomes with
infinitely many of them in finite time. -/
private noncomputable def counting (A : Set E) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (N.finiteJumps A).indicator (fun ω ↦ (N.N ω (Ioc (0 : ℝ) t ×ˢ A)).toReal) ω

variable {N}

private lemma ae_mem_finiteJumps (hA : MeasurableSet A) (hν : ν A ≠ ⊤) :
    ∀ᵐ ω ∂P, ω ∈ N.finiteJumps A :=
  ae_all_iff.2 fun _ ↦ ae_count_ne_top N (measurableSet_Ioc.prod hA)
    (referenceIntensity_box_ne_top hν)

private lemma count_ne_top {ω : Ω} (hω : ω ∈ N.finiteJumps A) (t : ℝ≥0) :
    N.N ω (Ioc (0 : ℝ) t ×ˢ A) ≠ ⊤ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  exact ne_top_of_le_ne_top (hω n) (measure_mono (prod_mono_left (Ioc_subset_Ioc_right hn)))

private lemma counting_eq {ω : Ω} (hω : ω ∈ N.finiteJumps A) (t : ℝ≥0) :
    N.counting A t ω = (N.N ω (Ioc (0 : ℝ) t ×ˢ A)).toReal := indicator_of_mem hω _

private lemma compensatedProcess_eq {ω : Ω} (hω : ω ∈ N.finiteJumps A) (t : ℝ≥0) :
    N.compensatedProcess A t ω = N.counting A t ω - (ν A).toReal * t := by
  rw [compensatedProcess, compensated, referenceIntensity_box_toReal le_rfl t.coe_nonneg,
    counting_eq hω]
  ring

/-- **The compensated process is a compensated Poisson process.** Let `ν A` be finite. There is a
Poisson process `K` of rate `ν A` such that almost surely, for all times `t` at once,
`Ñ_t(A) = K_t - ν(A) t`. -/
theorem exists_isPoissonProcess_compensatedProcess_eq (hA : MeasurableSet A) (hν : ν A ≠ ⊤) :
    ∃ K : ℝ≥0 → Ω → ℕ, IsPoissonProcess K (ν A).toNNReal P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N.compensatedProcess A t ω = K t ω - (ν A).toReal * t := by
  obtain ⟨K, hK, h⟩ := N.exists_isPoissonProcess_count hA hν
  refine ⟨K, hK, h.mono fun ω hω t ↦ ?_⟩
  rw [compensatedProcess, compensated, hω, referenceIntensity_box_toReal le_rfl t.coe_nonneg,
    ENNReal.toReal_natCast]
  ring

/-- The count of the jumps up to `t` with a mark in `A` is known at the time `t`. -/
theorem measurable_count_history (hA : MeasurableSet A) (t : ℝ≥0) :
    Measurable[N.history t] fun ω ↦ N.N ω (Ioc (0 : ℝ) t ×ˢ A) :=
  measurable_iff_comap_le.2 (le_iSup₂_of_le (Ioc (0 : ℝ) t ×ˢ A)
    ⟨prod_mono Ioc_subset_Iic_self (subset_univ A), measurableSet_Ioc.prod hA⟩ le_rfl)

/-- The number of the jumps is right-continuous in time. -/
private lemma continuousWithinAt_counting (hA : MeasurableSet A) {ω : Ω}
    (hω : ω ∈ N.finiteJumps A) (t : ℝ≥0) :
    ContinuousWithinAt (N.counting A · ω) (Ioi t) t := by
  have h1 := (ENNReal.tendsto_toReal (count_ne_top hω t)).comp
    (continuousWithinAt_measure_box hA (lt_add_one t) (count_ne_top hω _))
  change Tendsto (fun s ↦ N.counting A s ω) _ (𝓝 (N.counting A t ω))
  simp only [counting_eq hω]
  exact h1

variable {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]

/-- The number of the jumps is an increasing process, for every complete filtration that contains
the history. -/
private lemma isCadlagIncreasing_counting (h𝓕 : ∀ t, N.history t ≤ 𝓕 t) (hA : MeasurableSet A)
    (hν : ν A ≠ ⊤) : IsCadlagIncreasing 𝓕 (N.counting A) where
  adapted t := by
    have h := Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕)
      (ae_iff.1 (ae_mem_finiteJumps (N := N) hA hν)) t
    have hG : MeasurableSet[𝓕 t] (N.finiteJumps A) := MeasurableSet.of_compl h
    exact ((((measurable_count_history hA t).mono (h𝓕 t) le_rfl).ennreal_toReal).indicator
      hG).stronglyMeasurable
  rightContinuous ω := by
    by_cases hω : ω ∈ N.finiteJumps A
    · exact continuousWithinAt_counting hA hω
    · intro t
      simp only [counting, indicator_of_notMem hω]
      exact continuousWithinAt_const
  zero ω := by
    by_cases hω : ω ∈ N.finiteJumps A
    · simp [counting_eq hω]
    · exact indicator_of_notMem hω _
  mono ω s t hst := by
    by_cases hω : ω ∈ N.finiteJumps A
    · simp only [counting_eq hω]
      exact ENNReal.toReal_mono (count_ne_top hω t)
        (measure_mono (prod_mono_left (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hst))))
    · simp only [counting, indicator_of_notMem hω, le_refl]

/-- The compensated process is, up to a null set, a difference of increasing processes. -/
private lemma isCadlagFiniteVariation_counting_sub (h𝓕 : ∀ t, N.history t ≤ 𝓕 t)
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) : IsCadlagFiniteVariation 𝓕
      (N.counting A - (ν A).toReal • fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) :=
  (isCadlagIncreasing_counting h𝓕 hA hν).isCadlagFiniteVariation.sub
    (isCadlagIncreasing_time.const_smul ENNReal.toReal_nonneg).isCadlagFiniteVariation

private lemma ae_counting_sub_eq (hA : MeasurableSet A) (hν : ν A ≠ ⊤) : ∀ᵐ ω ∂P, ∀ t,
    (N.counting A - (ν A).toReal • fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) t ω
      = N.compensatedProcess A t ω :=
  (ae_mem_finiteJumps hA hν).mono fun _ hω t ↦ (compensatedProcess_eq hω t).symm

/-- **The compensated process has a stochastic integral**, for every complete filtration that
contains the history of `N`. -/
theorem exists_isIntegralOperator_compensatedProcess (h𝓕 : ∀ t, N.history t ≤ 𝓕 t)
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) :
    ∃ I, IsIntegralOperator 𝓕 P (N.compensatedProcess A) I :=
  ⟨_, (isCadlagFiniteVariation_counting_sub h𝓕 hA hν).isIntegralOperator.iff_of_sub_zero.2
    ((ae_counting_sub_eq hA hν).mono fun ω hω t ↦ by rw [hω, hω])⟩

/-- The integral of a function of time against `dt ν(dx)` on a box. -/
private lemma setIntegral_referenceIntensity (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ z in Ioc (0 : ℝ) t ×ˢ A, g z.1.toNNReal ∂referenceIntensity ν
      = (ν A).toReal * ∫ s in Ioc 0 t, g s ∂timeMeasure := by
  have h := setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t)
    fun x ↦ g x.toNNReal
  simp only [Real.toNNReal_coe] at h
  rw [h, NNReal.coe_zero, intervalIntegral.integral_of_le t.coe_nonneg,
    referenceIntensity_restrict_Ioc_prod, integral_fun_fst fun x : ℝ ↦ g x.toNNReal,
    measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def]

/-- The compensated integral of `H_s 1_A(x)` is the integral of `H` against `N` over `(0, t] × A`
minus `ν(A) ∫₀ᵗ H_s ds`. -/
theorem compensatedMarkIntegral_indicator_fst (hA : MeasurableSet A) (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : compensatedMarkIntegral N.N ν ((univ ×ˢ A).indicator fun p ↦ H p.1) t ω
      = ∫ z in Ioc (0 : ℝ) t ×ˢ A, H (z.1.toNNReal, ω) ∂N.N ω
        - (ν A).toReal * ∫ s in Ioc 0 t, H (s, ω) ∂timeMeasure := by
  rw [compensatedMarkIntegral, markIntegral_indicator hA, markIntegral_indicator hA,
    ← setIntegral_referenceIntensity fun s ↦ H (s, ω)]
  rfl

/-- **The stochastic integral against the compensated process, jump by jump.** Let `ν A` be finite
and let `𝓕` be a complete filtration that contains the history of `N`. For a locally bounded
predictable `H`, almost surely for all `t` at once, `∫₀ᵗ H dÑ(A)` is the compensated integral of the
field `H_s 1_A(x)`, which is
`∫_{(0, t] × A} H_s N(ds, dx) - ν(A) ∫₀ᵗ H_s ds` (`compensatedMarkIntegral_indicator_fst`). -/
theorem stochInt_compensatedProcess_ae_eq (h𝓕 : ∀ t, N.history t ≤ 𝓕 t) (hA : MeasurableSet A)
    (hν : ν A ≠ ⊤) {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) : ∀ᵐ ω ∂P, ∀ t,
      stochInt 𝓕 P (N.compensatedProcess A) H t ω
        = compensatedMarkIntegral N.N ν ((univ ×ˢ A).indicator fun p ↦ H p.1) t ω := by
  have hc : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
  have h0 := isCadlagIncreasing_time (𝓕 := 𝓕)
  have hC := isCadlagIncreasing_counting h𝓕 hA hν
  have hV := isCadlagFiniteVariation_counting_sub h𝓕 hA hν
  have hI : IsIntegralOperator 𝓕 P
      (N.counting A - (ν A).toReal • fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ))
      (stochInt 𝓕 P (N.compensatedProcess A)) :=
    (isIntegralOperator_stochInt
      (exists_isIntegralOperator_compensatedProcess h𝓕 hA hν)).iff_of_sub_zero.2
        ((ae_counting_sub_eq hA hν).mono fun ω hω t ↦ by rw [hω, hω])
  have hν' (t : ℝ≥0) : referenceIntensity ν (Ioc (0 : ℝ) t ×ˢ A)
      = ENNReal.ofReal ((ν A).toReal * t) := by
    rw [← ENNReal.ofReal_toReal (referenceIntensity_box_ne_top (s := 0) (t := t) hν),
      referenceIntensity_box_toReal le_rfl t.coe_nonneg, sub_zero, mul_comm]
  filter_upwards [hI.ae_eq_stieltjes hV hH hb, hb.ae_isPathBounded,
    ae_mem_finiteJumps (N := N) hA hν] with ω h1 h2 hω t
  have hHω : StronglyMeasurable fun s ↦ H (s, ω) :=
    (hH.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hN (t : ℝ≥0) : N.N ω (Ioc (0 : ℝ) t ×ˢ A) = ENNReal.ofReal (N.counting A t ω) := by
    rw [counting_eq hω, ENNReal.ofReal_toReal (count_ne_top hω t)]
  rw [compensatedMarkIntegral_indicator_fst hA, h1 t,
    hV.integral_eq_sub hC (h0.const_smul hc) (fun _ ↦ rfl) hH h2 t,
    hC.pathIntegral_eq_setIntegral_box hN hHω,
    (h0.const_smul hc).pathIntegral_eq_setIntegral_box hν' hHω,
    setIntegral_referenceIntensity fun s ↦ H (s, ω)]

/-! ### The `L²` integral -/

omit [𝓕.IsComplete P]

/-- The integral of `H` over the box `(0, T] × A` against `N`, minus the one against the
compensator. -/
private noncomputable def boxIntegral (N : PoissonRandomMeasure P ν) (A : Set E) (T : ℝ≥0)
    (H : ℝ≥0 × Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ z in Ioc (0 : ℝ) T ×ˢ A, H (z.1.toNNReal, ω) ∂N.N ω
    - ∫ z in Ioc (0 : ℝ) T ×ˢ A, H (z.1.toNNReal, ω) ∂referenceIntensity ν

/-- The integrand `H_s 1_{(0, T] × A}(s, x)`. -/
private noncomputable def boxIntegrand (A : Set E) (T : ℝ≥0) (H : ℝ≥0 × Ω → ℝ) :
    Ω × (ℝ × E) → ℝ :=
  (Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A)).indicator fun p ↦ H (p.2.1.toNNReal, p.1)

/-- The box of a time band `(a, b]`, cut to `(0, T] × A`. -/
private def cutBox (A : Set E) (T : ℝ≥0) (q : ℝ≥0 × ℝ≥0) : Set (ℝ × E) :=
  indexBox (clipIdx 0 T ((q.1 : ℝ), (q.2 : ℝ), A))

omit [IsProbabilityMeasure P] [MeasurableSpace E] in
/-- A simple process on the box, as a sum over its time bands. -/
private lemma indicator_simple (V : SimpleProcess ℝ 𝓕) (T : ℝ≥0) (ω : Ω) (z : ℝ × E) :
    (Ioc (0 : ℝ) T ×ˢ A).indicator (fun z ↦ V z.1.toNNReal ω) z
      = ∑ q ∈ V.value.support, V.value q ω * (cutBox A T q).indicator (fun _ ↦ (1 : ℝ)) z := by
  by_cases hz : z ∈ Ioc (0 : ℝ) T ×ˢ A
  · have h0 : z.1.toNNReal ∉ ({⊥} : Set ℝ≥0) := (Real.toNNReal_pos.2 hz.1.1).ne'
    rw [indicator_of_mem hz, SimpleProcess.apply_eq, indicator_of_notMem h0, zero_add,
      Finsupp.sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 : z ∈ cutBox A T q ↔ z.1.toNNReal ∈ Ioc q.1 q.2 := by
      rw [cutBox, indexBox_clipIdx]
      simp only [indexBox, mem_inter_iff, mem_prod, mem_Ioc, mem_univ, and_true,
        Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, hz.2⟩, hz.1⟩⟩
    by_cases hq : z.1.toNNReal ∈ Ioc q.1 q.2
    · rw [indicator_of_mem hq, indicator_of_mem (h1.2 hq), mul_one]
    · rw [indicator_of_notMem hq, indicator_of_notMem (mt h1.1 hq), mul_zero]
  · rw [indicator_of_notMem hz, Finset.sum_eq_zero fun q _ ↦ ?_]
    rw [indicator_of_notMem fun h ↦ hz ?_, mul_zero]
    exact ⟨Ioc_subset_Ioc le_sup_right inf_le_right h.1, h.2⟩

omit [IsProbabilityMeasure P] in
/-- The integral of a simple process over the box, for a measure that is finite on it. -/
private lemma setIntegral_simple (hA : MeasurableSet A) {m : Measure (ℝ × E)} {T : ℝ≥0}
    (hm : m (Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤) (V : SimpleProcess ℝ 𝓕) (ω : Ω) :
    ∫ z in Ioc (0 : ℝ) T ×ˢ A, V z.1.toNNReal ω ∂m
      = ∑ q ∈ V.value.support, V.value q ω * (m (cutBox A T q)).toReal := by
  have hs (q : ℝ≥0 × ℝ≥0) : MeasurableSet (cutBox A T q) := measurableSet_Ioc.prod hA
  have hf (q : ℝ≥0 × ℝ≥0) : m (cutBox A T q) ≠ ⊤ := ne_top_of_le_ne_top hm
    (measure_mono (prod_mono_left (Ioc_subset_Ioc le_sup_right inf_le_right)))
  rw [← integral_indicator (measurableSet_Ioc.prod hA)]
  simp only [indicator_simple]
  rw [integral_finsetSum _ fun q _ ↦
    ((integrable_indicator_iff (hs q)).2 (integrableOn_const (hs := hf q))).const_mul _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_indicator_const _ (hs q), smul_eq_mul, mul_one, measureReal_def]

/-- The integrand of `boxIntegral` is integrable for a measure `m` that is finite on the box. Both
`N` and its compensator are. -/
private lemma integrableOn_boxIntegral {T : ℝ≥0} {ω : Ω} {m : Measure (ℝ × E)}
    (hm : m = N.N ω ∨ m = referenceIntensity ν) (hω : N.N ω (Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤)
    (hν : ν A ≠ ⊤) {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ}
    (hc : ∀ z, |H z| ≤ c) :
    IntegrableOn (fun z : ℝ × E ↦ H (z.1.toNNReal, ω)) (Ioc (0 : ℝ) T ×ˢ A) m := by
  have hfin : m (Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤ := by
    rcases hm with rfl | rfl
    exacts [hω, referenceIntensity_box_ne_top hν]
  have hφ : Measurable fun z : ℝ × E ↦ (z.1.toNNReal, ω) :=
    measurable_fst.real_toNNReal.prodMk measurable_const
  exact .of_bound hfin.lt_top
    ((hH.mono 𝓕.predictable_le_prod).comp_measurable hφ).aestronglyMeasurable c
    (.of_forall fun z ↦ hc _)

private lemma boxIntegral_add_smul {T : ℝ≥0} {ω : Ω} (hω : N.N ω (Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤)
    (hν : ν A ≠ ⊤) {H K : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) {c d : ℝ}
    (hc : ∀ z, |H z| ≤ c) (hK : StronglyMeasurable[𝓕.predictable] K) (hd : ∀ z, |K z| ≤ d)
    (a : ℝ) :
    N.boxIntegral A T (H + a • K) ω = N.boxIntegral A T H ω + a * N.boxIntegral A T K ω := by
  have h {m : Measure (ℝ × E)} (hm : m = N.N ω ∨ m = referenceIntensity ν) :
      ∫ z in Ioc (0 : ℝ) T ×ˢ A, (H + a • K) (z.1.toNNReal, ω) ∂m
        = ∫ z in Ioc (0 : ℝ) T ×ˢ A, H (z.1.toNNReal, ω) ∂m
          + a * ∫ z in Ioc (0 : ℝ) T ×ˢ A, K (z.1.toNNReal, ω) ∂m := by
    rw [← integral_const_mul, ← integral_add (integrableOn_boxIntegral hm hω hν hH hc)
      ((integrableOn_boxIntegral hm hω hν hK hd).const_mul a)]
    rfl
  simp only [boxIntegral, h (.inl rfl), h (.inr rfl)]
  ring

/-- The compensated integral over the box passes to the limit, if the integrands are uniformly
bounded. -/
private lemma tendsto_boxIntegral {T : ℝ≥0} {ω : Ω} (hω : N.N ω (Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤)
    (hν : ν A ≠ ⊤) {Hn : ℕ → ℝ≥0 × Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {c : ℝ}
    (hHn : ∀ n, StronglyMeasurable[𝓕.predictable] (Hn n)) (hc : ∀ n z, |Hn n z| ≤ c)
    (hlim : ∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    Tendsto (fun n ↦ N.boxIntegral A T (Hn n) ω) atTop (𝓝 (N.boxIntegral A T H ω)) := by
  have h {m : Measure (ℝ × E)} (hm : m = N.N ω ∨ m = referenceIntensity ν)
      (hfin : m (Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤) :
      Tendsto (fun n ↦ ∫ z in Ioc (0 : ℝ) T ×ˢ A, Hn n (z.1.toNNReal, ω) ∂m) atTop
        (𝓝 (∫ z in Ioc (0 : ℝ) T ×ˢ A, H (z.1.toNNReal, ω) ∂m)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ c)
      (fun n ↦ (integrableOn_boxIntegral hm hω hν (hHn n) (hc n)).aestronglyMeasurable)
      (integrableOn_const (hs := hfin)) (fun n ↦ .of_forall fun z ↦ hc n _)
      (.of_forall fun z ↦ hlim _)
  exact (h (.inl rfl) hω).sub (h (.inr rfl) (referenceIntensity_box_ne_top hν))

/-- The `L²` integral of a simple process on the box. -/
private lemma exists_itoLevyIntegralL2_simple (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0)
    (V : SimpleProcess ℝ N.history) : ∃ G : levyClosure N,
      (G.1 : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod (referenceIntensity ν)] boxIntegrand A T (uncurry V) ∧
      itoLevyIntegralL2 N G =ᵐ[P] N.boxIntegral A T (uncurry V) := by
  -- the simple process as a simple integrand with the mark `A`
  let e : ℝ≥0 × ℝ≥0 ↪ ℝ × ℝ × Set E := ⟨fun q ↦ ((q.1 : ℝ), (q.2 : ℝ), A), fun q r h ↦ by
    simp only [Prod.mk.injEq, NNReal.coe_inj, and_true] at h
    exact Prod.ext h.1 h.2⟩
  have hW : IsLevySimple N (V.value.embDomain e) := by
    have hs (b) (hb : b ∈ (V.value.embDomain e).support) : ∃ q ∈ V.value.support, e q = b := by
      rwa [Finsupp.support_embDomain, Finset.mem_map] at hb
    obtain ⟨C, hC⟩ := V.bounded_value
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, C, fun b hb ω ↦ ?_⟩ <;>
      obtain ⟨q, hq, rfl⟩ := hs b hb
    · rw [Finsupp.embDomain_apply_self]
      exact V.measurable_value q
    · exact hA
    · exact hν
    · rw [Finsupp.embDomain_apply_self]
      exact hC q hq ω
  let W : levySimpleModule N := ⟨V.value.embDomain e, hW⟩
  refine ⟨embCorestrict N (clipSimple N 0 T W), ?_, ?_⟩
  · have h : ((embCorestrict N (clipSimple N 0 T W)).1 : Ω × (ℝ × E) → ℝ)
        =ᵐ[P.prod (referenceIntensity ν)] embFun N (clipSimple N 0 T W) :=
      (memLp_embFun N _).coeFn_toLp
    refine h.trans (.of_forall fun p ↦ ?_)
    have h1 : boxIntegrand A T (uncurry V) p
        = (Ioc (0 : ℝ) T ×ˢ A).indicator (fun z ↦ V z.1.toNNReal p.1) p.2 := rfl
    rw [h1, indicator_simple, embFun_clipSimple, embFun, Finsupp.sum_embDomain, Finsupp.sum,
      Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [cutBox, indexBox_clipIdx, indicator_inter_one, mul_left_comm]
    rfl
  · rw [itoLevyIntegralL2_embCorestrict]
    filter_upwards [intAssembly_ae_eq N (clipSimple N 0 T W),
      ae_count_ne_top N (measurableSet_Ioc.prod hA)
        (referenceIntensity_box_ne_top (s := 0) (t := T) hν)] with ω h1 h2
    have h3 : N.boxIntegral A T (uncurry V) ω
        = ∫ z in Ioc (0 : ℝ) T ×ˢ A, V z.1.toNNReal ω ∂N.N ω
          - ∫ z in Ioc (0 : ℝ) T ×ˢ A, V z.1.toNNReal ω ∂referenceIntensity ν := rfl
    rw [h1, h3, setIntegral_simple hA h2, setIntegral_simple hA (referenceIntensity_box_ne_top hν),
      ← Finset.sum_sub_distrib, intSum_clipSimple]
    change ∑ b ∈ (V.value.embDomain e).support, V.value.embDomain e b ω
      * N.compensated (indexBox (clipIdx 0 T b)) ω = _
    rw [Finsupp.support_embDomain, Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finsupp.embDomain_apply_self, ← mul_sub]
    rfl

omit mΩ [MeasurableSpace E] in
/-- The integrand on the box is dominated by a constant times the indicator of the box. -/
private lemma norm_boxIntegrand_le (T : ℝ≥0) {H : ℝ≥0 × Ω → ℝ} {c : ℝ} (hc : ∀ z, |H z| ≤ c)
    (p : Ω × (ℝ × E)) : ‖boxIntegrand A T H p‖
      ≤ c * (Ioc (0 : ℝ) T ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
  by_cases hp : p.2 ∈ Ioc (0 : ℝ) T ×ˢ A
  · rw [boxIntegrand, indicator_of_mem (mem_preimage.2 hp), indicator_of_mem hp, mul_one]
    exact hc _
  · rw [boxIntegrand, indicator_of_notMem (mt mem_preimage.1 hp), indicator_of_notMem hp, norm_zero,
      mul_zero]

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma aestronglyMeasurable_boxIntegrand (hA : MeasurableSet A) (T : ℝ≥0)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) :
    AEStronglyMeasurable (boxIntegrand A T H) (P.prod (referenceIntensity ν)) := by
  have hφ : Measurable fun p : Ω × (ℝ × E) ↦ (p.2.1.toNNReal, p.1) :=
    (measurable_fst.comp measurable_snd).real_toNNReal.prodMk measurable_fst
  exact (((hH.mono 𝓕.predictable_le_prod).comp_measurable hφ).indicator
    (measurable_snd (measurableSet_Ioc.prod hA))).aestronglyMeasurable

/-- **The `L²` integral against the compensated measure, jump by jump.** Let `ν A` be finite and let
`H` be bounded and predictable for the history of `N`. The integrand `H_s 1_{(0, T] × A}(s, x)` is
an `L²` limit of simple integrands, and its `L²` integral is almost surely
`∫_{(0, T] × A} H_s N(ds, dx) - ν(A) ∫₀ᵀ H_s ds`. -/
theorem exists_itoLevyIntegralL2_ae_eq (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[N.history.predictable] H)
    (hb : ∃ c, ∀ z, |H z| ≤ c) : ∃ G : levyClosure N,
      (G.1 : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod (referenceIntensity ν)]
        (Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A)).indicator (fun p ↦ H (p.2.1.toNNReal, p.1)) ∧
      itoLevyIntegralL2 N G =ᵐ[P] fun ω ↦
        ∫ z in Ioc (0 : ℝ) T ×ˢ A, H (z.1.toNNReal, ω) ∂N.N ω
          - (ν A).toReal * ∫ s in Ioc 0 T, H (s, ω) ∂timeMeasure := by
  have hBox := measurableSet_Ioc (a := (0 : ℝ)) (b := T) |>.prod hA
  have hfin : referenceIntensity ν (Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤ := referenceIntensity_box_ne_top hν
  suffices h : ∃ G : levyClosure N,
      (G.1 : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod (referenceIntensity ν)] boxIntegrand A T H ∧
      itoLevyIntegralL2 N G =ᵐ[P] N.boxIntegral A T H by
    obtain ⟨G, h1, h2⟩ := h
    refine ⟨G, h1, h2.trans (.of_forall fun ω ↦ ?_)⟩
    rw [boxIntegral, setIntegral_referenceIntensity fun s ↦ H (s, ω)]
  refine predictable_induction_of_bounded
    (C := fun H ↦ ∃ G : levyClosure N,
      (G.1 : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod (referenceIntensity ν)] boxIntegrand A T H ∧
      itoLevyIntegralL2 N G =ᵐ[P] N.boxIntegral A T H)
    (fun V ↦ exists_itoLevyIntegralL2_simple hA hν T V) ?_ ?_ hH hb
  · rintro a H K hH ⟨c, hc⟩ hK ⟨d, hd⟩ ⟨G, h1, h2⟩ ⟨G', h1', h2'⟩
    refine ⟨G + a • G', ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add G.1 (a • G'.1), Lp.coeFn_smul a G'.1, h1, h1']
        with p h3 h4 h5 h6
      change (G.1 + a • G'.1 : Lp ℝ 2 (P.prod (referenceIntensity ν))) p = _
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6]
      by_cases hp : p ∈ Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A)
      · simp only [boxIntegrand, indicator_of_mem hp, Pi.add_apply, Pi.smul_apply]
      · simp only [boxIntegrand, indicator_of_notMem hp, smul_zero, add_zero]
    · rw [map_add, map_smul]
      filter_upwards [Lp.coeFn_add (itoLevyIntegralL2 N G) (a • itoLevyIntegralL2 N G'),
        Lp.coeFn_smul a (itoLevyIntegralL2 N G'), h2, h2', ae_count_ne_top N hBox hfin]
        with ω h3 h4 h5 h6 h7
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6]
      rw [boxIntegral_add_smul h7 hν hH hc hK hd, smul_eq_mul]
  · intro Hn H c hHn hH hc hlim hC
    choose G h1 h2 using hC
    have hcH (z : ℝ≥0 × Ω) : |H z| ≤ c := le_of_tendsto' (hlim z).abs fun n ↦ hc n z
    have hbound := memLp_indicatorTerm (P := P) (s := 0) (t := T) hA hν (φ := fun _ ↦ c)
      measurable_const (memLp_const c)
    have hmem : MemLp (boxIntegrand A T H) 2 (P.prod (referenceIntensity ν)) :=
      hbound.mono' (aestronglyMeasurable_boxIntegrand hA T hH)
        (.of_forall (norm_boxIntegrand_le T hcH))
    have h3 : Tendsto (fun n ↦ (G n).1) atTop (𝓝 hmem.toLp) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
      refine (tendsto_eLpNorm_sub_of_dominated_convergence (by simp) _
        (fun n ↦ aestronglyMeasurable_boxIntegrand hA T (hHn n)) hbound
        (fun n ↦ .of_forall (norm_boxIntegrand_le T (hc n))) (.of_forall fun p ↦ ?_)).congr
        fun n ↦ eLpNorm_congr_ae ((h1 n).symm.sub .rfl)
      by_cases hp : p ∈ Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A)
      · simpa only [boxIntegrand, indicator_of_mem hp] using hlim _
      · simpa only [boxIntegrand, indicator_of_notMem hp] using tendsto_const_nhds
    have h4 : hmem.toLp ∈ levyClosure N :=
      (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h3 (.of_forall fun n ↦ (G n).2)
    have h5 : Tendsto G atTop (𝓝 ⟨hmem.toLp, h4⟩) := tendsto_subtype_rng.2 h3
    refine ⟨⟨hmem.toLp, h4⟩, hmem.coeFn_toLp, ?_⟩
    obtain ⟨φ, hφ, h6⟩ := (tendstoInMeasure_of_tendsto_Lp
      (((itoLevyIntegralL2 N).continuous.tendsto _).comp h5)).exists_seq_tendsto_ae
    filter_upwards [h6, ae_all_iff.2 h2, ae_count_ne_top N hBox hfin] with ω h7 h8 h9
    refine tendsto_nhds_unique h7 ?_
    simp only [comp_apply, h8]
    exact (tendsto_boxIntegral h9 hν hHn hc hlim).comp hφ.tendsto_atTop

/-- **The `L²` integral against the compensated Poisson measure is the stochastic integral** against
the compensated process. Let `ν A` be finite, let `𝓕` be a complete filtration that contains the
history of `N`, and let `H` be bounded and predictable for the history. The integrand
`H_s 1_{(0, T] × A}(s, x)` is an `L²` limit of simple integrands, and its `L²` integral is almost
surely `∫₀ᵀ H dÑ(A)`. -/
theorem exists_itoLevyIntegralL2_ae_eq_stochInt [𝓕.IsComplete P] (h𝓕 : ∀ t, N.history t ≤ 𝓕 t)
    (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0) {H : ℝ≥0 × Ω → ℝ}
    (hH : StronglyMeasurable[N.history.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c) :
    ∃ G : levyClosure N, (G.1 : Ω × (ℝ × E) → ℝ) =ᵐ[P.prod (referenceIntensity ν)]
        (Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A)).indicator (fun p ↦ H (p.2.1.toNNReal, p.1)) ∧
      itoLevyIntegralL2 N G =ᵐ[P] stochInt 𝓕 P (N.compensatedProcess A) H T := by
  obtain ⟨G, h1, h2⟩ := exists_itoLevyIntegralL2_ae_eq hA hν T hH hb
  obtain ⟨c, hc⟩ := hb
  refine ⟨G, h1, h2.trans ?_⟩
  filter_upwards [stochInt_compensatedProcess_ae_eq h𝓕 hA hν
    (hH.mono (FilteredIto.CommonLift.predictable_le h𝓕)) (isLocallyBounded_of_bounded hc)] with ω h
  rw [h T, compensatedMarkIntegral_indicator_fst hA]

/-- The integral of a bounded predictable process against the compensated process is
square-integrable. -/
theorem memLp_stochInt_compensatedProcess [𝓕.IsComplete P]
    (h𝓕 : ∀ t, N.history t ≤ 𝓕 t) (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[N.history.predictable] H)
    (hb : ∃ c, ∀ z, |H z| ≤ c) : MemLp (stochInt 𝓕 P (N.compensatedProcess A) H T) 2 P := by
  obtain ⟨G, -, hG⟩ := exists_itoLevyIntegralL2_ae_eq_stochInt h𝓕 hA hν T hH hb
  exact (Lp.memLp (itoLevyIntegralL2 N G)).ae_eq hG

/-- **The integral of a bounded predictable process against the compensated process has mean
zero.** -/
theorem integral_stochInt_compensatedProcess_eq_zero [𝓕.IsComplete P]
    (h𝓕 : ∀ t, N.history t ≤ 𝓕 t) (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[N.history.predictable] H)
    (hb : ∃ c, ∀ z, |H z| ≤ c) :
    ∫ ω, stochInt 𝓕 P (N.compensatedProcess A) H T ω ∂P = 0 := by
  obtain ⟨G, -, hG⟩ := exists_itoLevyIntegralL2_ae_eq_stochInt h𝓕 hA hν T hH hb
  rw [← integral_congr_ae hG]
  exact integral_itoLevyIntegralL2_eq_zero N G

/-- **The isometry for the stochastic integral.** Let `ν A` be finite and let `H` be bounded and
predictable for the history of `N`. Then `E[(∫₀ᵀ H dÑ(A))²] = ν(A) E[∫₀ᵀ H_s² ds]`. -/
theorem integral_sq_stochInt_compensatedProcess [𝓕.IsComplete P]
    (h𝓕 : ∀ t, N.history t ≤ 𝓕 t) (hA : MeasurableSet A) (hν : ν A ≠ ⊤) (T : ℝ≥0)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[N.history.predictable] H)
    (hb : ∃ c, ∀ z, |H z| ≤ c) :
    ∫ ω, stochInt 𝓕 P (N.compensatedProcess A) H T ω ^ 2 ∂P
      = (ν A).toReal * ∫ ω, ∫ s in Ioc 0 T, H (s, ω) ^ 2 ∂timeMeasure ∂P := by
  obtain ⟨G, hG, hI⟩ := exists_itoLevyIntegralL2_ae_eq_stochInt h𝓕 hA hν T hH hb
  have hbox : MeasurableSet (Ioc (0 : ℝ) T ×ˢ A) := measurableSet_Ioc.prod hA
  have hsq : (fun p ↦ (G.1 : Ω × (ℝ × E) → ℝ) p ^ 2) =ᵐ[P.prod (referenceIntensity ν)]
      (Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A)).indicator fun p ↦ H (p.2.1.toNNReal, p.1) ^ 2 := by
    filter_upwards [hG] with p hp
    by_cases h : p ∈ Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A) <;> simp [hp, h]
  calc ∫ ω, stochInt 𝓕 P (N.compensatedProcess A) H T ω ^ 2 ∂P
      = ‖itoLevyIntegralL2 N G‖ ^ 2 := by
        rw [lp_two_norm_sq]
        exact integral_congr_ae (hI.mono fun ω h ↦ by simp only [h])
    _ = ∫ p, (Prod.snd ⁻¹' (Ioc (0 : ℝ) T ×ˢ A)).indicator
          (fun p : Ω × (ℝ × E) ↦ H (p.2.1.toNNReal, p.1) ^ 2) p
            ∂P.prod (referenceIntensity ν) := by
        rw [itoLevyIntegralL2_norm, ← Submodule.norm_coe, lp_two_norm_sq]
        exact integral_congr_ae hsq
    _ = ∫ ω, ∫ z in Ioc (0 : ℝ) T ×ˢ A, H (z.1.toNNReal, ω) ^ 2 ∂referenceIntensity ν ∂P := by
        rw [integral_prod _ ((Lp.memLp G.1).integrable_sq.congr hsq)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        exact integral_indicator hbox
    _ = (ν A).toReal * ∫ ω, ∫ s in Ioc 0 T, H (s, ω) ^ 2 ∂timeMeasure ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω ↦
          setIntegral_referenceIntensity (fun s ↦ H (s, ω) ^ 2) T)

end PoissonRandomMeasure

end MathFinLib
