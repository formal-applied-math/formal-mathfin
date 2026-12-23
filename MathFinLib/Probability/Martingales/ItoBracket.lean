/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.BracketCompensator
public import MathFinLib.Probability.Martingales.ContinuousMartingaleIntegral
public import MathFinLib.Probability.Brownian.Girsanov.NovikovCore
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral

/-!
# The quadratic variation of an Itô integral

For `M = ∫ φ dB` on `[0, T]` with `φ ∈ L²`, the process `bracketProcess`, `t ↦ ∫₀^{t∧T} φ² ds`,
is the bracket of a continuous version of `M` in the filtration of `B` augmented with the null
sets: there is a nondecreasing continuous adapted `A`, equal to `bracketProcess` almost surely at
each time, such that `M² − A` is a martingale. For a complete probability measure the sums of
squared increments of `M` along the dyadic grids of `[0, S]` converge to `A`, uniformly on
`[0, S]` in probability.

At a fixed time they also converge in `L¹`. The grids are the dyadic ones;
arbitrary partitions of vanishing mesh are not treated.

## Main results

* `exists_isBracket_itoProcess`: the bracket of an Itô integral is `∫ φ² ds`.
* `tendsto_measure_sqSum_itoProcess`: the realised quadratic variation converges to it,
  uniformly in time in probability.
* `IsBracket.tendsto_integral_abs_sqSum_sub`, `tendsto_integral_abs_sqSum_itoProcess`:
  convergence in `L¹` at a fixed time.
* `integralCLM_itoProcess`: the integral against this martingale is `itoIntegralAgainstCLM`.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.2

## Tags

quadratic variation, Itô integral, bracket, realised variance, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure)
open MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.ItoIntegralAgainstMartingale MathFinLib.LpMulIsometry MathFinLib.PointwiseBracket
open MathFinLib.BracketCompensator MathFinLib.ItoLocalMartingale
  MathFinLib.ItoIntegralProcessLocalMartingaleGeneral MathFinLib.ItoIntegralProcessGeneral
  MathFinLib.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The primitive `t ↦ ∫₀^{t∧T} g` of an integrable function of time is continuous. -/
theorem continuous_setIntegral_Ioc_min_timeMeasure {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Ioc 0 T) timeMeasure) :
    Continuous fun t ↦ ∫ s in Ioc 0 (min t T), g s ∂timeMeasure := by
  have hatom (x : ℝ≥0) : timeMeasure.restrict (Ioc 0 T) {x} = 0 := by
    refine nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans ?_)
    rw [timeMeasure, (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply,
      image_singleton, Real.volume_singleton]
  have e (t : ℝ≥0) : ∫ s in Ioc 0 (min t T), g s ∂timeMeasure
      = ∫ s in Iic t, g s ∂timeMeasure.restrict (Ioc 0 T) := by
    rw [Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext s
    simp only [mem_Ioc, le_min_iff, mem_inter_iff, mem_Iic]
    tauto
  simp only [e]
  exact continuous_setIntegral_Iic hatom hg

variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
  (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))

omit [IsProbabilityMeasure μ] in
/-- For a complete measure the null-augmented Brownian filtration is complete. -/
theorem isComplete_augFiltration [μ.IsComplete] (hBmeas : ∀ t, Measurable (B t)) :
    (augFiltration (μ := μ) hBmeas).IsComplete μ :=
  ⟨fun _ hs i ↦ (le_sup_right : nullsAlg mΩ μ ≤ natFiltration hBmeas i ⊔ nullsAlg mΩ μ) _
    (MeasurableSpace.measurableSet_generateFrom ⟨measurableSet_of_null hs, hs⟩)⟩

include hB hBcont

/-- The continuous Itô integral vanishes at time `0`. -/
theorem itoProcessCLM_zero : (itoProcessCLM hB T 0 hBmeas φ : Ω → ℝ) =ᵐ[μ] 0 := by
  have h := itoContinuousMod_modification hB T hBmeas hBcont φ (zero_le (a := T))
  have e (ω : Ω) : MathFinLib.FilteredIto.CommonContinuous.itoContinuousMod T hBmeas φ 0 ω = 0 := by
    refine Tendsto.limUnder_eq ?_
    simp only [MathFinLib.FilteredIto.CommonProcess.itoSimpleProcess_zero_time]
    exact tendsto_const_nhds
  exact h.symm.trans (.of_forall e)

/-- **The bracket of an Itô integral is `∫ φ² ds`**: there are a continuous martingale version
`M` of `∫ φ dB`, started at `0` and constant after `T`, and a bracket `A` of it equal to
`bracketProcess` almost surely at each time. -/
theorem exists_isBracket_itoProcess :
    ∃ M A : ℝ≥0 → Ω → ℝ,
      IsBracket (augFiltration (μ := μ) hBmeas) μ M A ∧
      Martingale M (augFiltration (μ := μ) hBmeas) μ ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ t, M t =ᵐ[μ] itoProcessCLM hB T (min t T) hBmeas φ) ∧
      (∀ t, A t =ᵐ[μ] bracketProcess (μ := μ) T hBmeas φ t) := by
  obtain ⟨X, hXeq, hXc, -, hXad⟩ :=
    exists_continuous_localMartingale_modification hB T hBmeas hBcont φ
  set 𝓖 := augFiltration (μ := μ) hBmeas with h𝓖
  set M : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (min t T) ω - X 0 ω with hM
  have hMeq (t : ℝ≥0) : M t =ᵐ[μ] itoProcessCLM hB T (min t T) hBmeas φ := by
    filter_upwards [hXeq _ (min_le_right t T), hXeq 0 zero_le,
      itoProcessCLM_zero hB T hBmeas hBcont φ] with ω h1 h2 h3
    simp only [hM, h1, h2, h3, Pi.zero_apply, sub_zero]
  have hMad : StronglyAdapted 𝓖 M := fun t ↦
    ((hXad _).mono (𝓖.mono (min_le_left t T))).sub ((hXad 0).mono (𝓖.mono zero_le))
  have hMc (ω : Ω) : Continuous fun t ↦ M t ω :=
    ((hXc ω).comp (continuous_id.min continuous_const)).sub continuous_const
  have hMm : Martingale M 𝓖 μ := by
    refine ⟨hMad, fun s t hst ↦ ?_⟩
    refine (condExp_congr_ae (hMeq t)).trans (EventuallyEq.trans ?_ (hMeq s).symm)
    refine (condExp_sup_nulls ((natFiltration hBmeas).le s)
      ((Lp.memLp _).integrable one_le_two)).trans ?_
    exact condExp_itoProcessCLM_min hB T hBmeas φ hst
  -- a good set on which `φ²` is integrable in time
  have hsq : Integrable (fun z ↦ (φ z) ^ 2) (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
    (Lp.memLp φ).integrable_sq
  have hsec : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ φ (s, ω) ^ 2) (Ioc 0 T) timeMeasure :=
    (integrable_of_integrable_trim _ hsq).prod_left_ae
  obtain ⟨G, hG, hGnull, hGgood⟩ := exists_nullsAlg_of_ae (μ := μ) hsec
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by
    rw [ae_iff]
    exact hGnull
  have hG𝓖 (t : ℝ≥0) : MeasurableSet[𝓖 t] G :=
    (le_sup_right : nullsAlg mΩ μ ≤ natFiltration hBmeas t ⊔ nullsAlg mΩ μ) _ hG
  set A : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator (bracketProcess (μ := μ) T hBmeas φ t) with hA
  have hAeq (t : ℝ≥0) : A t =ᵐ[μ] bracketProcess (μ := μ) T hBmeas φ t :=
    hGae.mono fun ω hω ↦ indicator_of_mem hω _
  have hAon {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
      A t ω = ∫ s in Ioc 0 (min t T), φ (s, ω) ^ 2 ∂timeMeasure :=
    indicator_of_mem hω _
  have hAad : StronglyAdapted 𝓖 A := fun t ↦
    (((bracketProcess_adapted T hBmeas φ t).mono le_sup_left le_rfl).stronglyMeasurable).indicator
      (hG𝓖 t)
  have hAc (ω : Ω) : Continuous fun t ↦ A t ω := by
    by_cases hω : ω ∈ G
    · simp only [hAon hω]
      exact continuous_setIntegral_Ioc_min_timeMeasure (hGgood ω hω)
    · simpa only [hA, indicator_of_notMem hω] using continuous_const
  have hAmono (ω : Ω) : Monotone fun t ↦ A t ω := by
    intro s t hst
    by_cases hω : ω ∈ G
    · change A s ω ≤ A t ω
      rw [hAon hω, hAon hω]
      exact setIntegral_mono_set ((hGgood ω hω).mono_set (Ioc_subset_Ioc_right (min_le_right _ _)))
        (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall fun x hx ↦ Ioc_subset_Ioc_right (min_le_min hst le_rfl) hx)
    · simp only [hA, indicator_of_notMem hω]
      exact le_rfl
  have hA0 (ω : Ω) : A 0 ω = 0 := by
    by_cases hω : ω ∈ G
    · exact (indicator_of_mem hω _).trans (bracketProcess_zero T hBmeas φ ω)
    · exact indicator_of_notMem hω _
  -- the martingale `M² − A`
  have hMA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝓖 μ := by
    refine ⟨fun t ↦ ((hMad t).pow 2).sub (hAad t), fun s t hst ↦ ?_⟩
    have h (u : ℝ≥0) : (fun ω ↦ M u ω ^ 2 - A u ω) =ᵐ[μ]
        fun ω ↦ (itoProcessCLM hB T (min u T) hBmeas φ : Ω → ℝ) ω ^ 2
          - bracketProcess (μ := μ) T hBmeas φ (min u T) ω := by
      filter_upwards [hMeq u, hAeq u] with ω h1 h2
      rw [h1, h2, bracketProcess_def, bracketProcess_def, min_assoc, min_self]
    have hi (u : ℝ≥0) : Integrable (fun ω ↦ M u ω ^ 2 - A u ω) μ := by
      refine (Integrable.sub ((Lp.memLp _).integrable_sq) ?_).congr (h u).symm
      rw [bracketProcess_eq T hBmeas φ (min_le_right u T)]
      exact PointwiseBracket.integrable_bracketRep T hBmeas φ (min_le_right u T)
    refine (condExp_sup_nulls ((natFiltration hBmeas).le s) (hi t)).trans ?_
    refine (condExp_congr_ae (h t)).trans (EventuallyEq.trans ?_ (h s).symm)
    rcases le_total s T with hs | hs
    · rw [min_eq_left hs]
      exact condExp_sq_sub_bracket hB T hBmeas φ (le_min hst hs) (min_le_right _ _)
    · rw [min_eq_right hs, min_eq_right (hs.trans hst)]
      refine condExp_of_aestronglyMeasurable' ((natFiltration hBmeas).le s) ?_ ?_
      · have h1 : AEStronglyMeasurable[natFiltration hBmeas s]
            (itoProcessCLM hB T T hBmeas φ : Ω → ℝ) μ := by
          obtain ⟨g, hg, hfg⟩ := itoProcessCLM_aeStronglyMeasurable hB T T hBmeas φ
          exact ⟨g, hg.mono ((natFiltration hBmeas).mono hs), hfg⟩
        exact (h1.pow 2).sub ((bracketProcess_adapted T hBmeas φ T).mono
          ((natFiltration hBmeas).mono hs) le_rfl).stronglyMeasurable.aestronglyMeasurable
      · have := hi T
        refine this.congr ((h T).trans ?_)
        rw [min_self]
  refine ⟨M, A, ⟨{ adapted := hAad, continuous := hAc, zero := hA0, mono := hAmono },
    hMA⟩, hMm, hMc, fun ω ↦ ?_, hMeq, hAeq⟩
  simp only [hM, min_eq_left (zero_le (a := T)), sub_self]

omit hB hBcont in
/-- A continuous process equal to `bracketProcess` at each time equals it at all times, almost
surely. -/
theorem ae_forall_eq_bracketProcess {A : ℝ≥0 → Ω → ℝ} (hAc : ∀ ω, Continuous fun t ↦ A t ω)
    (hAeq : ∀ t, A t =ᵐ[μ] bracketProcess (μ := μ) T hBmeas φ t) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ φ (s, ω) ^ 2) (Ioc 0 T) timeMeasure ∧
      ∀ t, A t ω = bracketProcess (μ := μ) T hBmeas φ t ω := by
  have hsq : Integrable (fun z ↦ (φ z) ^ 2) (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
    (Lp.memLp φ).integrable_sq
  have hsec : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ φ (s, ω) ^ 2) (Ioc 0 T) timeMeasure :=
    (integrable_of_integrable_trim _ hsq).prod_left_ae
  have hQ : ∀ᵐ ω ∂μ, ∀ n : ℕ, A (TopologicalSpace.denseSeq ℝ≥0 n) ω
      = bracketProcess (μ := μ) T hBmeas φ (TopologicalSpace.denseSeq ℝ≥0 n) ω :=
    ae_all_iff.2 fun n ↦ hAeq _
  filter_upwards [hsec, hQ] with ω h1 h2
  have hc : Continuous fun t ↦ bracketProcess (μ := μ) T hBmeas φ t ω :=
    continuous_setIntegral_Ioc_min_timeMeasure h1
  exact ⟨h1, fun t ↦ congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0)
    (hAc ω) hc (by rintro _ ⟨n, rfl⟩; exact h2 n)) t⟩

/-- **The realised quadratic variation of an Itô integral** converges to `∫ φ² ds`, uniformly on
`[0, S]` in probability, along the dyadic grids. -/
theorem tendsto_measure_sqSum_itoProcess [μ.IsComplete] :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧
      (∀ t, M t =ᵐ[μ] itoProcessCLM hB T (min t T) hBmeas φ) ∧
      ∀ (S : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n ↦ μ {ω | ∃ t ≤ S,
        ε ≤ |sqSum M (fun k ↦ min (dyadicNode S n k) t) (2 ^ n) ω
          - bracketProcess (μ := μ) T hBmeas φ t ω|}) atTop (𝓝 0) := by
  obtain ⟨M, A, hA, hM, hMc, hM0, hMeq, hAeq⟩ :=
    exists_isBracket_itoProcess hB T hBmeas hBcont φ
  have : (augFiltration (μ := μ) hBmeas).IsComplete μ := isComplete_augFiltration hBmeas
  refine ⟨M, hMc, hMeq, fun S ε hε ↦ ?_⟩
  have h := (hA.isLocalBracket hMc).tendsto_measure_sqSum
    (Locally.of_prop ⟨hM, fun ω ↦ (hMc ω).isCadlag⟩) hM.stronglyAdapted hMc hM0 S hε
  have hae := ae_forall_eq_bracketProcess T hBmeas φ (fun ω ↦ hA.continuous ω) hAeq
  refine h.congr fun n ↦ measure_congr ?_
  filter_upwards [hae] with ω hω
  simp only [hω.2]

/-! ### Convergence in `L¹` -/

omit hB hBcont in
/-- **The realised quadratic variation converges in `L¹`** to the bracket, at any time `S`, along
the dyadic grids, for a square-integrable continuous martingale started at `0`. The sums are
nonnegative with mean `E[A_S]` on every grid, so convergence in probability upgrades by
Scheffé's lemma. -/
theorem IsBracket.tendsto_integral_abs_sqSum_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {M A : ℝ≥0 → Ω → ℝ} (hA : IsBracket 𝓕 P M A)
    (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (S : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, |sqSum M (dyadicNode S n) (2 ^ n) ω - A S ω| ∂P) atTop (𝓝 0) := by
  have hAi (t : ℝ≥0) : Integrable (A t) P := hA.integrable (hL2 t).integrable_sq
  have hinc (n k : ℕ) : Integrable (fun ω ↦
      (M (dyadicNode S n (k + 1)) ω - M (dyadicNode S n k) ω) ^ 2) P :=
    ((hL2 _).sub (hL2 _)).integrable_sq
  have hZi (n : ℕ) : Integrable (sqSum M (dyadicNode S n) (2 ^ n)) P :=
    integrable_finsetSum _ fun k _ ↦ hinc n k
  have hmean (n : ℕ) : ∫ ω, sqSum M (dyadicNode S n) (2 ^ n) ω ∂P = ∫ ω, A S ω ∂P := by
    have h (k : ℕ) : ∫ ω, (M (dyadicNode S n (k + 1)) ω - M (dyadicNode S n k) ω) ^ 2 ∂P
        = ∫ ω, A (dyadicNode S n (k + 1)) ω ∂P - ∫ ω, A (dyadicNode S n k) ω ∂P := by
      have := hA.integral_mul_sq_increment hM hL2 (dyadicNode_mono S n k.le_succ)
        (Y := fun _ ↦ 1) stronglyMeasurable_const (C := 1) (fun _ ↦ by simp)
      simp only [one_mul] at this
      rw [this, integral_sub (hAi _) (hAi _)]
    have hA0 : ∫ ω, A 0 ω ∂P = 0 := by simp [hA.zero]
    simp only [sqSum]
    rw [integral_finsetSum _ fun k _ ↦ hinc n k]
    simp only [h]
    rw [Finset.sum_range_sub fun k ↦ ∫ ω, A (dyadicNode S n k) ω ∂P, dyadicNode_top,
      dyadicNode_zero, hA0, sub_zero]
  have hprob : TendstoInMeasure P (fun n ↦ sqSum M (dyadicNode S n) (2 ^ n)) atTop (A S) := by
    refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
    have h := (hA.isLocalBracket hc).tendsto_measure_sqSum
      (Locally.of_prop ⟨hM, fun ω ↦ (hc ω).isCadlag⟩) hM.stronglyAdapted hc h0 S hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω hω ↦ ⟨S, le_rfl, ?_⟩
    have e : sqSum M (fun k ↦ min (dyadicNode S n k) S) (2 ^ n) ω
        = sqSum M (dyadicNode S n) (2 ^ n) ω := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk
      simp only [min_eq_left (dyadicNode_le (T := S) (Nat.succ_le_of_lt hk')),
        min_eq_left (dyadicNode_le (T := S) hk'.le)]
    rw [e]
    exact hω
  -- along any subsequence, a further one converges almost surely
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, -, hae⟩ := (show TendstoInMeasure P
      (fun n ↦ sqSum M (dyadicNode S (ns n)) (2 ^ ns n)) atTop (A S) from
    fun ε hε ↦ (hprob ε hε).comp hns).exists_seq_tendsto_ae
  exact ⟨ms, tendsto_integral_abs_sub_of_ae_tendsto (fun _ ↦ hZi _) (hAi S)
    (fun _ ↦ sqSum_nonneg _ _) (hA.nonneg S) (fun _ ↦ hmean _) hae⟩

/-- **For every `φ ∈ L²`, `∑ (ΔM)² → ∫₀^{S∧T} φ² ds` in `L¹`** along the dyadic grids of
`[0, S]`, where `M` is the continuous version of `∫ φ dB`. -/
theorem tendsto_integral_abs_sqSum_itoProcess [μ.IsComplete] :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧
      (∀ t, M t =ᵐ[μ] itoProcessCLM hB T (min t T) hBmeas φ) ∧
      ∀ S : ℝ≥0, Tendsto (fun n ↦ ∫ ω, |sqSum M (dyadicNode S n) (2 ^ n) ω
        - bracketProcess (μ := μ) T hBmeas φ S ω| ∂μ) atTop (𝓝 0) := by
  obtain ⟨M, A, hA, hM, hMc, hM0, hMeq, hAeq⟩ :=
    exists_isBracket_itoProcess hB T hBmeas hBcont φ
  have : (augFiltration (μ := μ) hBmeas).IsComplete μ := isComplete_augFiltration hBmeas
  refine ⟨M, hMc, hMeq, fun S ↦ ?_⟩
  have hL2 (t : ℝ≥0) : MemLp (M t) 2 μ := (Lp.memLp _).ae_eq (hMeq t).symm
  refine (hA.tendsto_integral_abs_sqSum_sub hM hL2 hMc hM0 S).congr fun n ↦
    integral_congr_ae ?_
  filter_upwards [hAeq S] with ω hω
  rw [hω]

/-! ### Agreement with the integral against an Itô integral -/

variable {M A : ℝ≥0 → Ω → ℝ}

omit hB hBcont in
/-- **The Doléans measure of an Itô integral** is `φ² dt dP`: on the predictable sets of the
Brownian filtration it is `bracketMeasure`. -/
theorem trim_doleans_itoProcess (hA : IsBracket (augFiltration (μ := μ) hBmeas) μ M A)
    (hAeq : ∀ t, A t =ᵐ[μ] bracketProcess (μ := μ) T hBmeas φ t)
    (hle : (natFiltration (mΩ := mΩ) hBmeas).predictable
      ≤ (augFiltration (μ := μ) hBmeas).predictable) :
    (hA.doleans T μ).trim hle = bracketMeasure (μ := μ) T hBmeas φ := by
  refine @Measure.ext _ (natFiltration (mΩ := mΩ) hBmeas).predictable _ _ fun S hS ↦ ?_
  have hφm : Measurable[(natFiltration (mΩ := mΩ) hBmeas).predictable] (φ : ℝ≥0 × Ω → ℝ) :=
    (Lp.stronglyMeasurable φ).measurable
  have hS' : @MeasurableSet (ℝ≥0 × Ω) Prod.instMeasurableSpace S :=
    (natFiltration (mΩ := mΩ) hBmeas).predictable_le_prod S hS
  have hf : Measurable (S.indicator fun z ↦ ‖φ z‖ₑ ^ 2) :=
    ((hφm.mono (natFiltration (mΩ := mΩ) hBmeas).predictable_le_prod le_rfl).eNorm.pow_const
      2).indicator hS'
  have hfm : Measurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      fun z ↦ ‖φ z‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration (mΩ := mΩ) hBmeas).predictable
    exact hφm.eNorm.pow_const 2
  have key (ν : Measure (ℝ≥0 × Ω)) :
      ((ν.trim (natFiltration (mΩ := mΩ) hBmeas).predictable_le_prod).withDensity
        fun z ↦ ‖φ z‖ₑ ^ 2) S = ∫⁻ z, S.indicator (fun z ↦ ‖φ z‖ₑ ^ 2) z ∂ν := by
    rw [withDensity_apply _ hS,
      setLIntegral_trim (natFiltration (mΩ := mΩ) hBmeas).predictable_le_prod
        hfm hS,
      lintegral_indicator hS']
  have e : bracketMeasure (μ := μ) T hBmeas φ S
      = ∫⁻ z, S.indicator (fun z ↦ ‖φ z‖ₑ ^ 2) z ∂(timeMeasureT T).prod μ :=
    key ((timeMeasureT T).prod μ)
  rw [trim_measurableSet_eq _ hS, hA.doleans_apply T (hle S hS), e,
    lintegral_prod_symm _ hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_forall_eq_bracketProcess T hBmeas φ (fun ω ↦ hA.continuous ω) hAeq]
    with ω ⟨hint, hω⟩
  have hsec : MeasurableSet ((fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' S) := measurable_prodMk_right hS'
  have hg : Measurable fun u : ℝ≥0 ↦ ‖φ (u, ω)‖ₑ ^ 2 :=
    ((hφm.mono (natFiltration (mΩ := mΩ) hBmeas).predictable_le_prod le_rfl).comp
      measurable_prodMk_right).eNorm.pow_const 2
  have e : hA.pathMeasure T ω = (timeMeasureT T).withDensity fun u ↦ ‖φ (u, ω)‖ₑ ^ 2 := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    have hsub : Ioc 0 (min x T) = Iic x ∩ Ioc 0 T := by
      ext u
      simp only [mem_Ioc, le_min_iff, mem_inter_iff, mem_Iic]
      tauto
    have hi : IntegrableOn (fun u ↦ φ (u, ω) ^ 2) (Ioc 0 (min x T)) timeMeasure :=
      hint.mono_set (Ioc_subset_Ioc_right (min_le_right _ _))
    have he (u : ℝ≥0) : ‖φ (u, ω)‖ₑ ^ 2 = ENNReal.ofReal (φ (u, ω) ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [IsCadlagIncreasing.pathMeasure_Iic, withDensity_apply _ measurableSet_Iic, timeMeasureT,
      Measure.restrict_restrict measurableSet_Iic, ← hsub]
    simp only [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun u ↦ sq_nonneg _),
      hω (min x T), bracketProcess_def, min_eq_left (min_le_right x T), bracketRep]
  rw [e, withDensity_apply _ hsec, ← lintegral_indicator hsec]
  rfl

omit hBcont in
/-- **The integral against a continuous Itô integral is the integral against it** of
`ItoIntegralAgainstMartingale`: for `ψ ∈ L²(φ² dt dP)`,
`∫₀ᵀ ψ dM = itoIntegralAgainstCLM ψ`. -/
theorem integralCLM_itoProcess (hA : IsBracket (augFiltration (μ := μ) hBmeas) μ M A)
    (hM : Martingale M (augFiltration (μ := μ) hBmeas) μ) (hL2 : ∀ t, MemLp (M t) 2 μ)
    (hMeq : ∀ t, M t =ᵐ[μ] itoProcessCLM hB T (min t T) hBmeas φ)
    (hAeq : ∀ t, A t =ᵐ[μ] bracketProcess (μ := μ) T hBmeas φ t)
    (ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T hBmeas φ))
    (H : Lp ℝ 2 (hA.doleans T μ)) (hH : ⇑H =ᵐ[hA.doleans T μ] ⇑ψ) :
    hA.integralCLM hL2 T H = itoIntegralAgainstCLM hB T hBmeas φ ψ := by
  have hle : (natFiltration (mΩ := mΩ) hBmeas).predictable
      ≤ (augFiltration (μ := μ) hBmeas).predictable := by
    rw [← generateFrom_predictableRect (natFiltration hBmeas)]
    refine MeasurableSpace.generateFrom_le ?_
    rintro S (⟨F, hF, rfl⟩ | ⟨a, b, -, F, hF, rfl⟩)
    · exact measurableSet_predictable_singleton_bot_prod
        ((le_sup_left : natFiltration hBmeas ⊥ ≤ augFiltration (μ := μ) hBmeas ⊥) _ hF)
    · exact measurableSet_predictable_Ioc_prod a b
        ((le_sup_left : natFiltration hBmeas a ≤ augFiltration (μ := μ) hBmeas a) _ hF)
  have htrim := trim_doleans_itoProcess T hBmeas φ hA hAeq hle
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  have : IsFiniteMeasure (bracketMeasure (μ := μ) T hBmeas φ) :=
    htrim ▸ inferInstance
  have hν : ∀ᵐ z ∂bracketMeasure (μ := μ) T hBmeas φ, z.1 ∈ Ioc 0 T := by
    rw [bracketMeasure_eq, sqWeight]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact ae_fst_mem_Ioc_trimMeasureT (μ := μ) T (natFiltration hBmeas)
  have hdense : DenseRange (simpleAssemblyOfMeasure T (natFiltration hBmeas)
      (bracketMeasure (μ := μ) T hBmeas φ)) :=
    (dense_span_rectangles T _ _ hν).mono fun _ hf ↦
      LinearMap.mem_range.1 <| Submodule.span_le.2
        (by rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩; exact LinearMap.mem_range_self _ _) hf
  have happ (n : ℕ) : ∃ V : TBoundedSP T (natFiltration hBmeas),
      ‖ψ - simpleAssemblyOfMeasure T _ (bracketMeasure (μ := μ) T hBmeas φ) V‖ < (1 / 2) ^ n := by
    obtain ⟨V, hV⟩ := hdense.exists_dist_lt ψ (ε := (1 / 2) ^ n) (by positivity)
    exact ⟨V, by rwa [dist_eq_norm] at hV⟩
  choose V hV using happ
  set S : ℕ → Lp ℝ 2 (bracketMeasure (μ := μ) T hBmeas φ) :=
    fun n ↦ simpleAssemblyOfMeasure T _ _ (V n) with hS
  have hSψ : Tendsto S atTop (𝓝 ψ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sub_rev _ _).le.trans (hV n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  -- the same simple processes over the augmented filtration
  set W : ℕ → TBoundedSP T (augFiltration (μ := μ) hBmeas) := fun n ↦
    ⟨{ valueBot := (V n).val.valueBot
       value := (V n).val.value
       le_of_mem_support_value := (V n).val.le_of_mem_support_value
       measurable_valueBot := (V n).val.measurable_valueBot.mono le_sup_left le_rfl
       measurable_value' := fun p hp ↦
         ((V n).val.measurable_value' p hp).mono le_sup_left le_rfl
       bounded_valueBot := (V n).val.bounded_valueBot
       bounded_value := (V n).val.bounded_value }, (V n).property⟩ with hW
  have hWu (n : ℕ) : Function.uncurry ⇑(W n).val = Function.uncurry ⇑(V n).val := rfl
  set S' : ℕ → Lp ℝ 2 (hA.doleans T μ) :=
    fun n ↦ simpleAssemblyOfMeasure T _ (hA.doleans T μ) (W n) with hS'
  have hS'H : Tendsto S' atTop (𝓝 H) := by
    have hnorm (n : ℕ) : ‖S' n - H‖ = ‖S n - ψ‖ := by
      have hm : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
          (Function.uncurry ⇑(V n).val - ⇑ψ) :=
        by
          have hv : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
              (Function.uncurry ⇑(V n).val) := (V n).val.isStronglyPredictable
          exact hv.sub (Lp.stronglyMeasurable ψ)
      have e1 : ⇑(S' n - H) =ᵐ[hA.doleans T μ] Function.uncurry ⇑(V n).val - ⇑ψ := by
        filter_upwards [Lp.coeFn_sub (S' n) H,
          coeFn_simpleAssemblyOfMeasure T _ (hA.doleans T μ) (W n), hH] with z h1 h2 h3
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3, hWu]
      have e2 : ⇑(S n - ψ) =ᵐ[bracketMeasure (μ := μ) T hBmeas φ]
          Function.uncurry ⇑(V n).val - ⇑ψ := by
        filter_upwards [Lp.coeFn_sub (S n) ψ, coeFn_simpleAssemblyOfMeasure T
          (natFiltration hBmeas) (bracketMeasure (μ := μ) T hBmeas φ) (V n)] with z h1 h2
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
      have h := eLpNorm_trim (μ := hA.doleans T μ) (p := 2) hle hm
      rw [htrim] at h
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae e1, eLpNorm_congr_ae e2, h]
    exact tendsto_iff_norm_sub_tendsto_zero.2
      ((tendsto_iff_norm_sub_tendsto_zero.1 hSψ).congr fun n ↦ (hnorm n).symm)
  refine tendsto_nhds_unique (((hA.integralCLM hL2 T).continuous.tendsto H).comp hS'H)
    ((((itoIntegralAgainstCLM hB T hBmeas φ).continuous.tendsto ψ).comp hSψ).congr fun n ↦ ?_)
  refine Lp.ext ((itoIntegralAgainst_simpleProcess (hB := hB) T hBmeas φ (V n)).trans (.symm ?_))
  have hMp : ∀ᵐ ω ∂μ, ∀ p ∈ (V n).val.value.support,
      (min p.2 T = p.2 ∧ min p.1 T = p.1) ∧ M p.2 ω = itoProcessCLM hB T p.2 hBmeas φ ω
        ∧ M p.1 ω = itoProcessCLM hB T p.1 hBmeas φ ω := by
    refine (Finset.eventually_all _).2 fun p hp ↦ ?_
    have h2 : min p.2 T = p.2 := min_eq_left ((V n).property p hp)
    have h1 : min p.1 T = p.1 :=
      min_eq_left (((V n).val.le_of_mem_support_value p hp).trans ((V n).property p hp))
    have e2 := hMeq p.2
    have e1 := hMeq p.1
    rw [h2] at e2
    rw [h1] at e1
    filter_upwards [e1, e2] with ω a b
    exact ⟨⟨h2, h1⟩, b, a⟩
  filter_upwards [hA.integralCLM_simple hM hL2 T (W n), hMp] with ω h1 h2
  change (hA.integralCLM hL2 T (S' n) : Ω → ℝ) ω = _
  rw [h1, simpleIntegral_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨⟨m2, m1⟩, a, b⟩ := h2 p hp
  rw [m2, m1, a, b]

end MathFinLib
