/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormula
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral
public import MathFinLib.Probability.Analysis.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.Order.WithTop

/-!
# The stochastic term of Itô's formula: true gradient and local martingale property

`ito_formula_localState_contDiff` identifies the stochastic term of Itô's formula for a `C²`
function of `localState` as a limit of integrals of cut-off gradients.  Here it is identified with
the sum of the local Itô integrals of `∂ᵢf(Y) bᵢⱼ`, with the uncut gradient.  On a filtration
whose initial σ-algebra contains the `μ`-null sets, that integrand has a predictable version with
continuous paths, and a finite sum of local integrals has a version that is a continuous local
martingale.  Every Brownian family has such a filtration, by adding the null sets, and an Itô
process written with `L²` kernels is a `localState`.

The null sets are needed because `PathwiseSquareIntegrable` asks for finite energy on every path,
while the state has continuous paths only almost surely.

## Main results

* `exists_continuous_version`, `exists_continuous_version_itoContinuousMod`: adapted continuous
  versions on a filtration with the null sets at time zero.
* `exists_continuous_version_of_forall`: continuous versions on each `[0, n]` give one on `[0, ∞)`.
* `tendstoInMeasure_localItoMod`: the local integral is continuous along integrands that converge
  pointwise and are uniformly bounded up to a localizing sequence.
* `exists_isLocalMartingale_sum_localItoMod`
* `exists_gradient_localState`, `ito_formula_localState_gradient`
* `ae_eq_localState_of_itoProcFrom`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

Itô formula, local martingale, localisation, stochastic integral, MSC 60H05, MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.CommonCovariation
  MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonContinuous
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation exists_nullsAlg_of_ae
  continuous_indicator_min)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

omit [IsProbabilityMeasure μ] in
/-- An adapted process with almost surely continuous paths on `[0,T]` has an adapted version with
every path continuous, provided the initial σ-algebra contains the `μ`-null sets. -/
theorem exists_continuous_version (h0 : nullsAlg mΩ μ ≤ ℱ 0) {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    ∃ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ Z ∧ (∀ ω, Continuous fun t ↦ Z t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω = X t ω := by
  obtain ⟨G, hG, hGc, hGgood⟩ := exists_nullsAlg_of_ae (μ := μ) hc
  refine ⟨fun t ↦ G.indicator (X (min t T)), fun t ↦ ?_,
    continuous_indicator_min hGgood, ?_⟩
  · exact ((hX (min t T)).mono (ℱ.mono (min_le_left t T))).indicator
      (ℱ.mono (zero_le (a := t)) _ (h0 _ hG))
  · have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by rw [ae_iff]; exact hGc
    filter_upwards [hGae] with ω hω t ht
    rw [Set.indicator_of_mem hω, min_eq_left ht]

omit [IsProbabilityMeasure μ] in
/-- Continuous versions on each `[0, n]` glue to a continuous version on `[0, ∞)`. -/
theorem exists_continuous_version_of_forall (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {Y : ℝ≥0 → Ω → ℝ}
    (h : ∀ n : ℕ, ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ ω, N 0 ω = 0) ∧ ∀ t ≤ (n : ℝ≥0), N t =ᵐ[μ] Y t) :
    ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ ω, N 0 ω = 0) ∧ ∀ t, N t =ᵐ[μ] Y t := by
  choose N hNa hNc hN0 hNY using h
  have hagree : ∀ᵐ ω ∂μ, ∀ n m : ℕ, n ≤ m → ∀ t ≤ (n : ℝ≥0), N n t ω = N m t ω := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ ?_
    by_cases hnm : n ≤ m
    · have h := ae_forall_eq_of_continuousOn (n : ℝ≥0)
        (ae_of_all _ fun ω ↦ (hNc n ω).continuousOn) (ae_of_all _ fun ω ↦ (hNc m ω).continuousOn)
        fun t ht ↦ (hNY n t ht).trans (hNY m t (ht.trans (by exact_mod_cast hnm))).symm
      exact h.mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun ω h ↦ absurd h hnm
  obtain ⟨G, hG, hGc, hGgood⟩ := exists_nullsAlg_of_ae hagree
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by rw [ae_iff]; exact hGc
  refine ⟨fun t ↦ G.indicator (N ⌈t⌉₊ t), fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_⟩
  · exact (hNa ⌈t⌉₊ t).indicator (ℱ.mono (zero_le (a := t)) _ (h0 _ hG))
  · by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
      refine ((hNc (⌈t₀⌉₊ + 1) ω).continuousAt (x := t₀)).congr ?_
      have hlt : t₀ < ((⌈t₀⌉₊ + 1 : ℕ) : ℝ≥0) :=
        (Nat.le_ceil t₀).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact (hGgood ω hω ⌈t⌉₊ (⌈t₀⌉₊ + 1) (Nat.ceil_le.2 (le_of_lt ht)) t (Nat.le_ceil t)).symm
    · simp only [indicator_of_notMem hω]
      exact continuous_const
  · by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω, hN0]
    · simp only [indicator_of_notMem hω]
  · filter_upwards [hGae, hNY ⌈t⌉₊ t (Nat.le_ceil t)] with ω h1 h2
    rw [indicator_of_mem h1, h2]

/-- **The continuous Itô integral has an adapted continuous version on the completed
filtration.** `itoContinuousMod` has continuous paths only almost surely; the version has them on
every path and agrees with it at all times of `[0,T]`, almost surely. -/
theorem exists_continuous_version_itoContinuousMod {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∃ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted (nullAugmentation ℱ μ) Z ∧
      (∀ ω, Continuous fun t ↦ Z t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω = itoContinuousMod T hB.measurable_eval φ t ω :=
  exists_continuous_version le_sup_right
    (fun t ↦ ((itoContinuousMod_isStronglyPredictable hB T hB.measurable_eval hBc φ
      ).stronglyAdapted t).mono (le_sup_left : ℱ t ≤ nullAugmentation ℱ μ t))
    (itoContinuousMod_continuousOn hB T hB.measurable_eval hBc φ)

/-- Stopping times, capped at `T`, up to which a continuous adapted process is bounded and which
almost surely reach `T`. -/
theorem exists_isStop_abs_le {E : ℝ≥0 → Ω → ℝ} (hE : StronglyAdapted ℱ E)
    (hEc : ∀ ω, Continuous fun t ↦ E t ω) (T : ℝ≥0) :
    ∃ τ : ℕ → Ω → ℝ≥0, (∀ N, IsStop ℱ (τ N)) ∧ (∀ N ω, τ N ω ≤ T) ∧
      (∀ N ω s, 0 < s → s ≤ τ N ω → |E s ω| ≤ N) ∧ ∀ ω, ∀ᶠ N in atTop, τ N ω = T := by
  refine ⟨fun N ω ↦ (min (T : WithTop ℝ≥0) (MathFinLib.exitTime E N ω)).untopA,
    fun N ↦ isStop_cap (MathFinLib.isStoppingTime_exitTime_of_measurable
      (fun t ↦ (hE t).measurable) hEc N) T, fun N ω ↦ ?_, fun N ω s hs0 hs ↦ ?_, fun ω ↦ ?_⟩
  · refine WithTop.coe_le_coe.mp ?_
    rw [MathFinLib.coe_untopA_min]
    exact min_le_left _ _
  · refine MathFinLib.abs_le_N_of_le_exitTime hEc hs0 ?_
    have h := WithTop.coe_le_coe.mpr hs
    rw [MathFinLib.coe_untopA_min, le_min_iff] at h
    exact h.2
  · have h := (WithTop.tendsto_nhds_top_iff _).mp (MathFinLib.exitTime_tendsto_top hEc ω) T
    filter_upwards [h] with N hN
    refine WithTop.coe_injective ?_
    rw [MathFinLib.coe_untopA_min, min_eq_left hN.le]

/-- **Continuity of the local integral in probability.** Let the integrands `σ n` converge
pointwise to `σ₀` on `(0,T]` and be bounded, uniformly in `n`, up to stopping times that almost
surely reach `T`. Then their local integrals at each time converge in probability. -/
theorem tendstoInMeasure_localItoMod {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {σ : ℕ → ℝ≥0 → Ω → ℝ} {σ₀ : ℝ≥0 → Ω → ℝ}
    (hσ : ∀ n, PathwiseSquareIntegrable ℱ T (σ n)) (hσ₀ : PathwiseSquareIntegrable ℱ T σ₀)
    {τ : ℕ → Ω → ℝ≥0} (hτ : ∀ N, IsStop ℱ (τ N)) (hτle : ∀ N ω, τ N ω ≤ T)
    (hτT : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, τ N ω = T)
    (hbound : ∀ N : ℕ, ∃ C : ℝ, ∀ n t ω, 0 < t → t ≤ τ N ω → |σ n t ω| ≤ C)
    (hlim : ∀ t ω, 0 < t → t ≤ T → Tendsto (fun n ↦ σ n t ω) atTop (𝓝 (σ₀ t ω)))
    {t : ℝ≥0} (ht : t ≤ T) :
    TendstoInMeasure μ (fun n ↦ localItoMod hB (hσ n) t) atTop (localItoMod hB hσ₀ t) := by
  let ν := trimMeasureT (μ := μ) T ℱ
  -- the kernels stopped at `τ N`
  have key (N : ℕ) : ∃ (φ : ℕ → Lp ℝ 2 ν) (ψ : Lp ℝ 2 ν), Tendsto φ atTop (𝓝 ψ) ∧
      (∀ n, ∀ᵐ ω ∂μ, τ N ω = T → localItoMod hB (hσ n) t ω =
        itoContinuousMod T hB.measurable_eval (φ n) t ω) ∧
      ∀ᵐ ω ∂μ, τ N ω = T → localItoMod hB hσ₀ t ω =
        itoContinuousMod T hB.measurable_eval ψ t ω := by
    obtain ⟨C, hC⟩ := hbound N
    set A : Set (ℝ≥0 × Ω) := stochInterval (τ N) ∩ Set.Ioi 0 ×ˢ Set.univ with hA
    have hAm : MeasurableSet[ℱ.predictable] A :=
      (measurableSet_stochInterval (hτ N)).inter
        (measurableSet_predictable_Ioi_prod (@MeasurableSet.univ Ω (ℱ 0)))
    have hmem (p : ℝ≥0 × Ω) : p ∈ A ↔ p.1 ≤ τ N p.2 ∧ 0 < p.1 := by
      simp [hA, stochInterval]
    have hsm {u : ℝ≥0 → Ω → ℝ} (hu : PathwiseSquareIntegrable ℱ T u) :
        StronglyMeasurable[ℱ.predictable] (A.indicator (Function.uncurry u)) :=
      StronglyMeasurable.indicator hu.predictable hAm
    have hb (n : ℕ) (p : ℝ≥0 × Ω) : ‖A.indicator (Function.uncurry (σ n)) p‖ ≤ |C| := by
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
        exact (hC n p.1 p.2 ((hmem p).1 hp).2 ((hmem p).1 hp).1).trans (le_abs_self C)
      · rw [Set.indicator_of_notMem hp, norm_zero]
        exact abs_nonneg C
    have hl (p : ℝ≥0 × Ω) : Tendsto (fun n ↦ A.indicator (Function.uncurry (σ n)) p) atTop
        (𝓝 (A.indicator (Function.uncurry σ₀) p)) := by
      by_cases hp : p ∈ A
      · simp only [Set.indicator_of_mem hp]
        exact hlim p.1 p.2 ((hmem p).1 hp).2 (((hmem p).1 hp).1.trans (hτle N p.2))
      · simp only [Set.indicator_of_notMem hp]
        exact tendsto_const_nhds
    have hmp (n : ℕ) : MemLp (A.indicator (Function.uncurry (σ n))) 2 ν :=
      MemLp.of_bound ((hsm (hσ n)).mono le_rfl).aestronglyMeasurable |C| (ae_of_all _ (hb n))
    have hm₀ : MemLp (A.indicator (Function.uncurry σ₀)) 2 ν :=
      MemLp.of_bound (hsm hσ₀).aestronglyMeasurable |C| (ae_of_all _ fun p ↦
        le_of_tendsto (hl p).norm (Eventually.of_forall fun n ↦ hb n p))
    have hL : Tendsto (fun n ↦ (hmp n).toLp _) atTop (𝓝 (hm₀.toLp _)) := by
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmp _ hm₀).mpr
      exact MathFinLib.tendsto_eLpNorm_sub_of_dominated_convergence ENNReal.ofNat_ne_top _
        (fun n ↦ (hmp n).aestronglyMeasurable) (memLp_const |C|) (fun n ↦ ae_of_all _ (hb n))
        (ae_of_all _ hl)
    have hloc {u : ℝ≥0 → Ω → ℝ} (hu : PathwiseSquareIntegrable ℱ T u)
        (hv : MemLp (A.indicator (Function.uncurry u)) 2 ν) :
        ∀ᵐ ω ∂μ, τ N ω = T → localItoMod hB hu t ω =
          itoContinuousMod T hB.measurable_eval (hv.toLp _) t ω := by
      have hv' : PathwiseSquareIntegrable ℱ T (fun s ω ↦ A.indicator (Function.uncurry u) (s, ω)) :=
        { predictable := hsm hu
          integrable_sq := fun ω ↦ by
            have hmeas : Measurable fun s : ℝ≥0 ↦ (s, ω) := measurable_prodMk_right
            refine (hu.integrable_sq ω).mono'
              ((((hsm hu).mono ℱ.predictable_le_prod).comp_measurable hmeas).pow 2
                ).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_le_sq.mpr (by
              simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using
                norm_indicator_le_norm_self (Function.uncurry u) (s, ω)) }
      have hEq : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 T, s ≤ τ N ω →
          u s ω = A.indicator (Function.uncurry u) (s, ω) :=
        ae_of_all _ fun ω s hs hsτ ↦
          (Set.indicator_of_mem ((hmem (s, ω)).2 ⟨hsτ, hs.1⟩) (Function.uncurry u)).symm
      filter_upwards [localItoMod_eq_until hB hBc hu hv' (hτ N) hEq,
        localItoMod_eq_continuousMod hB hBc hv' (hv.toLp _) hv.coeFn_toLp] with ω h₁ h₂ hω
      exact (h₁ t ht (hω ▸ ht)).trans (h₂ t ht)
    exact ⟨_, _, hL, fun n ↦ hloc (hσ n) (hmp n), hloc hσ₀ hm₀⟩
  -- the event where the stop has not reached the horizon is small
  have hbad : Tendsto (fun N ↦ μ {ω | τ N ω ≠ T}) atTop (𝓝 0) := by
    have hm (N : ℕ) : MeasurableSet {ω | τ N ω ≠ T} := by
      have : Measurable (τ N) := measurable_of_Iic fun r ↦ ℱ.le r _ (hτ N r)
      exact (this (measurableSet_singleton T)).compl
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      (A := (∅ : Set Ω)) MeasurableSet.empty hm (by
        filter_upwards [hτT] with ω hω
        filter_upwards [hω] with N hN
        simp [hN])
    simpa using h
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ENNReal.tendsto_atTop_zero.mpr fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hbad) (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨φ, ψ, hφ, hn, h₀⟩ := key N
  have hrep (χ : Lp ℝ 2 ν) := itoContinuousMod_modification hB T hB.measurable_eval hBc χ ht
  have hI := tendstoInMeasure_of_tendsto_Lp
    (((CommonProcessGeneral.itoProcessCLM hB T t).continuous.tendsto ψ).comp hφ)
  rw [tendstoInMeasure_iff_norm] at hI
  obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_atTop_zero.mp (hI ε hε)) (δ / 2)
    (ENNReal.half_pos hδ.ne')
  refine ⟨n₀, fun n hle ↦ ?_⟩
  refine (measure_mono_ae (t := {ω | τ N ω ≠ T} ∪ {ω | ε ≤ ‖CommonProcessGeneral.itoProcessCLM
    hB T t (φ n) ω - CommonProcessGeneral.itoProcessCLM hB T t ψ ω‖}) ?_).trans ?_
  · filter_upwards [hn n, h₀, hrep (φ n), hrep ψ] with ω h₁ h₂ h₃ h₄ (h : ε ≤ _)
    by_cases hω : τ N ω = T
    · exact Or.inr (show ε ≤ _ by rwa [← h₃, ← h₄, ← h₁ hω, ← h₂ hω])
    · exact Or.inl hω
  · exact (measure_union_le _ _).trans
      ((add_le_add (hN N le_rfl) (hn₀ n hle)).trans_eq (ENNReal.add_halves δ))

/-- A finite sum of local Itô integrals has a version which is a continuous local martingale of
the supplied filtration, frozen after the horizon. -/
theorem exists_isLocalMartingale_sum_localItoMod (h0 : nullsAlg mΩ μ ≤ ℱ 0) {κ : Type*}
    [Fintype κ] {W σ : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsFilteredPreBrownian (W k) ℱ μ)
    (hWc : ∀ k ω, Continuous fun t ↦ W k t ω) (hσ : ∀ k, PathwiseSquareIntegrable ℱ T (σ k)) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      IsLocalMartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω = ∑ k, localItoMod (hW k) (hσ k) (min t T) ω := by
  choose Z hZa hZc hZ using fun k ↦ exists_continuous_version (T := T) (μ := μ) h0
    (X := localItoMod (hW k) (hσ k))
    (IsStronglyPredictable.stronglyAdapted
      (localItoMod_isStronglyPredictable (hW k) (hWc k) (hσ k)))
    (localItoMod_continuousOn (hW k) (hWc k) (hσ k))
  have hZae := ae_all_iff.mpr hZ
  have untopA_coe_min (u v : ℝ≥0) : (min (u : WithTop ℝ≥0) v).untopA = min u v := by
    rw [← WithTop.coe_min]
    rfl
  let X (k : κ) (t : ℝ≥0) : Ω → ℝ := Z k (min t T)
  have hXc (k : κ) (ω : Ω) : Continuous fun t ↦ X k t ω :=
    (hZc k ω).comp (continuous_id.min continuous_const)
  have hXa (k : κ) : StronglyAdapted ℱ (X k) := fun t ↦
    (hZa k (min t T)).mono (ℱ.mono (min_le_left t T))
  let M (t : ℝ≥0) (ω : Ω) : ℝ := ∑ k, X k t ω
  have hMc (ω : Ω) : Continuous fun t ↦ M t ω := continuous_finsetSum _ fun k _ ↦ hXc k ω
  have hMa : StronglyAdapted ℱ M := fun t ↦
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ hXa k t
  let E (t : ℝ≥0) (ω : Ω) : ℝ := ∑ k, energy T (σ k) t ω
  have hEa (t : ℝ≥0) : Measurable[ℱ t] (E t) :=
    Finset.measurable_sum _ fun k _ ↦ (energy_stronglyAdapted (hσ k) t).measurable
  have hEc (ω : Ω) : Continuous fun t ↦ E t ω :=
    continuous_finsetSum _ fun k _ ↦ energy_continuous (hσ k) ω
  have hτ : IsLocalizingSequence ℱ (fun N ↦ MathFinLib.exitTime E N) μ :=
    MathFinLib.isLocalizingSequence_exitTime_of_measurable hEa hEc
  refine ⟨M, hMc, hMa, ⟨_, hτ, fun N ↦ ⟨?_,
    isStable_isCadlag M (fun ω ↦ (hMc ω).isCadlag) _ (hτ.isStoppingTime N)⟩⟩, ?_⟩
  · let ρ (k : κ) (ω : Ω) : WithTop ℝ≥0 := (energyStop T (σ k) N ω : WithTop ℝ≥0)
    have hρ (k : κ) : IsStoppingTime ℱ (ρ k) := (isStop_energyStop (hσ k) N).isStoppingTime
    have hsa (k : κ) : StronglyAdapted ℱ (stoppedProcess (X k) (ρ k)) :=
      (StronglyAdapted.isStronglyProgressive_of_continuous (hXa k) (hXc k)
        ).stronglyAdapted_stoppedProcess (hρ k)
    have hmart (k : κ) : Martingale (stoppedProcess (X k) (ρ k)) ℱ μ := by
      refine (martingale_stoppedLocalItoMod (hW k) (hWc k) (hσ k) N).congr (hsa k) fun t ↦ ?_
      filter_upwards [hZae] with ω hω
      have h : min t (energyStop T (σ k) N ω) ≤ T :=
        (min_le_right _ _).trans (energyStop_le N ω)
      simp only [stoppedProcess, X, ρ]
      rw [untopA_coe_min, min_eq_left h, hω k _ h]
    have hsum : Martingale (fun t ω ↦ ∑ k, stoppedProcess (X k) (ρ k) t ω) ℱ μ := by
      have h : Martingale (∑ k, stoppedProcess (X k) (ρ k)) ℱ μ :=
        Finset.sum_induction _ (fun Y ↦ Martingale Y ℱ μ) (fun _ _ ↦ Martingale.add)
          (martingale_zero ℝ ℱ μ) fun k _ ↦ hmart k
      convert h using 1
      funext t ω
      simp only [Finset.sum_apply]
    refine MathFinLib.martingale_stoppedProcess_of_ae_eq (hτ.isStoppingTime N) hMa
      (fun ω ↦ (hMc ω).isCadlag.isRightContinuous) hsum (fun ω ↦ ?_)
      (ae_of_all _ fun ω hpos u hu ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    · refine (continuous_finsetSum _ fun k _ ↦ ?_).isCadlag.isRightContinuous
      exact (hXc k ω).comp (MathFinLib.continuous_untopA_min _)
    · have hE : energy T (σ k) u ω ≤ N := by
        have hEN := (le_abs_self _).trans (MathFinLib.abs_le_of_le_exitTime hEc hpos hu)
        refine le_trans ?_ hEN
        exact Finset.single_le_sum (f := fun k ↦ energy T (σ k) u ω)
          (fun j _ ↦ (energy_zero (T := T) (σ := σ j) ω).symm.le.trans
            (energy_monotone (hσ j) ω zero_le)) (Finset.mem_univ k)
      have hstop : min u T ≤ energyStop T (σ k) N ω :=
        le_energyStop_of_lt (hσ k) N (min_le_right _ _)
          (((energy_monotone (hσ k) ω (min_le_left u T)).trans hE).trans_lt (lt_add_one _))
      simp only [stoppedProcess, ρ, X]
      rw [untopA_coe_min]
      refine congrArg (fun s ↦ Z k s ω) ?_
      refine le_antisymm (le_min (le_min (min_le_left _ _) hstop) (min_le_right _ _)) ?_
      exact le_min (min_le_of_left_le (min_le_left _ _)) (min_le_right _ _)
  · filter_upwards [hZae] with ω hω t
    exact Finset.sum_congr rfl fun k _ ↦ hω k _ (min_le_right _ _)

section Formula
variable {ι J : Type*} [Finite ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}

/-- Integrands `f'ᵢ(s, Y_s) bᵢⱼ`, with `f'ᵢ` continuous in time and state, agree almost surely
on `[0,T]` with predictable processes of finite energy on every path. These are the integrands of
the stochastic term in Itô's formula, with `f'ᵢ = ∂ᵢf`. -/
theorem exists_gradient_localState (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f' : ι → ℝ × (ι → ℝ) → ℝ} (hf' : ∀ i, Continuous (f' i)) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    ∃ g : ι → J → ℝ≥0 → Ω → ℝ, (∀ i j, PathwiseSquareIntegrable ℱ T (g i j)) ∧
      ∀ᵐ ω ∂μ, ∀ i j, ∀ s ≤ T,
        g i j s ω = f' i ((s : ℝ), fun k ↦ Y k s ω) * b i j s ω := by
  intro hL Y
  have hY (i : ι) : ContProcess ℱ μ T (Y i) := localState_contProcess hB hBc hy ha haCont hL i
  choose Z hZa hZc hZ using fun i ↦ exists_continuous_version (T := T) (μ := μ) h0
    (X := Y i) (fun t ↦ ((hY i).adapted t).stronglyMeasurable) (hY i).cont
  refine ⟨fun i j s ω ↦ f' i ((s : ℝ), fun k ↦ Z k s ω) * b i j s ω, fun i j ↦ ?_, ?_⟩
  · refine PathwiseSquareIntegrable.ofContinuous (fun t ↦ ?_) (fun ω ↦ ?_)
    · let : MeasurableSpace Ω := ℱ t
      exact ((hf' i).measurable.comp (measurable_const.prodMk (Measurable.of_eval fun k ↦
        (hZa k t).measurable))).stronglyMeasurable.mul (hb i j t)
    · exact ((hf' i).comp (NNReal.continuous_coe.prodMk
        (continuous_pi fun k ↦ hZc k ω))).mul (hbCont i j ω)
  · filter_upwards [ae_all_iff.mpr hZ] with ω h i j s hs
    simp only [fun k ↦ h k s hs]

variable [Fintype ι] [DecidableEq ι]

/-- **Itô's formula with the true gradient.** For a `C²` function `f` of the state, the
stochastic term is the sum of the local Itô integrals of `∂ᵢf(Y) bᵢⱼ`. The formula holds for
every predictable family of finite pathwise energy that agrees almost surely with these
integrands; `exists_gradient_localState` provides one. -/
theorem ito_formula_localState_gradient (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {g : ι → J → ℝ≥0 → Ω → ℝ}
    (hg : ∀ i j, PathwiseSquareIntegrable ℱ T (g i j)) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ i j, ∀ s ≤ T, g i j s ω = pd f i (fun k ↦ Y k s ω) * b i j s ω) →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f (fun i ↦ Y i t ω) = f (fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
            * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
        + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) t ω := by
  intro hL Y hgEq
  have hY (i : ι) : ContProcess ℱ μ T (Y i) := localState_contProcess hB hBc hy ha haCont hL i
  choose Z hZa hZc hZ using fun i ↦ exists_continuous_version (T := T) (μ := μ) h0
    (X := Y i) (fun t ↦ ((hY i).adapted t).stronglyMeasurable) (hY i).cont
  obtain ⟨τ, hτ, -, hτE, hτT⟩ := exists_isStop_abs_le (ℱ := ℱ) (E := fun t ω ↦ ‖fun i ↦ Z i t ω‖)
    (fun t ↦ by
      let : MeasurableSpace Ω := ℱ t
      exact (Measurable.of_eval fun k ↦ (hZa k t).measurable).norm.stronglyMeasurable)
    (fun ω ↦ (continuous_pi fun k ↦ hZc k ω).norm) T
  obtain ⟨hW, -, hIto⟩ := ito_formula_localState_contDiff (T := T) hB hBc hy ha haCont hb hbCont hf
  have hloc (n : ℕ) (i : ι) (j : J) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ τ n ω →
      localItoMod (hB.filtered j) (hW n i j) t ω = localItoMod (hB.filtered j) (hg i j) t ω := by
    refine localItoMod_eq_until (hB.filtered j) (hBc j) (hW n i j) (hg i j) (hτ n) ?_
    filter_upwards [ae_all_iff.mpr hZ, hgEq] with ω hz hge s hs hsτ
    have hnorm : ‖fun k ↦ Y k s ω‖ ≤ n := by
      rw [show (fun k ↦ Y k s ω) = fun k ↦ Z k s ω from funext fun k ↦ (hz k s hs.2).symm]
      exact (le_abs_self _).trans (hτE n ω s hs.1 hsτ)
    have hev := itoCutoff_eventuallyEq f n hnorm
    change pd (itoCutoff f n) i (fun k ↦ Y k s ω) * b i j s ω = g i j s ω
    rw [hge i j s hs.2]
    simp only [pd, hev.fderiv_eq]
  filter_upwards [hIto, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
    ae_all_iff.mpr (hloc n i)] with ω ⟨_, ⟨N, hN⟩, hF⟩ h t ht
  obtain ⟨n, hnN, hnT⟩ := ((eventually_ge_atTop N).and (hτT ω)).exists
  have hM := (hN n hnN t ht).symm.trans (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ h n i j t ht (hnT ▸ ht))
  rw [← hM]
  exact hF t ht

end Formula

/-- An Itô process written with `L²` kernels is the `localState` of any adapted coefficients with
continuous paths that agree with its own along the horizon. So every formula for `localState`
applies to it. -/
theorem ae_eq_localState_of_itoProcFrom {ι J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a a' : ι → ℝ≥0 → Ω → ℝ}
    {b b' : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hB T Y y a b φ) [Finite ι]
    (hb' : ∀ i j, StronglyAdapted ℱ (b' i j)) (hb'c : ∀ i j ω, Continuous fun t ↦ b' i j t ω)
    (haa : ∀ᵐ ω ∂μ, ∀ i, ∀ s ≤ T, a i s ω = a' i s ω)
    (hbb : ∀ᵐ ω ∂μ, ∀ i j, ∀ s ≤ T, b i j s ω = b' i j s ω) :
    ∀ᵐ ω ∂μ, ∀ i, ∀ t ≤ T, Y i t ω = localState hB y a'
      (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (T := T) (hb' i j) (hb'c i j)) i t ω := by
  have hL (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T (b' i j) :=
    PathwiseSquareIntegrable.ofContinuous (hb' i j) (hb'c i j)
  have hker (i : ι) (j : J) : ⇑(φ i j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry (b' i j) := by
    refine (hY.ker i j).trans (ae_trim_of_ae_ae ?_ ?_)
    · exact measurableSet_eq_fun (hY.diff i j).pred (hL i j).predictable.measurable
    · have hT : ∀ᵐ s ∂(timeMeasureT T), s ∈ Set.Ioc 0 T := ae_restrict_mem measurableSet_Ioc
      filter_upwards [hT] with s hs
      filter_upwards [hbb] with ω h using h i j s hs.2
  have h (i : ι) (j : J) := localItoMod_eq_continuousMod (hB.filtered j) (hBc j) (hL i j) (φ i j)
    (hker i j)
  filter_upwards [hY.eq, haa, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (h i)] with ω he ha' h i t ht
  rw [he i t ht]
  refine congrArg₂ (· + ·) (congrArg (y i ω + ·) ?_) (Finset.sum_congr rfl fun j _ ↦
    (h i j t ht).symm)
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ha' i s (hs.2.trans ht)

end MathFinLib.FilteredIto.CommonIto
