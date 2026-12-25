/-
Copyright (c) 2026 Raphael Coelho, Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonProcessMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral

/-!
# The filtered Itô integral process

At time `t` the `L²` Itô process is the conditional expectation of the
full-horizon integral given `ℱ t`. Finite-horizon integrands enter through
extension by zero on the time band.

## Provenance

The construction for the filtration of the Brownian motion itself is Raphael Coelho's. Granville Gu
extended it to an arbitrary filtration, first for the Heston market.

## Main definitions

* `itoProcessLM`
* `itoProcessL2Inf`
* `itoProcessCLM`
* `itoProcess`: an adapted representative of the Itô integral process

## Main results

* `itoProcessL2Inf_isMartingale`, `itoProcessL2Inf_norm_le`: on the half-line the integral process
  has the martingale property, and its norm is at most that of the integrand; the statements for an
  integrand on `(0, T]` are instances
* `itoProcessCLM_ae_eq_condExp`: the process at `t` is the conditional expectation of the integral
* `itoProcessCLM_eq_terminal_of_ge`: from `T` on, the process is the integral over `(0, T]`
* `itoProcessCLM_norm_terminal`
* `integral_itoProcessCLM`, `integral_itoIntegralCLM`: the integral has mean zero
* `itoProcess_martingale`: the Itô integral of a general integrand is a `Martingale`
* `itoIntegralProcessGen_l2_continuous`

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal
namespace MathFinLib.FilteredIto
namespace CommonProcessGeneral

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise
open CommonL2 CommonPredictable CommonIntegral CommonProcess
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian
        B ℱ μ)

include hB

theorem itoSimpleProcessLp_norm_le (T t : ℝ≥0)
    (V : SimpleProcess ℝ ℱ) (hVT : ∀ p ∈ V.value.support, p.2 ≤ T) :
    ‖itoSimpleProcessLp hB V t‖ ≤ ‖simpleProcessL2T (μ := μ) T ℱ V‖ := by
  have : IsProbabilityMeasure μ := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hnorm_eq : ‖simpleProcessL2T (μ := μ) T ℱ V‖ = ‖itoSimpleLp hB V‖ :=
    (norm_itoAssemblyT hB T ⟨V, hVT⟩).symm
  rw [hnorm_eq]
  have hT'eq : itoSimpleProcess B V (max t T) = itoSimple B V :=
    itoSimpleProcess_eq_itoSimple V fun p hp ↦ (hVT p hp).trans (le_max_right t T)
  have hcond : (μ[fun ω ↦ itoSimpleProcess B V (max t T) ω | ℱ t])
      =ᵐ[μ] fun ω ↦ itoSimpleProcess B V t ω :=
    (itoSimpleProcess_isMartingale hB V).2 t (max t T) (le_max_left t T)
  simp only [hT'eq] at hcond
  simp only [itoSimpleProcessLp, itoSimpleLp, Lp.norm_toLp]
  refine ENNReal.toReal_mono (memLp_itoSimple hB V).eLpNorm_lt_top.ne ?_
  calc eLpNorm (itoSimpleProcess B V t) 2 μ
      = eLpNorm (μ[itoSimple B V | ℱ t]) 2 μ :=
        (eLpNorm_congr_ae hcond).symm
    _ ≤ eLpNorm (itoSimple B V) 2 μ := eLpNorm_condExp_le_eLpNorm _ (by simp)

/-- Linear map evaluating a horizon-bounded simple integral at the specified time. -/
noncomputable def itoProcessLM (T t : ℝ≥0) :
    TBoundedSP T ℱ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun V := itoSimpleProcessLp hB V.val t
  map_add' V W := by
    show itoSimpleProcessLp hB ((V + W).val) t = _
    rw [Submodule.coe_add, itoSimpleProcessLp, itoSimpleProcessLp, itoSimpleProcessLp,
        ← MemLp.toLp_add (memLp_itoSimpleProcess hB V.val t)
          (memLp_itoSimpleProcess hB W.val t)]
    congr 1
    exact itoSimpleProcess_add V.val W.val t
  map_smul' c V := by
    show itoSimpleProcessLp hB ((c • V).val) t = _
    rw [Submodule.coe_smul, itoSimpleProcessLp, itoSimpleProcessLp, RingHom.id_apply,
        ← MemLp.toLp_const_smul c (memLp_itoSimpleProcess hB V.val t)]
    congr 1
    exact itoSimpleProcess_smul c V.val t

omit [IsProbabilityMeasure μ] in
theorem condExp_itoSimple_eq (T t : ℝ≥0)
    (V : SimpleProcess ℝ ℱ) (hVT : ∀ p ∈ V.value.support, p.2 ≤ T) :
    μ[itoSimple B V | ℱ t]
      =ᵐ[μ] fun ω ↦ itoSimpleProcess B V t ω := by
  have hT'eq : itoSimpleProcess B V (max t T) = itoSimple B V :=
    itoSimpleProcess_eq_itoSimple V fun p hp ↦ (hVT p hp).trans (le_max_right t T)
  simpa only [hT'eq] using (itoSimpleProcess_isMartingale hB V).2 t (max t T)
        (le_max_left t T)

/-- The full-horizon Itô integral process is the conditional expectation of the terminal
integral given the supplied filtration at time `t`. -/
noncomputable def itoProcessL2Inf (t : ℝ≥0) :
    Lp ℝ 2 ((ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod) →L[ℝ] Lp ℝ 2 μ :=
  ((lpMeas ℝ ℝ (ℱ t) 2 μ).subtypeL.comp (condExpL2 ℝ ℝ (ℱ.le t))).comp
    (CommonIntegral.itoIntegralL2 hB)

/-- At time `t` the integral process on the half-line is the conditional expectation, given `ℱ t`,
of the integral over the whole half-line. -/
theorem itoProcessL2Inf_ae_eq_condExp (t : ℝ≥0)
    (f : Lp ℝ 2 ((ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    (itoProcessL2Inf hB t f : Ω → ℝ) =ᵐ[μ] μ[(itoIntegralL2 hB f : Ω → ℝ) | ℱ t] := by
  have h := (Lp.memLp (itoIntegralL2 hB f)).condExpL2_ae_eq_condExp (𝕜 := ℝ) (ℱ.le t)
  rwa [Lp.toLp_coeFn] at h

/-- **The Itô integral process on the half-line has the martingale property**: the conditional
expectation of its value at `j`, given `ℱ i`, is its value at `i ≤ j`. -/
theorem itoProcessL2Inf_isMartingale
    (f : Lp ℝ 2 ((ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod))
    {i j : ℝ≥0} (hij : i ≤ j) :
    μ[(itoProcessL2Inf hB j f : Ω → ℝ) | ℱ i] =ᵐ[μ] (itoProcessL2Inf hB i f : Ω → ℝ) :=
  (condExp_congr_ae (itoProcessL2Inf_ae_eq_condExp hB j f)).trans
    ((condExp_condExp_of_le (ℱ.mono hij) (ℱ.le j)).trans
      (itoProcessL2Inf_ae_eq_condExp hB i f).symm)

/-- The integral process on the half-line is adapted, up to null sets. -/
theorem itoProcessL2Inf_aeStronglyMeasurable (t : ℝ≥0)
    (f : Lp ℝ 2 ((ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    AEStronglyMeasurable[ℱ t] (itoProcessL2Inf hB t f : Ω → ℝ) μ :=
  mem_lpMeas_iff_aestronglyMeasurable.mp (condExpL2 ℝ ℝ (ℱ.le t) (itoIntegralL2 hB f)).2

/-- **The Itô isometry up to `t` is a contraction**: `‖∫₀ᵗ f dB‖ ≤ ‖f‖`. -/
theorem itoProcessL2Inf_norm_le (t : ℝ≥0)
    (f : Lp ℝ 2 ((ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    ‖itoProcessL2Inf hB t f‖ ≤ ‖f‖ :=
  (norm_condExpL2_le (ℱ.le t) (itoIntegralL2 hB f)).trans (itoIntegralL2_norm hB f).le

/-- Continuous linear evaluation of the Itô integral of a finite-horizon integrand. -/
noncomputable def itoProcessCLM (T t : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →L[ℝ] Lp ℝ 2 μ :=
  (itoProcessL2Inf hB t).comp (CommonIntegral.bandExtend T ℱ).toContinuousLinearMap

theorem itoProcessCLM_eq_condExpL2 (T t : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoProcessCLM hB T t φ
      = (condExpL2 ℝ ℝ (ℱ.le t)
          (itoIntegralCLM hB T φ) : Lp ℝ 2 μ) := rfl

/-- At time `t` the integral process is the conditional expectation, given `ℱ t`, of the integral
over `(0, T]`. -/
theorem itoProcessCLM_ae_eq_condExp (T t : ℝ≥0) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    (itoProcessCLM hB T t φ : Ω → ℝ) =ᵐ[μ] μ[(itoIntegralCLM hB T φ : Ω → ℝ) | ℱ t] :=
  itoProcessL2Inf_ae_eq_condExp hB t (bandExtend T ℱ φ)

theorem itoProcessCLM_simpleAssemblyT (T t : ℝ≥0)
    (V : TBoundedSP T ℱ) :
    itoProcessCLM hB T t (simpleAssemblyT (μ := μ) T ℱ V)
      = itoSimpleProcessLp hB V.val t := by
  rw [itoProcessCLM_eq_condExpL2, itoIntegralCLM_simpleAssembly]
  refine Lp.ext ?_
  simp only [itoSimpleProcessLp, itoSimpleLp]
  filter_upwards [(memLp_itoSimpleProcess hB V.val t).coeFn_toLp,
    (memLp_itoSimple hB V.val).condExpL2_ae_eq_condExp (𝕜 := ℝ) (ℱ.le t),
    condExp_itoSimple_eq hB T t V.val V.property] with ω hω1 hω2 hω3
  rw [hω1, ← hω3, hω2]

@[simp] theorem itoProcessCLM_zero_time (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoProcessCLM hB T 0 φ = 0 := by
  refine congrFun (DenseRange.equalizer (simpleAssemblyT_denseRange (μ := μ) T ℱ)
    (itoProcessCLM hB T 0).continuous
    (continuous_const (y := (0 : Lp ℝ 2 μ))) (funext fun V ↦ ?_)) φ
  simp only [Function.comp_apply, itoProcessCLM_simpleAssemblyT, itoSimpleProcessLp]
  refine Lp.ext (((memLp_itoSimpleProcess hB V.val 0).coeFn_toLp).trans ?_)
  rw [itoSimpleProcess_zero_time]
  exact (Lp.coeFn_zero ℝ 2 μ).symm

theorem itoProcessCLM_aeStronglyMeasurable (T t : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    AEStronglyMeasurable[ℱ t]
      (itoProcessCLM hB T t φ : Ω → ℝ) μ :=
  itoProcessL2Inf_aeStronglyMeasurable hB t (bandExtend T ℱ φ)

theorem itoIntegralProcessGen_isMartingale (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) {i j : ℝ≥0} (hij : i ≤ j) :
    μ[(itoProcessCLM hB T j φ : Ω → ℝ) | ℱ i]
      =ᵐ[μ] (itoProcessCLM hB T i φ : Ω → ℝ) :=
  itoProcessL2Inf_isMartingale hB (bandExtend T ℱ φ) hij

theorem itoProcessCLM_norm_le (T t : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ‖itoProcessCLM hB T t φ‖ ≤ ‖φ‖ :=
  (itoProcessL2Inf_norm_le hB t (bandExtend T ℱ φ)).trans_eq ((bandExtend T ℱ).norm_map φ)

/-- **From `T` on, the process has its terminal value**, the integral over `(0, T]`. -/
theorem itoProcessCLM_eq_terminal_of_ge {T t : ℝ≥0} (hTt : T ≤ t)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoProcessCLM hB T t φ = itoIntegralCLM hB T φ :=
  congrFun (DenseRange.equalizer (simpleAssemblyT_denseRange (μ := μ) T ℱ)
    (itoProcessCLM hB T t).continuous (itoIntegralCLM hB T).continuous
    (funext fun V ↦ by
      simp only [Function.comp_apply, itoProcessCLM_simpleAssemblyT,
        itoIntegralCLM_simpleAssembly, itoSimpleProcessLp, itoSimpleLp,
        itoSimpleProcess_eq_itoSimple V.val (fun p hp ↦ (V.property p hp).trans hTt)])) φ

theorem itoProcessCLM_terminal_eq (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoProcessCLM hB T T φ = itoIntegralCLM hB T φ :=
  itoProcessCLM_eq_terminal_of_ge hB le_rfl φ

theorem itoProcessCLM_norm_terminal (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ‖itoProcessCLM hB T T φ‖ = ‖φ‖ := by
  rw [itoProcessCLM_terminal_eq hB T φ, itoIntegralCLM_norm hB T φ]

/-- **The `L²` Itô integral has mean zero** at every date. -/
theorem integral_itoProcessCLM (T t : ℝ≥0) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∫ ω, itoProcessCLM hB T t φ ω ∂μ = 0 := by
  have hmart := itoIntegralProcessGen_isMartingale hB T φ (i := 0) (j := t) zero_le
  rw [itoProcessCLM_zero_time hB T φ] at hmart
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae hmart]
  simp

theorem integral_itoIntegralCLM (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∫ ω, itoIntegralCLM hB T φ ω ∂μ = 0 := by
  rw [← itoProcessCLM_terminal_eq hB T φ]
  exact integral_itoProcessCLM hB T T φ

theorem itoIntegralProcessGen_l2_continuous (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    Continuous (fun t ↦ itoProcessCLM hB T t φ) := by
  obtain ⟨g, hg_range, hg_lim⟩ := mem_closure_iff_seq_limit.mp
    ((simpleAssemblyT_denseRange (μ := μ) T ℱ).closure_range.ge (Set.mem_univ φ))
  choose V hV using hg_range
  have hcont_n : ∀ n, Continuous (fun t ↦ itoProcessCLM hB T t (g n)) := fun n ↦ by
    simp only [← hV n, itoProcessCLM_simpleAssemblyT]
    exact itoSimpleProcessLp_l2_continuous hB (V n).val
  have huniform : TendstoUniformly (fun n t ↦ itoProcessCLM hB T t (g n))
      (fun t ↦ itoProcessCLM hB T t φ) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hnorm_lim : Filter.Tendsto (fun n ↦ ‖φ - g n‖) Filter.atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := φ)).sub hg_lim
      simpa using this.norm
    filter_upwards [hnorm_lim.eventually (eventually_lt_nhds hε)] with n hn t
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_le_of_lt (itoProcessCLM_norm_le hB T t (φ - g n)) hn
  exact huniform.continuous (Filter.Eventually.of_forall hcont_n).frequently

/-- **The Itô integral process `t ↦ ∫₀ᵗ φ dB` as a process.** At each time `t`, an `ℱ t`-strongly
measurable representative of the `L²` class `itoProcessCLM t φ`
(`itoProcessCLM_aeStronglyMeasurable`), so that the family is a `Martingale` in Mathlib's sense
(`itoProcess_martingale`), not only a family of a.e.-adapted classes. Paths are not claimed
continuous; the continuous modification is `CommonContinuous.itoContinuousMod`. -/
noncomputable def itoProcess (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (t : ℝ≥0) : Ω → ℝ :=
  (itoProcessCLM_aeStronglyMeasurable hB T t φ).mk _

/-- The process is a representative of the `L²` class at every time. -/
theorem itoProcess_ae_eq (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (t : ℝ≥0) :
    itoProcess hB T φ t =ᵐ[μ] (itoProcessCLM hB T t φ : Ω → ℝ) :=
  (itoProcessCLM_aeStronglyMeasurable hB T t φ).ae_eq_mk.symm

/-- **The Itô integral of a general predictable integrand is a martingale**, in Mathlib's sense:
strongly adapted to `ℱ`, with `μ[M_j | ℱ_i] = M_i` for `i ≤ j`. -/
theorem itoProcess_martingale (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    Martingale (itoProcess hB T φ) ℱ μ :=
  ⟨fun t ↦ (itoProcessCLM_aeStronglyMeasurable hB T t φ).stronglyMeasurable_mk,
    fun _ j hij ↦ (condExp_congr_ae (itoProcess_ae_eq hB T φ j)).trans
      ((itoIntegralProcessGen_isMartingale hB T φ hij).trans
        (itoProcess_ae_eq hB T φ _).symm)⟩

end CommonProcessGeneral
end MathFinLib.FilteredIto
