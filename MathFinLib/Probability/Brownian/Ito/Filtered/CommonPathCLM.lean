/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Analysis.JointVersion
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Probability.Martingales.DoobLp

/-!
# The Itô integral as a path-valued continuous linear map

`CommonContinuous.itoContinuousMod φ` is a continuous modification of the Itô integral process of
`φ ∈ L²(trim_T)`, chosen separately for each `φ`. This module packages the choice into a single
object: a **continuous linear map** `itoPathCLM` from `L²(trim_T)` into
`Lp C([0, T], ℝ) 2 μ`, the `L²` random elements with values in the continuous functions on
`[0, T]` with the sup norm. It sends `φ` to the class of the random path
`ω ↦ (t ↦ itoContinuousMod φ t ω)`.

The norm bound `‖itoPathCLM φ‖ ≤ 2 ‖φ‖` is Doob's `L²` maximal inequality for the simple
integrals (`Martingale.lintegral_iSup_le_enorm_rpow_le`) pushed through the approximating sequence
of `itoContinuousMod` by Fatou's lemma (`lintegral_enorm_path_le`, the case `u = T` of
`lintegral_iSup_itoContinuousMod_le`):
`E[sup_{t ≤ T} |(φ ● B)_t|²] ≤ 4 ‖φ‖²`. Linearity holds in `Lp` because two continuous
modifications that agree almost surely at each time are indistinguishable
(`ae_forall_eq_of_continuousOn`). The measurable path map `Ω → C([0, T], ℝ)` comes from
`exists_measurable_continuousMap_version`.

The point of the map is that a *family* `u ↦ itoPathCLM (φ u)` of integral processes is then an
`Lp`-valued family like any other, so it has a jointly measurable version
(`Lp.exists_jointVersion_ae`); see `StochasticFubiniProcess`.

## Main definitions

* `itoPathLp`: the class of the random path of the continuous modification of `φ ● B`.
* `itoPathCLM`: the same as a continuous linear map `L²(trim_T) →L[ℝ] Lp C([0, T], ℝ) 2 μ`.

## Main results

* `lintegral_iSup_itoSimpleProcess_le`: Doob's `L²` inequality up to a time `u` for a `T`-bounded
  simple integral.
* `lintegral_iSup_itoContinuousMod_le`: `E[sup_{t ≤ u} |(φ ● B)_t|²] ≤ 4 E[(φ ● B)_u²]` for the
  continuous modification, `u ≤ T`.
* `lintegral_enorm_path_le`: `E‖path‖² ≤ 4 ‖φ‖²`, the case `u = T`.
* `itoPathCLM_apply_ae`: almost surely, the path of `itoPathCLM φ` is `t ↦ itoContinuousMod φ t`.
* `norm_itoPathLp_le`: `‖itoPathCLM φ‖ ≤ 2 ‖φ‖`.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Thm 1.3.8 and §3.2

## Tags

Itô integral, continuous modification, Doob maximal inequality, path space, Lp space,
MSC 60H05, MSC 60G44
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal

namespace MathFinLib.FilteredIto
namespace CommonPathCLM

open CommonL2 CommonPredictable CommonIntegral CommonProcess CommonProcessGeneral CommonContinuous

/-! ### Norm bookkeeping in `Lp` -/

section Norms

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]

/-- The lower integral of `‖f‖ₑ²` of an `L²` class is the square of its norm. -/
theorem lintegral_enorm_rpow_two_eq (f : Lp E 2 μ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ = ‖f‖ₑ ^ (2 : ℝ) := by
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)
  rw [ENNReal.toReal_ofNat] at h
  rw [Lp.eNorm_def, h, ← ENNReal.rpow_mul]
  norm_num

/-- A bound on the lower integral of `‖f‖ₑ²` by `c²` bounds the `L²` seminorm by `c`. -/
theorem eLpNorm_two_le_of_lintegral_le {f : Ω → E} (hf : AEStronglyMeasurable f μ) {c : ℝ≥0∞}
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ ≤ c ^ (2 : ℝ)) : eLpNorm f 2 μ ≤ c := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat]
  calc _ ≤ (c ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = c := by rw [← ENNReal.rpow_mul]; norm_num

/-- On a probability space the `L¹` norm of an `L²` class is at most its `L²` norm. -/
theorem integral_norm_le_norm_lp_two [IsProbabilityMeasure μ] (h : Lp E 2 μ) :
    ∫ ω, ‖h ω‖ ∂μ ≤ ‖h‖ := by
  have hfi : Integrable (⇑h) μ := (Lp.memLp h).integrable one_le_two
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_enorm hfi,
    ← eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable]
  exact ENNReal.toReal_mono (Lp.memLp h).eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

end Norms

/-- The sup norm of a continuous function on a compact space is at most `c` in `ℝ≥0∞` as soon as
all its values are. -/
theorem enorm_le_of_forall_enorm_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, ℝ)) {c : ℝ≥0∞} (h : ∀ s, ‖g s‖ₑ ≤ c) : ‖g‖ₑ ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc
  · exact le_top
  rw [← ofReal_norm g]
  refine (ENNReal.ofReal_le_iff_le_toReal hc).2
    ((ContinuousMap.norm_le g ENNReal.toReal_nonneg).2 fun s ↦ ?_)
  exact (ENNReal.ofReal_le_iff_le_toReal hc).1 ((ofReal_norm (g s)).le.trans (h s))

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- The simple Itô integral at a fixed time is a measurable random variable. -/
theorem measurable_itoSimpleProcess (hBmeas : ∀ t, Measurable (B t)) (V : SimpleProcess ℝ ℱ)
    (t : ℝ≥0) : Measurable (itoSimpleProcess hBmeas V t) := by
  rw [show itoSimpleProcess hBmeas V t
        = fun ω ↦ ∑ p ∈ V.value.support, V.value p ω * (B (min p.2 t) ω - B (min p.1 t) ω)
      from funext fun ω ↦ by rw [itoSimpleProcess_apply]; rfl]
  exact Finset.measurable_sum _ fun p _ ↦
    ((V.measurable_value p).mono (ℱ.le p.1) le_rfl).mul ((hBmeas _).sub (hBmeas _))

/-- The continuous modification is a measurable random variable at each time. -/
theorem measurable_itoContinuousMod (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (t : ℝ≥0) :
    Measurable fun ω ↦ itoContinuousMod T hBmeas φ t ω :=
  (StronglyMeasurable.limUnder (l := atTop) fun n ↦
    (measurable_itoSimpleProcess hBmeas ((approxSeq T hBmeas φ).choose n).val t).stronglyMeasurable
    ).measurable

/-- **Doob's `L²` inequality up to a time `u`, for a `T`-bounded simple integral**:
`E[sup_{t ≤ u} |(V ● B)_t|²] ≤ 4 E[(V ● B)_u²]`; at `u = T` the right side is `4 ‖V‖²`. -/
theorem lintegral_iSup_itoSimpleProcess_le (hB : IsFilteredPreBrownian B ℱ μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T u : ℝ≥0)
    (V : TBoundedSP T ℱ) :
    ∫⁻ ω, (⨆ t ≤ u, ‖itoSimpleProcess hBmeas V.val t ω‖ₑ) ^ (2 : ℝ) ∂μ
      ≤ 4 * ‖itoProcessCLM hB T u hBmeas (simpleAssemblyT (μ := μ) T ℱ V)‖ₑ ^ (2 : ℝ) := by
  have hmax := (itoSimpleProcess_isMartingale hB hBmeas V.val).lintegral_iSup_le_enorm_rpow_le u
    (fun ω ↦ (itoSimpleProcess_pathContinuous hBmeas hBcont V.val ω).isRightContinuous)
    one_lt_two
  have hc : ENNReal.ofReal ((2 / (2 - 1)) ^ (2 : ℝ)) = 4 := by rw [Real.rpow_two]; norm_num
  have hterm : ‖itoSimpleProcessLp hB hBmeas V.val u‖
      = ‖itoProcessCLM hB T u hBmeas (simpleAssemblyT (μ := μ) T ℱ V)‖ := by
    rw [itoProcessCLM_simpleAssemblyT]
  have hae : ∀ᵐ ω ∂μ, ‖itoSimpleProcess hBmeas V.val u ω‖ₑ
      = ‖itoSimpleProcessLp hB hBmeas V.val u ω‖ₑ := by
    filter_upwards [(memLp_itoSimpleProcess hB hBmeas V.val u).coeFn_toLp] with ω h
    rw [itoSimpleProcessLp, h]
  have hI : ∫⁻ ω, ‖itoSimpleProcess hBmeas V.val u ω‖ₑ ^ (2 : ℝ) ∂μ
      = ‖itoProcessCLM hB T u hBmeas (simpleAssemblyT (μ := μ) T ℱ V)‖ₑ ^ (2 : ℝ) :=
    calc ∫⁻ ω, ‖itoSimpleProcess hBmeas V.val u ω‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ ω, ‖itoSimpleProcessLp hB hBmeas V.val u ω‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_congr_ae (hae.mono fun ω h ↦ by simp only [h])
      _ = ‖itoSimpleProcessLp hB hBmeas V.val u‖ₑ ^ (2 : ℝ) := lintegral_enorm_rpow_two_eq _
      _ = _ := by
          rw [← ofReal_norm (itoSimpleProcessLp hB hBmeas V.val u),
            ← ofReal_norm (itoProcessCLM hB T u hBmeas (simpleAssemblyT (μ := μ) T ℱ V)), hterm]
  refine hmax.trans (le_of_eq ?_)
  rw [hc]
  exact congrArg (4 * ·) hI

/-- **Doob's `L²` inequality up to a time `u`, for the continuous modification.** For `u ≤ T`,
`E[sup_{t ≤ u} |(φ ● B)_t|²] ≤ 4 E[(φ ● B)_u²]`, where `(φ ● B)_u` is the `L²` Itô integral at the
time `u` (`itoProcessCLM`). -/
theorem lintegral_iSup_itoContinuousMod_le (hB : IsFilteredPreBrownian B ℱ μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, (⨆ t ≤ u, ‖itoContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ) ∂μ
      ≤ 4 * ‖itoProcessCLM hB T u hBmeas φ‖ₑ ^ (2 : ℝ) := by
  set V := (approxSeq T hBmeas φ).choose with hVdef
  have hV := (approxSeq T hBmeas φ).choose_spec
  set S : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ t ≤ u, ‖itoSimpleProcess hBmeas (V n).val t ω‖ₑ with hS
  have hSm (n : ℕ) : Measurable (S n) :=
    measurable_iSup_le_of_isRightContinuous
      (f := fun t ω ↦ ‖itoSimpleProcess hBmeas (V n).val t ω‖ₑ)
      (fun ω ↦ (itoSimpleProcess_pathContinuous hBmeas hBcont (V n).val ω).eNorm.isRightContinuous)
      (fun t ↦ (measurable_itoSimpleProcess hBmeas (V n).val t).eNorm) u
  have hpt : ∀ᵐ ω ∂μ, (⨆ t ≤ u, ‖itoContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ)
      ≤ liminf (fun n ↦ S n ω ^ (2 : ℝ)) atTop := by
    filter_upwards [itoContinuousMod_tendsto hB T hBmeas hBcont φ] with ω htω
    have hle : (⨆ t ≤ u, ‖itoContinuousMod T hBmeas φ t ω‖ₑ) ≤ liminf (fun n ↦ S n ω) atTop := by
      refine iSup₂_le fun s hsu ↦ ?_
      have hs : Tendsto (fun n ↦ ‖itoSimpleProcess hBmeas (V n).val s ω‖ₑ) atTop
          (𝓝 ‖itoContinuousMod T hBmeas φ s ω‖ₑ) :=
        (continuous_eNorm.tendsto _).comp (htω s (hsu.trans hu))
      rw [← hs.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n ↦
        le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ u) ↦ ‖itoSimpleProcess hBmeas (V n).val t ω‖ₑ) s hsu)
    calc (⨆ t ≤ u, ‖itoContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ)
        ≤ (liminf (fun n ↦ S n ω) atTop) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
      _ = liminf (fun n ↦ S n ω ^ (2 : ℝ)) atTop :=
          Monotone.map_liminf_of_continuousAt (ENNReal.monotone_rpow_of_nonneg (by norm_num))
            (fun n ↦ S n ω) ENNReal.continuous_rpow_const.continuousAt
  have hsa : Tendsto (fun n ↦ simpleAssemblyT (μ := μ) T ℱ (V n)) atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) hV
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have htend : Tendsto (fun n ↦ 4 * ‖itoProcessCLM hB T u hBmeas
        (simpleAssemblyT (μ := μ) T ℱ (V n))‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (4 * ‖itoProcessCLM hB T u hBmeas φ‖ₑ ^ (2 : ℝ))) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto _).comp
        (((itoProcessCLM hB T u hBmeas).continuous.tendsto φ).comp hsa)))
      (Or.inr ENNReal.ofNat_ne_top)
  calc ∫⁻ ω, (⨆ t ≤ u, ‖itoContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ ω, liminf (fun n ↦ S n ω ^ (2 : ℝ)) atTop ∂μ := lintegral_mono_ae hpt
    _ ≤ liminf (fun n ↦ ∫⁻ ω, S n ω ^ (2 : ℝ) ∂μ) atTop :=
        lintegral_liminf_le fun n ↦ (hSm n).pow_const _
    _ ≤ liminf (fun n ↦ 4 * ‖itoProcessCLM hB T u hBmeas
          (simpleAssemblyT (μ := μ) T ℱ (V n))‖ₑ ^ (2 : ℝ)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦
          lintegral_iSup_itoSimpleProcess_le hB hBmeas hBcont T u (V n))
    _ = 4 * ‖itoProcessCLM hB T u hBmeas φ‖ₑ ^ (2 : ℝ) := htend.liminf_eq


/-- **Doob's `L²` inequality for the continuous modification.** If `g ω` is the path
`t ↦ itoContinuousMod φ t ω` on `[0, T]` for almost every `ω`, then
`E‖g‖²_∞ ≤ 4 ‖φ‖²`: the case `u = T` of `lintegral_iSup_itoContinuousMod_le`, since the integral
at the terminal time has the norm of `φ`. -/
theorem lintegral_enorm_path_le (hB : IsFilteredPreBrownian B ℱ μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (g : Ω → C(Set.Icc (0 : ℝ≥0) T, ℝ))
    (hg : ∀ᵐ ω ∂μ, ∀ s : Set.Icc (0 : ℝ≥0) T, g ω s = itoContinuousMod T hBmeas φ s ω) :
    ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ ≤ 4 * ‖φ‖ₑ ^ (2 : ℝ) := by
  rw [← ofReal_norm φ, ← itoProcessCLM_norm_terminal hB T hBmeas φ, ofReal_norm]
  refine le_trans (lintegral_mono_ae ?_)
    (lintegral_iSup_itoContinuousMod_le hB hBmeas hBcont T φ le_rfl)
  filter_upwards [hg] with ω hgω
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine enorm_le_of_forall_enorm_le (g ω) fun s ↦ ?_
  rw [hgω s]
  exact le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) ↦ ‖itoContinuousMod T hBmeas φ t ω‖ₑ)
    (s : ℝ≥0) s.2.2

end Process

/-! ### The path-valued linear map -/

section Path

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)

include hB hBcont

/-- The random path of the continuous modification, as a measurable map into `C([0, T], ℝ)`. -/
theorem exists_itoPath (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∃ g : Ω → C(Set.Icc (0 : ℝ≥0) T, ℝ), Measurable g ∧
      ∀ᵐ ω ∂μ, ∀ s : Set.Icc (0 : ℝ≥0) T, g ω s = itoContinuousMod T hBmeas φ s ω :=
  exists_measurable_continuousMap_version (K := Set.Icc (0 : ℝ≥0) T)
    (X := fun s ω ↦ itoContinuousMod T hBmeas φ s ω)
    (fun s ↦ measurable_itoContinuousMod T hBmeas φ s)
    ((itoContinuousMod_continuousOn hB T hBmeas hBcont φ).mono fun ω h ↦ h.restrict)

/-- The random path of the continuous modification of `φ ● B` (a chosen measurable version). -/
def itoPath (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) : Ω → C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  (exists_itoPath hB T hBmeas hBcont φ).choose

theorem measurable_itoPath (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    Measurable (itoPath hB T hBmeas hBcont φ) :=
  (exists_itoPath hB T hBmeas hBcont φ).choose_spec.1

theorem itoPath_ae (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ∀ s : Set.Icc (0 : ℝ≥0) T,
      itoPath hB T hBmeas hBcont φ ω s = itoContinuousMod T hBmeas φ s ω :=
  (exists_itoPath hB T hBmeas hBcont φ).choose_spec.2

theorem eLpNorm_itoPath_le (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    eLpNorm (itoPath hB T hBmeas hBcont φ) 2 μ ≤ ENNReal.ofReal (2 * ‖φ‖) := by
  refine eLpNorm_two_le_of_lintegral_le
    (measurable_itoPath hB T hBmeas hBcont φ).aestronglyMeasurable ?_
  refine (lintegral_enorm_path_le hB hBmeas hBcont T φ _ (itoPath_ae hB T hBmeas hBcont φ)).trans
    (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_norm,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [ENNReal.rpow_two]

theorem memLp_itoPath (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    MemLp (itoPath hB T hBmeas hBcont φ) 2 μ :=
  (eLpNorm_itoPath_le hB T hBmeas hBcont φ).trans_lt ENNReal.ofReal_lt_top

/-- The class in `L²(Ω; C([0, T], ℝ))` of the random path of the continuous modification of
`φ ● B`. -/
def itoPathLp (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    Lp C(Set.Icc (0 : ℝ≥0) T, ℝ) 2 μ :=
  (memLp_itoPath hB T hBmeas hBcont φ).toLp _

/-- Almost surely, the path of `itoPathLp φ` is the continuous modification of `φ ● B`. -/
theorem itoPathLp_ae (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ∀ s : Set.Icc (0 : ℝ≥0) T,
      itoPathLp hB T hBmeas hBcont φ ω s = itoContinuousMod T hBmeas φ s ω := by
  filter_upwards [(memLp_itoPath hB T hBmeas hBcont φ).coeFn_toLp,
    itoPath_ae hB T hBmeas hBcont φ] with ω h1 h2 s
  rw [itoPathLp, h1]
  exact h2 s

/-- The `L²` norm of the path is at most twice the norm of the integrand. -/
theorem norm_itoPathLp_le (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ‖itoPathLp hB T hBmeas hBcont φ‖ ≤ 2 * ‖φ‖ := by
  rw [itoPathLp, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNorm_itoPath_le hB T hBmeas hBcont φ)

/-- Two `Lp` path classes agree if their paths are almost surely a process continuous on `[0, T]`
that is a modification of the Itô process of `φ`. -/
theorem itoPathLp_eq_of_ae (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (a : Lp C(Set.Icc (0 : ℝ≥0) T, ℝ) 2 μ) (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    (hmod : ∀ t, t ≤ T → (fun ω ↦ itoContinuousMod T hBmeas φ t ω) =ᵐ[μ] X t)
    (ha : ∀ᵐ ω ∂μ, ∀ s : Set.Icc (0 : ℝ≥0) T, a ω s = X s ω) :
    itoPathLp hB T hBmeas hBcont φ = a := by
  refine Lp.ext ?_
  have h := ae_forall_eq_of_continuousOn T (itoContinuousMod_continuousOn hB T hBmeas hBcont φ)
    hX hmod
  filter_upwards [itoPathLp_ae hB T hBmeas hBcont φ, ha, h] with ω h1 h2 h3
  ext s
  rw [h1 s, h3 s s.2.2, h2 s]

theorem itoPathLp_add (φ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoPathLp hB T hBmeas hBcont (φ + ψ)
      = itoPathLp hB T hBmeas hBcont φ + itoPathLp hB T hBmeas hBcont ψ := by
  refine itoPathLp_eq_of_ae hB T hBmeas hBcont (φ + ψ) _
    (fun t ω ↦ itoContinuousMod T hBmeas φ t ω + itoContinuousMod T hBmeas ψ t ω) ?_ ?_ ?_
  · filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont φ,
      itoContinuousMod_continuousOn hB T hBmeas hBcont ψ] with ω h1 h2 using h1.add h2
  · intro t ht
    have e := itoContinuousMod_modification hB T hBmeas hBcont (φ + ψ) ht
    rw [map_add] at e
    exact e.trans ((Lp.coeFn_add _ _).trans
      ((itoContinuousMod_modification hB T hBmeas hBcont φ ht).symm.add
        (itoContinuousMod_modification hB T hBmeas hBcont ψ ht).symm))
  · filter_upwards [Lp.coeFn_add (itoPathLp hB T hBmeas hBcont φ) (itoPathLp hB T hBmeas hBcont ψ),
      itoPathLp_ae hB T hBmeas hBcont φ, itoPathLp_ae hB T hBmeas hBcont ψ] with ω h0 h1 h2 s
    rw [h0]
    simp only [Pi.add_apply, ContinuousMap.add_apply]
    rw [h1 s, h2 s]

theorem itoPathLp_smul (c : ℝ) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoPathLp hB T hBmeas hBcont (c • φ) = c • itoPathLp hB T hBmeas hBcont φ := by
  refine itoPathLp_eq_of_ae hB T hBmeas hBcont (c • φ) _
    (fun t ω ↦ c • itoContinuousMod T hBmeas φ t ω) ?_ ?_ ?_
  · filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont φ] with ω h1 using
      h1.const_smul c
  · intro t ht
    have e := itoContinuousMod_modification hB T hBmeas hBcont (c • φ) ht
    rw [map_smul] at e
    exact e.trans ((Lp.coeFn_smul _ _).trans
      ((itoContinuousMod_modification hB T hBmeas hBcont φ ht).symm.const_smul c))
  · filter_upwards [Lp.coeFn_smul c (itoPathLp hB T hBmeas hBcont φ),
      itoPathLp_ae hB T hBmeas hBcont φ] with ω h0 h1 s
    rw [h0]
    simp only [Pi.smul_apply, ContinuousMap.smul_apply]
    rw [h1 s]

/-- **The Itô integral process as a continuous linear map into path space.** It sends `φ` to the
class in `L²(Ω; C([0, T], ℝ))` of the random path `t ↦ itoContinuousMod φ t`; its operator norm is
at most `2` (Doob's `L²` inequality). -/
def itoPathCLM : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →L[ℝ] Lp C(Set.Icc (0 : ℝ≥0) T, ℝ) 2 μ :=
  LinearMap.mkContinuous
    { toFun := itoPathLp hB T hBmeas hBcont
      map_add' := itoPathLp_add hB T hBmeas hBcont
      map_smul' := itoPathLp_smul hB T hBmeas hBcont } 2 (norm_itoPathLp_le hB T hBmeas hBcont)

/-- Almost surely, the path of `itoPathCLM φ` is `t ↦ itoContinuousMod φ t`. -/
theorem itoPathCLM_apply_ae (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ∀ s : Set.Icc (0 : ℝ≥0) T,
      itoPathCLM hB T hBmeas hBcont φ ω s = itoContinuousMod T hBmeas φ s ω :=
  itoPathLp_ae hB T hBmeas hBcont φ

/-- `‖itoPathCLM φ‖ ≤ 2 ‖φ‖`. -/
theorem norm_itoPathCLM_apply_le (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ‖itoPathCLM hB T hBmeas hBcont φ‖ ≤ 2 * ‖φ‖ :=
  norm_itoPathLp_le hB T hBmeas hBcont φ

end Path

end CommonPathCLM
end MathFinLib.FilteredIto
