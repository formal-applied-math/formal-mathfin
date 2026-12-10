/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import MathFin.Probability.Brownian.Ito.Filtered.CommonPathCLM

/-!
# Doob's `L²` inequality for the Itô integral stopped at a band

`CommonPathCLM.lintegral_enorm_path_le` bounds the running maximum of the continuous modification of
`φ ● B` over the whole horizon `[0, T]` by `4 ‖φ‖²`. A Volterra estimate for a reflected equation
needs the same bound over `[0, u]` for every `u ≤ T`, in terms of the energy `‖(φ ● B)_u‖²` of the
integral at time `u` (which the Itô isometry identifies with the band energy of `φ` on `(0, u]`):

  `E[sup_{t ≤ u} |(φ ● B)_t|²] ≤ 4 E[(φ ● B)_u²]`.

The proof is that of `lintegral_enorm_path_le` with the horizon `u` in the maximal inequality:
Doob's inequality for the simple integrals, which are martingales with right-continuous paths, then
Fatou's lemma along the approximating sequence that defines the continuous modification.

## Main results

* `MathFin.FilteredIto.lintegral_iSup_itoSimpleProcess_band_le`: the inequality for a bounded simple
  integral.
* `MathFin.FilteredIto.lintegral_iSup_itoContinuousMod_band_le`: the inequality for the continuous
  modification of the integral of any `φ ∈ L²`.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Thm 1.3.8 and §3.2

## Tags

Itô integral, Doob maximal inequality, continuous modification, stopped integral, MSC 60H05,
MSC 60G44
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonNoise
open scoped NNReal ENNReal

namespace MathFin.FilteredIto

open CommonL2 CommonPredictable CommonIntegral CommonProcess CommonProcessGeneral CommonContinuous
  CommonPathCLM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Doob's `L²` inequality up to a time `u`, for a `T`-bounded simple integral**:
`E[sup_{t ≤ u} |(V ● B)_t|²] ≤ 4 E[(V ● B)_u²]`. -/
theorem lintegral_iSup_itoSimpleProcess_band_le (hB : IsFilteredPreBrownian B ℱ μ)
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
theorem lintegral_iSup_itoContinuousMod_band_le (hB : IsFilteredPreBrownian B ℱ μ)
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
          lintegral_iSup_itoSimpleProcess_band_le hB hBmeas hBcont T u (V n))
    _ = 4 * ‖itoProcessCLM hB T u hBmeas φ‖ₑ ^ (2 : ℝ) := htend.liminf_eq

end MathFin.FilteredIto
