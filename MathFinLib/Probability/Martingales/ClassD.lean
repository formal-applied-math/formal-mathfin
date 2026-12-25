/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.StoppedProcessPaths
public import BrownianMotion.StochasticIntegral.ClassD
public import BrownianMotion.StochasticIntegral.LocalMartingale
public import BrownianMotion.StochasticIntegral.OptionalSampling
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Processes of class D

A process is of **class D** if its values at the finite stopping times are uniformly integrable. A
local martingale of class D is a martingale, and verification arguments that stop a process and let
the stopping times grow need exactly this property. Two criteria are proved.

A martingale with right-continuous paths need not be of class D over an infinite horizon, but it is
if it is frozen after a finite time `T`: its value at a finite stopping time `τ` is then the
conditional mean of its value at `T`, given the information at `min τ T`, and the conditional means
of one integrable variable are uniformly integrable. A process that is at most a multiple of a
process of class D is of class D.

The same argument with Jensen's inequality bounds a convex function `φ` of a right-continuous
martingale `X`: if `φ (X_t)` is integrable, then the values of `φ (X)` at the stopping times up to
`t` are uniformly integrable. So if `φ (X)` is the sum of a local martingale and an increasing
process, the mean of the increasing process at the time `t` is `E φ (X_t) - E φ (X_0)`.

## Main results

* `MeasureTheory.Martingale.classD_of_frozen`: right-continuous martingales frozen after `T`.
* `ProbabilityTheory.ClassD.of_ae_abs_le`: class D passes to smaller processes.
* `MeasureTheory.Martingale.uniformIntegrable_convex_stoppedProcess`: convex functions of a stopped
  martingale.
* `MeasureTheory.Martingale.integral_increasing_part_eq`: the mean of the increasing part of a
  convex function of a martingale.

## Tags

class D, uniform integrability, stopping time, optional sampling, martingale, convex function,
MSC 60G44, MSC 60G40
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **A right-continuous martingale frozen after a finite time is of class D.** -/
theorem MeasureTheory.Martingale.classD_of_frozen [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsRightContinuous (N · ω)) {T : ℝ≥0}
    (hT : ∀ t ω, N (min t T) ω = N t ω) : ClassD N 𝓕 P := by
  refine ⟨hN.stronglyAdapted.isStronglyProgressive_of_rightContinuous hc, ?_⟩
  refine ((hN.integrable T).uniformIntegrable_condExp fun τ :
    {S : Ω → WithTop ℝ≥0 | IsStoppingTime 𝓕 S ∧ ∀ ω, S ω ≠ ⊤} ↦
      (τ.2.1.min_const T).measurableSpace_le).ae_eq fun τ ↦ ?_
  refine (hN.stoppedValue_ae_eq_condExp_of_le_const' hc (τ.2.1.min_const T)
    fun ω ↦ min_le_right _ _).symm.trans (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (τ.2.2 ω)
  simp only [stoppedValue, ← ht, ← WithTop.coe_min, WithTop.untopA_coe, hT]

/-- A progressive process that is at most a multiple of a process of class D is of class D. -/
theorem ProbabilityTheory.ClassD.of_ae_abs_le {V W : ℝ≥0 → Ω → ℝ} (hW : ClassD W 𝓕 P)
    (hV : IsStronglyProgressive 𝓕 V) {c : ℝ} (h : ∀ᵐ ω ∂P, ∀ t, |V t ω| ≤ c * |W t ω|) :
    ClassD V 𝓕 P := by
  refine ⟨hV, uniformIntegrable_of_dominated (Y := fun τ ↦ c • stoppedValue W τ.1) ⟨?_, ?_⟩
    (fun τ ↦ ((measurable_stoppedValue hV τ.2.1).mono
      (IsStoppingTime.measurableSpace_le τ.2.1) le_rfl).aestronglyMeasurable) fun τ ↦ ⟨τ, ?_⟩⟩
  · refine unifIntegrable_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff.1 hW.uniformIntegrable.unifIntegrable
      (ε / ‖c‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top)
    refine ⟨δ, hδ, fun τ s hs ↦ ?_⟩
    rw [eLpNorm_const_smul]
    exact (mul_le_mul_right (h1 τ s hs) _).trans ENNReal.mul_div_le
  · simp only [eLpNorm_const_smul, ← ENNReal.mul_iSup]
    exact ENNReal.mul_lt_top eNorm_lt_top hW.uniformIntegrable.iSup_eLpNorm_lt
  · filter_upwards [h] with ω h1
    simp only [stoppedValue, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    exact (h1 _).trans (by gcongr; exact le_abs_self c)

section Convex

variable [IsFiniteMeasure P] {X N Λ : ℝ≥0 → Ω → ℝ} {φ : ℝ → ℝ} {t : ℝ≥0}

/-- **Convex functions of a stopped martingale are uniformly integrable.** Let `X` be a martingale
with right-continuous paths for a finite measure, let `φ` be convex on `ℝ` and let `φ (X_t)` be
integrable. Then the variables `φ (X_{t ∧ τ})`, for any family of stopping times `τ`, are uniformly
integrable. -/
theorem MeasureTheory.Martingale.uniformIntegrable_convex_stoppedProcess (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hφ : ConvexOn ℝ Set.univ φ)
    (hi : Integrable (fun ω ↦ φ (X t ω)) P) {ι : Type*} {τ : ι → Ω → WithTop ℝ≥0}
    (hτ : ∀ i, IsStoppingTime 𝓕 (τ i)) :
    UniformIntegrable (fun i ω ↦ φ (MeasureTheory.stoppedProcess X (τ i) t ω)) 1 P := by
  have hφc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have hτt (i : ι) : IsStoppingTime 𝓕 fun ω ↦ min (t : WithTop ℝ≥0) (τ i ω) :=
    (isStoppingTime_const 𝓕 t).min (hτ i)
  obtain ⟨a, b, hab⟩ := hφ.exists_affine_le_real isClosed_univ
    (hφc.lowerSemicontinuous.lowerSemicontinuousOn _)
  have hl : Integrable (fun ω ↦ a * X t ω + b) P :=
    ((hX.integrable t).const_mul a).add (integrable_const b)
  -- one integrable variable whose conditional means dominate
  have hg : Integrable (fun ω ↦ |φ (X t ω)| + |a * X t ω + b|) P := hi.abs.add hl.abs
  refine uniformIntegrable_of_dominated (hg.uniformIntegrable_condExp fun i : ι ↦
    (hτt i).measurableSpace_le) (fun i ↦ ?_) fun i ↦ ⟨i, ?_⟩
  · exact (hφc.comp_stronglyMeasurable ((MathFinLib.stronglyAdapted_stoppedProcess
      hX.stronglyAdapted hc (hτ i) t).mono (𝓕.le t))).aestronglyMeasurable
  have hm := (hτt i).measurableSpace_le
  filter_upwards [hX.stoppedValue_ae_eq_condExp_of_le_const' hc (hτt i)
      fun ω ↦ min_le_left _ _,
    hφ.map_condExp_le_univ hm hφc.lowerSemicontinuous (hX.integrable t) hi,
    condExp_mono (m := (hτt i).measurableSpace) hi hg (.of_forall fun ω ↦
      (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
    condExp_mono (m := (hτt i).measurableSpace) hl.neg hg (.of_forall fun ω ↦
      (neg_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _))),
    condExp_neg (μ := P) (fun ω ↦ a * X t ω + b) (hτt i).measurableSpace,
    condExp_add ((hX.integrable t).const_mul a) (integrable_const b) (hτt i).measurableSpace,
    condExp_smul (μ := P) a (X t) (hτt i).measurableSpace] with ω h1 h2 h3 h4 h5 h6 h7
  have h8 : MeasureTheory.stoppedProcess X (τ i) t ω = (P[X t|(hτt i).measurableSpace]) ω := h1
  have h9 : (P[fun ω ↦ a * X t ω + b|(hτt i).measurableSpace]) ω
      = a * MeasureTheory.stoppedProcess X (τ i) t ω + b := by
    rw [h8, ← smul_eq_mul, ← Pi.smul_apply, ← h7]
    exact h6.trans (by rw [Pi.add_apply, condExp_const hm]; rfl)
  refine (show |φ (MeasureTheory.stoppedProcess X (τ i) t ω)| ≤ _ from
    abs_le.2 ⟨?_, ?_⟩).trans (le_abs_self _)
  · refine neg_le.1 ((neg_le_neg (hab _ (Set.mem_univ _))).trans ?_)
    rw [← h9]
    exact h5.symm.trans_le h4
  · rw [h8]
    exact h2.trans h3

/-- **The mean of the increasing part.** Let `X` be a martingale with right-continuous paths for a
finite measure, let `φ` be convex on `ℝ` and let `φ (X_t)` be integrable. If almost surely
`φ (X_s) = φ (X_0) + N_s + Λ_s` for all `s`, with a local martingale `N` and a process `Λ` which
increases from `0`, then `Λ_t` is integrable and `E Λ_t = E φ (X_t) - E φ (X_0)`. -/
theorem MeasureTheory.Martingale.integral_increasing_part_eq (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hφ : ConvexOn ℝ Set.univ φ)
    (hi : Integrable (fun ω ↦ φ (X t ω)) P) (hN : IsLocalMartingale N 𝓕 P)
    (hΛ : ∀ᵐ ω ∂P, Λ 0 ω = 0 ∧ Monotone (Λ · ω))
    (h : ∀ᵐ ω ∂P, ∀ s, φ (X s ω) = φ (X 0 ω) + N s ω + Λ s ω) : Integrable (Λ t) P ∧
      ∫ ω, Λ t ω ∂P = ∫ ω, φ (X t ω) ∂P - ∫ ω, φ (X 0 ω) ∂P := by
  obtain ⟨τ, hτ, hM⟩ := hN
  have hui := hX.uniformIntegrable_convex_stoppedProcess hc hφ hi hτ.isStoppingTime
  have hi0 : Integrable (fun ω ↦ φ (X 0 ω)) P := by
    have h1 := ((hX.uniformIntegrable_convex_stoppedProcess hc hφ hi (ι := Unit)
      fun _ ↦ isStoppingTime_const 𝓕 0).memLp ()).integrable le_rfl
    simpa only [MeasureTheory.stoppedProcess,
      min_eq_right (WithTop.coe_le_coe.2 (zero_le (a := t))), WithTop.untopA_coe] using h1
  -- eventually the stopping times are beyond `t`
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ Y : ℝ≥0 → Ω → ℝ,
      MeasureTheory.stoppedProcess Y (τ n) t ω = Y t ω := by
    filter_upwards [hτ.tendsto_top] with ω hω
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn Y
    exact stoppedProcess_eq_of_le (le_of_lt hn)
  -- the means of the stopped processes
  have hstop (n : ℕ) : Integrable (MeasureTheory.stoppedProcess Λ (τ n) t) P ∧
      ∫ ω, MeasureTheory.stoppedProcess Λ (τ n) t ω ∂P
        = ∫ ω, φ (MeasureTheory.stoppedProcess X (τ n) t ω) ∂P - ∫ ω, φ (X 0 ω) ∂P := by
    have hMn := (hM n).1
    have e : ∀ᵐ ω ∂P, MeasureTheory.stoppedProcess Λ (τ n) t ω
        = φ (MeasureTheory.stoppedProcess X (τ n) t ω) - φ (X 0 ω)
          - MeasureTheory.stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (N i)) (τ n) t ω := by
      filter_upwards [h, hΛ] with ω hω h0
      simp only [MeasureTheory.stoppedProcess]
      by_cases hn : ⊥ < τ n ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hn)]
        linarith [hω (min (t : WithTop ℝ≥0) (τ n ω)).untopA]
      · have hn0 : τ n ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := not_bot_lt_iff.1 hn
        rw [Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from hn), hn0,
          min_eq_right (WithTop.coe_le_coe.2 zero_le), WithTop.untopA_coe, h0.1]
        ring
    have h0 : ∫ ω, MeasureTheory.stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (N i))
        (τ n) t ω ∂P = 0 := by
      rw [← integral_condExp (𝓕.le 0), integral_congr_ae (hMn.2 0 t zero_le)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h, hΛ] with ω hω h0
      have h1 := hω 0
      rw [h0.1] at h1
      simp only [MeasureTheory.stoppedProcess, MathFinLib.untopA_min_zero, Pi.zero_apply]
      by_cases hn : ⊥ < τ n ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hn)]
        linarith
      · exact Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from hn) _
    have hin := (hui.memLp n).integrable le_rfl
    refine ⟨((hin.sub hi0).sub (hMn.integrable t)).congr (e.mono fun ω hω ↦ hω.symm), ?_⟩
    rw [integral_congr_ae e]
    refine (integral_sub (hin.sub hi0) (hMn.integrable t)).trans ?_
    rw [h0, sub_zero]
    exact integral_sub hin hi0
  -- the means converge
  have hlim : Tendsto (fun n ↦ ∫ ω, φ (MeasureTheory.stoppedProcess X (τ n) t ω) ∂P
      - ∫ ω, φ (X 0 ω) ∂P) atTop (𝓝 (∫ ω, φ (X t ω) ∂P - ∫ ω, φ (X 0 ω) ∂P)) :=
    (tendsto_integral_of_L1' _ (.of_forall fun n ↦ (hui.memLp n).integrable le_rfl)
      (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.aestronglyMeasurable
        (memLp_one_iff_integrable.2 hi) hui.unifIntegrable (by
          filter_upwards [hev] with ω hω
          exact tendsto_const_nhds.congr' (hω.mono fun n hn ↦ congrArg φ (hn X).symm)))).sub_const _
  have hΛt : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ MeasureTheory.stoppedProcess Λ (τ n) t ω) atTop (𝓝 (Λ t ω)) := by
    filter_upwards [hev] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn ↦ (hn Λ).symm)
  have h0 : ∀ᵐ ω ∂P, ∀ s, 0 ≤ Λ s ω := by
    filter_upwards [hΛ] with ω hω s
    exact hω.1.symm.trans_le (hω.2 zero_le)
  have hint : Integrable (Λ t) P := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hstop n).1.1) hΛt, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (h0.mono fun ω hω ↦ hω t)]
    refine (lintegral_mono_ae (hΛt.mono fun ω hω ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.ge)).trans_lt
        ((lintegral_liminf_le' fun n ↦ (hstop n).1.1.aemeasurable.ennreal_ofReal).trans_lt ?_)
    have e (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (MeasureTheory.stoppedProcess Λ (τ n) t ω) ∂P
        = ENNReal.ofReal (∫ ω, φ (MeasureTheory.stoppedProcess X (τ n) t ω) ∂P
          - ∫ ω, φ (X 0 ω) ∂P) := by
      rw [← (hstop n).2, ofReal_integral_eq_lintegral_ofReal (hstop n).1
        (h0.mono fun ω hω ↦ hω _)]
    simp only [e]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim).liminf_eq.trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨hint, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (Λ t)
    (fun n ↦ (hstop n).1.1) hint (fun n ↦ ?_) hΛt)
      (hlim.congr fun n ↦ (hstop n).2.symm)⟩
  filter_upwards [hΛ, h0] with ω h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ MeasureTheory.stoppedProcess Λ (τ n) t ω from h2 _)]
  exact h1.2 (WithTop.untopA_le (min_le_left _ _))

end Convex
