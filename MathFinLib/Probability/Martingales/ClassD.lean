/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import BrownianMotion.StochasticIntegral.ClassD
public import BrownianMotion.StochasticIntegral.OptionalSampling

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

## Main results

* `MeasureTheory.Martingale.classD_of_frozen`: right-continuous martingales frozen after `T`.
* `ProbabilityTheory.ClassD.of_ae_abs_le`: class D passes to smaller processes.

## Tags

class D, uniform integrability, stopping time, optional sampling, martingale, MSC 60G44, MSC 60G40
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal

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
