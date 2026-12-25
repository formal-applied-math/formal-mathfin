/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A Brownian reward, the viscosity solution and the value

The state is a Brownian motion from `x`, the reward per unit of time is `1 + cos` of the state, and
the rate of discount is `δ > 0`. There is nothing to choose. The stationary equation
`δ v = v''/2 + 1 + cos` has the bounded solution `v x = 1/δ + cos x / (δ + 1/2)`.

The comparison theorem makes `v` the only bounded viscosity solution (`eq_value`), and the
verification theorem makes it the value of the stream (`isGreatest_of_isViscositySolution`). So
whoever finds a bounded viscosity solution has found the expected discounted reward.

## References

* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapters 3 and 4

## Tags

stochastic control, viscosity solution, verification theorem, Brownian motion, MSC 49L25, JEL C61
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Examples.DiscountedBrownianReward

open MathFinLib MathFinLib.StochasticControl MeasureTheory ProbabilityTheory Set Bornology
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal

/-- A Brownian motion with the reward `1 + cos` per unit of time. -/
def problem : ControlProblem Unit Unit Unit where
  drift _ _ _ _ := 0
  noise _ _ _ _ _ := 1
  running _ y _ := 1 + Real.cos (y ())
  payoff _ _ := 0
  domain := univ
  states := univ
  horizon := 0
  isOpen_domain := isOpen_univ
  domain_subset := subset_rfl
  measurable_drift _ := measurable_const
  measurable_noise _ _ := measurable_const
  measurable_running := by fun_prop
  measurable_payoff := measurable_const

/-- The solution of the stationary equation. -/
def value (δ : ℝ) (y : Unit → ℝ) : ℝ := 1 / δ + Real.cos (y ()) / (δ + 1 / 2)

variable {δ x : ℝ}

/-- `value` solves the stationary equation. -/
theorem hamiltonian_value (hδ : 0 < δ) (t : ℝ≥0) (y : Unit → ℝ) (a : Unit) :
    problem.hamiltonian (fun i p ↦ pd (value δ) i p.2) (fun i k p ↦ pd2 (value δ) i k p.2) t y a
      = δ * value δ y := by
  have h1 (z : ℝ) : HasDerivAt (fun z ↦ 1 / δ + Real.cos z / (δ + 1 / 2))
      (-Real.sin z / (δ + 1 / 2)) z :=
    ((Real.hasDerivAt_cos z).div_const _).const_add _
  have h2 : deriv (fun z ↦ 1 / δ + Real.cos z / (δ + 1 / 2))
      = fun z ↦ -Real.sin z / (δ + 1 / 2) := funext fun z ↦ (h1 z).deriv
  have h3 : deriv (fun z ↦ -Real.sin z / (δ + 1 / 2)) (y ()) = -Real.cos (y ()) / (δ + 1 / 2) :=
    ((Real.hasDerivAt_sin (y ())).neg.div_const _).deriv
  have hv : value δ = fun y : Unit → ℝ ↦ (fun z ↦ 1 / δ + Real.cos z / (δ + 1 / 2)) (y ()) := rfl
  simp only [ControlProblem.hamiltonian, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  rw [hv, pd_unit (fun z ↦ 1 / δ + Real.cos z / (δ + 1 / 2)) y,
    pd2_unit (fun z ↦ 1 / δ + Real.cos z / (δ + 1 / 2)) y, h2, h3]
  have h4 : δ + 1 / 2 ≠ 0 := by positivity
  simp only [problem]
  field_simp
  ring

theorem isStationarySupersolution_value (hδ : 0 < δ) :
    problem.IsStationarySupersolution δ (value δ) := by
  have h : ContDiff ℝ 2 (value δ) := by
    unfold value
    fun_prop
  exact ⟨h.contDiffOn, h.continuous.continuousOn, fun t y _ a ↦ (hamiltonian_value hδ t y a).le,
    fun _ y _ hy ↦ absurd (mem_univ y) hy⟩

private theorem abs_value_le (hδ : 0 < δ) (y : Unit → ℝ) :
    |value δ y| ≤ 1 / δ + 1 / (δ + 1 / 2) := by
  have h1 : 0 ≤ 1 / δ := by positivity
  have h2 : 0 < δ + 1 / 2 := by positivity
  refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg h1).le ?_)
  rw [abs_div, abs_of_pos h2]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) h2.le

private theorem lipschitzWith_driftField (a : Unit) : LipschitzWith 0 (problem.driftField 0 a) := by
  have h : problem.driftField 0 a = fun _ ↦ problem.driftField 0 a 0 := rfl
  rw [h]
  exact LipschitzWith.const _

private theorem lipschitzWith_noiseField (a : Unit) : LipschitzWith 0 (problem.noiseField 0 a) := by
  have h : problem.noiseField 0 a = fun _ ↦ problem.noiseField 0 a 0 := rfl
  rw [h]
  exact LipschitzWith.const _

private theorem uniformEquicontinuous_rewardField :
    UniformEquicontinuous (problem.rewardField 0) :=
  uniformEquicontinuous_unique.2 (uniformContinuous_const.add
    (Real.lipschitzWith_cos.uniformContinuous.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Unit ↦ ℝ) ()).uniformContinuous))

/-- **The only bounded viscosity solution.** -/
theorem eq_value (hδ : 0 < δ) {w : EuclideanSpace ℝ Unit → ℝ}
    (hw : IsViscositySolution (hjbOperator (problem.driftField 0) (problem.noiseField 0)
      (fun _ _ ↦ δ) (problem.rewardField 0)) univ w) (hwb : IsBounded (range w)) :
    w = fun y ↦ value δ y.ofLp :=
  (isStationarySupersolution_value hδ).eq_of_isViscositySolution (K := 0)
    (fun y ↦ by simp only [hamiltonian_value hδ, ciSup_const, le_refl]) rfl (abs_value_le hδ) hδ
    lipschitzWith_driftField (finite_range _).bddAbove lipschitzWith_noiseField
    (finite_range _).bddAbove uniformEquicontinuous_rewardField
    (fun _ ↦ (finite_range _).bddAbove) hw hwb

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- The Brownian motion from `x`. -/
def state (x : ℝ) (B : ℝ≥0 → Ω → ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ := x + (B t ω - B 0 ω)

theorem isPerpetualControl_state (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    problem.IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) (fun _ _ ↦ ()) (state x B) := by
  have hc (i : Unit) (ω : Ω) : Continuous fun t ↦ state x B i t ω := by
    have := hBc ω
    unfold state
    fun_prop
  refine .of_hasItoDifferential measurable_const (fun _ t ↦ ?_) hc (fun _ _ ↦ by simp [state])
    (ae_of_all _ fun _ _ ↦ mem_univ _) (ae_of_all _ fun ω T ↦ ?_) fun T _ ↦ ?_
  · exact stronglyMeasurable_const.add ((hB.stronglyAdapted t).sub
      ((hB.stronglyAdapted 0).mono (ℱ.mono zero_le)))
  · have h : Continuous fun s ↦ 1 + Real.cos (state x B () s ω) :=
      continuous_const.add (Real.continuous_cos.comp (hc () ω))
    exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · have h1 := (HasItoDifferential.const (T := T) (IsBrownianFamily.singleton hB) (fun _ ↦ hBc)
      x).add (HasItoDifferential.drift_add_brownian (.singleton hB) (fun _ ↦ hBc) T 0
        fun _ ↦ 1) fun _ ↦ hBc
    refine h1.congr ?_ ?_ ?_
    · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0 t _
      simp [state, h0]
    · exact ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [problem]
    · exact fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [problem]

/-- **A bounded viscosity solution is the value of the stream.** -/
theorem isGreatest_of_isViscositySolution (hδ : 0 < δ) (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {w : EuclideanSpace ℝ Unit → ℝ}
    (hw : IsViscositySolution (hjbOperator (problem.driftField 0) (problem.noiseField 0)
      (fun _ _ ↦ δ) (problem.rewardField 0)) univ w) (hwb : IsBounded (range w)) :
    IsGreatest {r | ∃ a Y, problem.IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) a Y ∧
      r = (problem.discount δ).expectedReward μ 0 a Y}
      (w (WithLp.toLp 2 fun _ ↦ x) : EReal) := by
  have hJ : (problem.discount δ).expectedReward μ 0 (fun _ _ ↦ ()) (state x B) ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (ControlProblem.expectedReward_nonneg
      (fun _ y _ ↦ mul_nonneg (Real.exp_pos _).le
        (by simp only [problem]; linarith [Real.neg_one_le_cos (y ())]))
      fun _ _ ↦ by simp [ControlProblem.discount, problem])
  exact (isStationarySupersolution_value hδ).isGreatest_of_isViscositySolution (K := 0)
    (fun y ↦ by simp only [hamiltonian_value hδ, ciSup_const, le_refl]) rfl (abs_value_le hδ) hδ
    lipschitzWith_driftField (finite_range _).bddAbove lipschitzWith_noiseField
    (finite_range _).bddAbove uniformEquicontinuous_rewardField
    (fun _ ↦ (finite_range _).bddAbove) (fun _ ↦ hBc) (isPerpetualControl_state hB hBc)
    (ae_of_all _ fun _ ↦ hamiltonian_value hδ _ _ _) hJ hw hwb

end MathFinLib.Examples.DiscountedBrownianReward
