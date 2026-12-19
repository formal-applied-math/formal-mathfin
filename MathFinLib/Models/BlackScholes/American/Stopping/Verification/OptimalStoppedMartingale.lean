/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Grid.OrderedSampling
public import MathFinLib.Models.BlackScholes.American.Stopping.Verification.VerificationPrinciple

/-! # A bounded continuous supermartingale stopped at a value-preserving rule

Ordered optional sampling gives equality at every earlier rule. Pasting two
observation times on a past event then gives equality of the corresponding set
integrals, which is exactly the martingale criterion.

## Main definitions

* `StoppingRule.binary`: the two-valued rule stopping at `i` on the event `A ∈ 𝓕 i` and at `j` off
  it.

## Main results

* `expected_value_eq_before_optimal_rule`: for a bounded continuous supermartingale `U` and a
  rule `τ` with `E[U τ] = E[U 0]`, every rule `η ≤ τ` also has `E[U η] = E[U 0]`.
* `stopped_martingale_of_expected_value_eq`: for such `U` and `τ`, the stopped process
  `U (min t τ)` is a martingale.
* `expectedReward_eq_initial_iff_stopped_martingale`: if `U` meets the put reward at `θ` almost
  surely, the expected reward at `θ` equals `E[U 0]` if and only if `U` stopped at `θ` is a
  martingale.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006],
  Ch. I

## Tags

optional sampling, stopped supermartingale, value-preserving rule, martingale criterion,
optimal stopping, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- The two-valued rule stopping at `i` on the event `A ∈ 𝓕 i` and at `j` off it. -/
noncomputable def _root_.MathFinLib.StoppingRule.binary {i j : ℝ≥0} (hij : i ≤ j) (A : Set Ω)
    (hA : MeasurableSet[𝓕 i] A) : StoppingRule 𝓕 j := by
  classical
  refine ⟨fun ω => if ω ∈ A then i else j,?_,?_⟩
  · intro t
    by_cases hjt : j ≤ t
    · have hit := hij.trans hjt
      convert! (@MeasurableSet.univ Ω (𝓕 t)) using 1
      ext ω
      by_cases hω : ω ∈ A <;>
        simp only [ENNReal.some_eq_coe', mem_ofPred_eq, hω, ↓reduceIte, mem_univ, iff_true]
      · convert! hit using 1
        simp only [ENNReal.ofNNReal,WithTop.coe_le_coe]
      · convert! hjt using 1
        simp only [ENNReal.ofNNReal,WithTop.coe_le_coe]
    · by_cases hit : i ≤ t
      · convert! (𝓕.mono hit A hA) using 1
        ext ω
        by_cases hω : ω ∈ A <;>
          simp only [ENNReal.some_eq_coe', mem_ofPred_eq, hω, ↓reduceIte, iff_true, iff_false]
        · convert! hit using 1
          simp only [ENNReal.ofNNReal,WithTop.coe_le_coe]
        · convert! (lt_of_not_ge hjt) using 1
          simp only [ENNReal.ofNNReal,not_le,WithTop.coe_lt_coe]
      · convert! (@MeasurableSet.empty Ω (𝓕 t)) using 1
        ext ω
        by_cases hω : ω ∈ A <;>
          simp only [ENNReal.some_eq_coe', mem_ofPred_eq, hω, ↓reduceIte, mem_empty_iff_false,
            iff_false]
        · convert! (lt_of_not_ge hit) using 1
          simp only [ENNReal.ofNNReal,not_le,WithTop.coe_lt_coe]
        · convert! (lt_of_not_ge hjt) using 1
          simp only [ENNReal.ofNNReal,not_le,WithTop.coe_lt_coe]
  · intro ω
    split_ifs
    · exact hij
    · exact le_rfl

variable {P : Measure Ω} [IsFiniteMeasure P] {U : ℝ≥0 → Ω → ℝ} {C : ℝ} {T : ℝ≥0}

theorem expected_value_eq_before_optimal_rule
    (hU : Supermartingale U 𝓕 P) (hc : ∀ ω, Continuous (fun t => U t ω))
    (hb : ∀ t ω, ‖U t ω‖ ≤ C) (τ : StoppingRule 𝓕 T)
    (hopt : (∫ ω, U (τ.time ω) ω ∂P) = ∫ ω, U 0 ω ∂P)
    (η : StoppingRule 𝓕 T) (hη : ∀ ω, η.time ω ≤ τ.time ω) :
    (∫ ω, U (η.time ω) ω ∂P) = ∫ ω, U 0 ω ∂P := by
  apply le_antisymm (expected_stoppedValue_le_initial hU hc hb η)
  rw [← hopt]
  exact expected_stoppedValue_le_of_le hU hc hb η τ hη

theorem stopped_martingale_of_expected_value_eq
    (hU : Supermartingale U 𝓕 P) (hc : ∀ ω, Continuous (fun t => U t ω))
    (hb : ∀ t ω, ‖U t ω‖ ≤ C) (τ : StoppingRule 𝓕 T)
    (hopt : (∫ ω, U (τ.time ω) ω ∂P) = ∫ ω, U 0 ω ∂P) :
    Martingale (fun t ω => U (min t (τ.time ω)) ω) 𝓕 P := by
  classical
  let X : ℝ≥0 → Ω → ℝ := fun t ω => U (min t (τ.time ω)) ω
  have ha : StronglyAdapted 𝓕 X := by
    convert! hU.stronglyAdapted.stoppedProcess hc τ.stopping using 1
  have hi (t : ℝ≥0) : Integrable (X t) P :=
    (integrable_const C).mono' ((ha t).mono (𝓕.le t)).aestronglyMeasurable
      (Eventually.of_forall (fun ω => hb _ ω))
  have hmean (t : ℝ≥0) : (∫ ω, X t ω ∂P) = ∫ ω, U 0 ω ∂P :=
    (integral_congr_ae (.of_forall fun ω ↦ congrArg (U · ω) (min_comm t (τ.time ω)))).trans
      (expected_value_eq_before_optimal_rule hU hc hb τ hopt
        (τ.minimum (.constant 𝓕 t t le_rfl)) fun _ ↦ min_le_left _ _)
  refine martingale_iff_setIntegral_eq.2 ⟨ha, hi, fun i j hij A hA ↦ ?_⟩
  have hAm : MeasurableSet A := 𝓕.le i A hA
  let η := τ.minimum (StoppingRule.binary hij A hA)
  have hη : (∫ ω, U (η.time ω) ω ∂P) = ∫ ω, U 0 ω ∂P :=
    expected_value_eq_before_optimal_rule hU hc hb τ hopt η (fun _ => min_le_left _ _)
  have he : (fun ω => U (η.time ω) ω) = A.piecewise (X i) (X j) := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [η,StoppingRule.minimum_time,StoppingRule.binary,X,hω,min_comm]
  rw [he,integral_piecewise hAm (hi i).integrableOn (hi j).integrableOn] at hη
  have hj := (integral_add_compl hAm (hi j)).trans (hmean j)
  linarith

/-- **A rule attains the initial value exactly when the stopped process is a martingale.** For a
bounded continuous supermartingale `U` and an admissible rule `θ` at whose time `U` meets the
discounted reward almost surely, the expected reward is `∫ U 0` if and only if `U` stopped at `θ`
is a martingale. The two directions are `expectedReward_eq_initial_of_contact_martingale`
(optional stopping of a martingale) and `stopped_martingale_of_expected_value_eq` (a
value-preserving rule makes every earlier stopped mean constant). The hypotheses are the union of
what the two directions need: neither domination of the reward by `U` nor measurability of the
reward process is used. -/
theorem expectedReward_eq_initial_iff_stopped_martingale {W : ℝ≥0 → Ω → ℝ} {K r q σ S : ℝ}
    (hU : Supermartingale U 𝓕 P) (hc : ∀ ω, Continuous (fun t => U t ω))
    (hb : ∀ t ω, ‖U t ω‖ ≤ C) (θ : StoppingRule 𝓕 T)
    (hcontact : ∀ᵐ ω ∂P, U (θ.time ω) ω = putReward W K r q σ S θ.time ω) :
    (∫ ω, putReward W K r q σ S θ.time ω ∂P) = ∫ ω, U 0 ω ∂P ↔
      Martingale (fun t ω => U (min t (θ.time ω)) ω) 𝓕 P :=
  ⟨fun h ↦ stopped_martingale_of_expected_value_eq hU hc hb θ
      ((integral_congr_ae hcontact).trans h),
    expectedReward_eq_initial_of_contact_martingale hc hb θ hcontact⟩

end MathFinLib.BlackScholes.AmericanPut.Stopping
