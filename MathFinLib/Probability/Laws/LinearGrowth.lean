/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Continuous functions of linear growth, and the measures that integrate them

`linGrowth X` is the space of continuous real functions on a normed group that are bounded by a
multiple of `1 + ‖x‖`. A finite measure with a first moment integrates all of them. Conversely, on
a proper space, a positive functional on this space that does not charge the tails is integration
against a measure (`exists_measure_of_positive`): cut the functions off, represent the functional
on compactly supported functions by the Riesz-Markov-Kakutani theorem, and pass to the limit.

## Main definitions

* `linGrowth X`: the continuous functions of at most linear growth.
* `linGrowth.weight`, `linGrowth.tail`: the function `1 + ‖x‖` and its part outside large balls.

## Main results

* `linGrowth.exists_measure_of_positive`: the representation of a positive functional.

## Tags

linear growth, first moment, Riesz representation, MSC 28C05, MSC 60E15
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace MathFinLib

variable {X : Type*} [NormedAddCommGroup X]

/-- Continuous real functions of at most linear growth. -/
def linGrowth (X : Type*) [NormedAddCommGroup X] : Submodule ℝ C(X, ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C * (1 + ‖x‖)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x ↦ (abs_add_le _ _).trans (by linarith [hC x, hD x])⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨|c| * C, fun x ↦ ?_⟩
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

namespace linGrowth

/-- A continuous function of linear growth is integrable against a finite measure with a first
moment. -/
lemma integrable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖) μ) (f : linGrowth X) :
    Integrable (fun x ↦ f.1 x) μ := by
  obtain ⟨C, hC⟩ := f.2
  exact (((integrable_const 1).add hμ).const_mul C).mono'
    f.1.continuous.measurable.aestronglyMeasurable (ae_of_all _ hC)

/-- The weight `1 + ‖x‖`. -/
def weight (X : Type*) [NormedAddCommGroup X] : linGrowth X :=
  ⟨⟨fun x ↦ 1 + ‖x‖, by fun_prop⟩, 1, fun x ↦
    (abs_of_nonneg (show 0 ≤ 1 + ‖x‖ by positivity)).le.trans_eq (one_mul _).symm⟩

/-- A cut-off: one on the ball of radius `n`, zero outside the ball of radius `n + 1`. -/
noncomputable def cut (n : ℕ) (x : X) : ℝ := max 0 (min 1 (n + 1 - ‖x‖))

/-- The cut-off is continuous. -/
@[fun_prop] lemma continuous_cut (n : ℕ) : Continuous (cut n : X → ℝ) := by
  unfold cut; fun_prop

/-- The cut-off is nonnegative. -/
lemma cut_nonneg (n : ℕ) (x : X) : 0 ≤ cut n x := le_max_left _ _

/-- The cut-off is at most one. -/
lemma cut_le_one (n : ℕ) (x : X) : cut n x ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- On a proper space the cut-off has compact support. -/
lemma hasCompactSupport_cut [ProperSpace X] (n : ℕ) :
    HasCompactSupport (cut n : X → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (n + 1)) fun x hx ↦ by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The cut-offs tend to one at every point. -/
lemma tendsto_cut (x : X) : Tendsto (fun n ↦ cut n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  have : ‖x‖ ≤ n := Nat.ceil_le.1 hn
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The part of the weight that the cut-off removes. -/
noncomputable def tail (X : Type*) [NormedAddCommGroup X] (n : ℕ) : linGrowth X :=
  ⟨⟨fun x ↦ (1 + ‖x‖) * (1 - cut n x), by fun_prop⟩, 1, fun x ↦ by
    have h0 := cut_nonneg n x
    have h1 := cut_le_one n x
    rw [ContinuousMap.coe_mk, one_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    exact mul_le_of_le_one_right (by positivity) (by linarith)⟩

/-- The tail is nonnegative. -/
lemma tail_nonneg (n : ℕ) (x : X) : 0 ≤ (tail X n).1 x :=
  mul_nonneg (by positivity) (by linarith [cut_le_one n x])

/-- Under a finite measure with a first moment the integrals of the tails tend to zero. -/
lemma tendsto_integral_tail [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖) μ) :
    Tendsto (fun n ↦ ∫ x, (tail X n).1 x ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ ∫ x, (tail X n).1 x ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 1 + ‖x‖)
      (fun n ↦ (integrable hμ _).aestronglyMeasurable)
      ((integrable_const 1).add hμ) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (tail_nonneg n x)]
      exact mul_le_of_le_one_right (by positivity) (by linarith [cut_nonneg n x])
    · simpa [tail] using ((tendsto_cut x).const_sub 1).const_mul (1 + ‖x‖)
  simpa using h

/-- On a product the tail is at most the sum of the tails of the two coordinates. -/
lemma tail_prod_le {Y : Type*} [NormedAddCommGroup Y] (n : ℕ) (z : X × Y) :
    (tail (X × Y) n).1 z ≤ (tail X n).1 z.1 + (tail Y n).1 z.2 := by
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · refine le_add_of_nonneg_of_le (tail_nonneg n z.1) (le_of_eq ?_)
    simp [tail, cut, Prod.norm_def, max_eq_right h]
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) (tail_nonneg n z.2)
    simp [tail, cut, Prod.norm_def, max_eq_left h]

/-- A linear functional that is nonnegative on nonnegative functions is monotone. -/
lemma apply_mono_of_nonneg {L : linGrowth X →ₗ[ℝ] ℝ}
    (hL : ∀ F : linGrowth X, (∀ x, 0 ≤ F.1 x) → 0 ≤ L F) {F G : linGrowth X}
    (h : ∀ x, F.1 x ≤ G.1 x) : L F ≤ L G := by
  have := hL (G - F) fun x ↦ sub_nonneg.2 (h x)
  rwa [map_sub, sub_nonneg] at this

/-- **Riesz representation for functions of linear growth.** A positive functional that does not
charge the tails is integration against a measure. -/
lemma exists_measure_of_positive [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (L : linGrowth X →ₗ[ℝ] ℝ) (hL : ∀ F : linGrowth X, (∀ x, 0 ≤ F.1 x) → 0 ≤ L F)
    (htail : Tendsto (fun n ↦ L (tail X n)) atTop (𝓝 0)) :
    ∃ π : Measure X, ∀ F : linGrowth X,
      Integrable (fun x ↦ F.1 x) π ∧ ∫ x, F.1 x ∂π = L F := by
  have hmono (F G : linGrowth X) (h : ∀ x, F.1 x ≤ G.1 x) : L F ≤ L G := apply_mono_of_nonneg hL h
  let ι : C_c(X, ℝ) →ₗ[ℝ] linGrowth X :=
    { toFun f := ⟨f.toContinuousMap, by
        obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
        refine ⟨C, fun x ↦ (hC x).trans (le_mul_of_one_le_right ?_ (by simp))⟩
        exact (norm_nonneg _).trans (hC x)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := .mk₀ (L ∘ₗ ι) fun f hf ↦ hL _ hf
  have hΛ : ∀ f, ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L (ι f) := RealRMK.integral_rieszMeasure Λ
  -- multiplication by the cut-off
  let c (n : ℕ) (F : linGrowth X) : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ F.1 x * cut n x, by fun_prop⟩, (hasCompactSupport_cut n).mul_left⟩
  have hc (n : ℕ) (F : linGrowth X) (x : X) : c n F x = F.1 x * cut n x := rfl
  have hw : Integrable (fun x ↦ 1 + ‖x‖) (RealRMK.rieszMeasure Λ) := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by positivity)).2 ?_⟩
    calc ∫⁻ x, .ofReal (1 + ‖x‖) ∂(RealRMK.rieszMeasure Λ)
      _ = ∫⁻ x, liminf (fun n ↦ .ofReal (c n (weight X) x)) atTop ∂(RealRMK.rieszMeasure Λ) := by
        refine lintegral_congr fun x ↦ (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).symm
        simpa [hc, weight] using (tendsto_cut x).const_mul (1 + ‖x‖)
      _ ≤ liminf (fun n ↦ ∫⁻ x, .ofReal (c n (weight X) x) ∂(RealRMK.rieszMeasure Λ)) atTop :=
        lintegral_liminf_le fun n ↦ (c n (weight X)).continuous.measurable.ennreal_ofReal
      _ ≤ .ofReal (L (weight X)) := by
        refine liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)
        have h1 (x : X) : 0 ≤ (weight X).1 x := show 0 ≤ 1 + ‖x‖ by positivity
        have h0 (x : X) : 0 ≤ c n (weight X) x := mul_nonneg (h1 x) (cut_nonneg n x)
        have hi : Integrable (fun x ↦ c n (weight X) x) (RealRMK.rieszMeasure Λ) :=
          (c n (weight X)).continuous.integrable_of_hasCompactSupport
            (c n (weight X)).hasCompactSupport
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), hΛ]
        exact ENNReal.ofReal_le_ofReal (hmono _ _ fun x ↦
          mul_le_of_le_one_right (h1 x) (cut_le_one n x))
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨RealRMK.rieszMeasure Λ, fun F ↦ ?_⟩
  obtain ⟨C, hC⟩ := F.2
  have hF : Integrable (fun x ↦ F.1 x) (RealRMK.rieszMeasure Λ) :=
    (hw.const_mul C).mono' (by fun_prop) (ae_of_all _ hC)
  refine ⟨hF, tendsto_nhds_unique (f := fun n ↦ ∫ x, c n F x ∂(RealRMK.rieszMeasure Λ))
    (l := atTop) ?_ ?_⟩
  · refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (c n F).continuous.measurable.aestronglyMeasurable) hF.norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [hc, norm_mul, Real.norm_of_nonneg (cut_nonneg n x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (cut_le_one n x)
    · simpa [hc] using (tendsto_cut x).const_mul (F.1 x)
  · simp_rw [hΛ]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using htail.const_mul C)
    have key (x : X) : |F.1 x * cut n x - F.1 x| ≤ C * ((1 + ‖x‖) * (1 - cut n x)) := by
      have h1 := cut_le_one n x
      rw [show F.1 x * cut n x - F.1 x = -(F.1 x * (1 - cut n x)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (sub_nonneg.2 h1), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.2 h1)
    rw [Real.norm_eq_abs, ← map_sub, ← smul_eq_mul, ← map_smul, abs_le, ← map_neg]
    exact ⟨hmono _ _ fun x ↦ (abs_le.1 (key x)).1, hmono _ _ fun x ↦ (abs_le.1 (key x)).2⟩

end linGrowth

end MathFinLib
