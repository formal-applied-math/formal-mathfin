/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.ContinuousExit
public import MathFinLib.Pricing.FTAP.Continuous.TightGains
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.LinearMap

import Mathlib.Tactic.Linarith

/-!
# Switching between continuous adapted processes

Work with a linear space of bounded, continuous, adapted processes starting
at zero. Two operations preserve membership. One stops a path at a stopping
time. The other multiplies future increments by a bounded random variable
known at a deterministic date.

A process can switch to a second one as soon as their difference reaches a
positive threshold. This never lowers the common bound and a successful switch
improves the final value over the second process by at least the threshold.

## Main definitions

* `incrementsAfter` takes a position at a specified trading date.
* `IsStableProcessSpace` records the path properties and the two closure rules.

## Main results

* `IsStableProcessSpace.cutoff` bounds an entire gain by stopping it.
* `IsStableProcessSpace.switch` switches at a hitting time and records the terminal gain.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

admissible trading, switching, stopping time, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory Filter Set

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [TopologicalSpace I] {𝓕 : Filtration I m} {G : Submodule ℝ (I → Ω → ℝ)}
    {X Y : I → Ω → ℝ}

/-- The increments of `X` after date `s` with position `h`. -/
def incrementsAfter (X : I → Ω → ℝ) (s : I) (h : Ω → ℝ) :
    I → Ω → ℝ := fun t ω ↦ h ω * (X t ω - X (min t s) ω)

/-- A linear space of continuous processes stable under stopping and bounded
positions taken using information available at the start of the trade. -/
structure IsStableProcessSpace (𝓕 : Filtration I m)
    (G : Submodule ℝ (I → Ω → ℝ)) : Prop where
  /-- Initial value zero. -/
  start : ∀ X ∈ G, ∀ ω, X ⊥ ω = 0
  /-- Boundedness with a bound allowed to depend on the process. -/
  bound : ∀ X ∈ G, ∃ C : ℝ, ∀ t ω, ‖X t ω‖ ≤ C
  /-- Adaptation to the fixed filtration. -/
  adapted : ∀ X ∈ G, StronglyAdapted 𝓕 X
  /-- Continuity of every path. -/
  continuous : ∀ X ∈ G, ∀ ω, Continuous fun t ↦ X t ω
  /-- Stop at a possibly infinite stopping time. -/
  stop : ∀ X ∈ G, ∀ τ, IsStoppingTime 𝓕 τ → stoppedProcess X τ ∈ G
  /-- Bounded positions depending on current information. -/
  after : ∀ X ∈ G, ∀ s h, Measurable[𝓕 s] h → (∃ C : ℝ, ∀ ω, ‖h ω‖ ≤ C) →
    incrementsAfter X s h ∈ G

namespace IsStableProcessSpace

variable (hg : IsStableProcessSpace 𝓕 G)
include hg

lemma measurable (h : X ∈ G) (s : I) : Measurable (X s) :=
  ((hg.adapted X h s).mono (𝓕.le s)).measurable

lemma measurable_proj (s : I) (f : Ω → ℝ)
    (h : f ∈ G.map (LinearMap.proj s)) : Measurable f := by
  obtain ⟨Y, hY, rfl⟩ := h
  exact hg.measurable hY s

/-- Trade between two fixed dates. -/
lemma step (hx : X ∈ G) {s t : I} (hst : s ≤ t)
    {h : Ω → ℝ} (hm : Measurable[𝓕 s] h) (hb : ∃ C : ℝ, ∀ ω, ‖h ω‖ ≤ C) :
    (fun u ω ↦ h ω * (X (min u t) ω - X (min u s) ω)) ∈ G := by
  have hz := hg.stop _ (hg.after _ hx s h hm hb) _ (isStoppingTime_const 𝓕 t)
  unfold stoppedProcess incrementsAfter at hz
  simpa only [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
    min_assoc, min_eq_right hst] using hz

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

/-- Cut off large deviations. The stopped path is unchanged until it reaches
the absolute level, and continuity rules out overshoot. -/
lemma cutoff (h : X ∈ G) {a : ℝ} (ha : 0 < a) :
    ∃ Z ∈ G, (∀ t ω, ‖Z t ω‖ ≤ a) ∧
      ∀ ω, (∀ t, ‖X t ω‖ < a) → ∀ t, Z t ω = X t ω := by
  let τ := hittingAfter X {x | a ≤ ‖x‖} ⊥
  have ht := (hg.adapted _ h).isStoppingTime_hittingAfter_norm (hg.continuous _ h) a ⊥
  refine ⟨stoppedProcess X τ, hg.stop _ h _ ht, fun t ω ↦ ?_, fun ω hw t ↦ ?_⟩
  · have hu := norm_stoppedIndicator_hittingAfter_le (hg.continuous _ h) ha.le t ω
    have hτ : (⊥ : I) < τ ω := by
      apply lt_of_not_ge
      intro hle
      obtain ⟨u, hu, hh⟩ := (MathFinLib.hittingAfter_le_iff_of_isClosed
        (isClosed_le continuous_const continuous_norm) (hg.continuous _ h ω) ⊥ ⊥).mp hle
      change a ≤ ‖X u ω‖ at hh
      rw [le_bot_iff.mp hu.2, hg.start _ h, norm_zero] at hh
      exact ha.not_ge hh
    change ‖stoppedProcess (fun s ↦ {ω | ⊥ < τ ω}.indicator (X s)) τ t ω‖ ≤ a at hu
    rw [stoppedProcess_indicator_comm, indicator_of_mem hτ] at hu
    exact hu
  · apply stoppedProcess_eq_of_le
    apply le_of_not_ge
    intro hu
    obtain ⟨u, _, hu'⟩ := (MathFinLib.hittingAfter_le_iff_of_isClosed
      (isClosed_le continuous_const continuous_norm) (hg.continuous _ h ω) ⊥ t).mp hu
    exact (hw u).not_ge hu'

omit [DenselyOrdered I] in
/-- Switch at the first time `X` exceeds `Y` by at least `a`. The result
retains `X` on all paths not yet reaching the threshold. -/
lemma switch (hx : X ∈ G) (hy : Y ∈ G) {a : ℝ} (ha : 0 < a) :
    ∃ Z ∈ G, ∀ t ω, (Z t ω = X t ω ∧ ∀ u ≤ t, X u ω - Y u ω < a) ∨
      Y t ω + a ≤ Z t ω := by
  let D (t : I) (ω : Ω) := max (X t ω - Y t ω) 0
  have hD : StronglyAdapted 𝓕 D := by
    intro t
    let : MeasurableSpace Ω := 𝓕 t
    exact ((hg.adapted _ hx t).sub (hg.adapted _ hy t)).sup stronglyMeasurable_const
  have hc (ω) : Continuous (fun t ↦ D t ω) :=
    ((hg.continuous _ hx ω).sub (hg.continuous _ hy ω)).max continuous_const
  let τ := hittingAfter D {x | a ≤ ‖x‖} ⊥
  have ht := hD.isStoppingTime_hittingAfter_norm hc a ⊥
  refine ⟨Y + stoppedProcess (X - Y) τ, G.add_mem hy (hg.stop _ (G.sub_mem hx hy) _ ht), ?_⟩
  intro t ω
  simp only [Pi.add_apply]
  by_cases h : τ ω ≤ t
  · right
    apply add_le_add le_rfl
    rw [stoppedProcess, min_eq_right h, Pi.sub_apply, Pi.sub_apply]
    have hm : a ≤ ‖D (τ ω).untopA ω‖ := MathFinLib.hittingAfter_untopA_mem_of_isClosed
      (isClosed_le continuous_const continuous_norm) (hc ω)
      (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    dsimp only [D] at hm
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at hm
    exact (le_max_iff.mp hm).resolve_right ha.not_ge
  · left
    rw [stoppedProcess_eq_of_le (le_of_not_ge h), Pi.sub_apply, Pi.sub_apply,
      add_sub_cancel]
    refine ⟨rfl, fun u hu ↦ lt_of_not_ge fun hle ↦ h ?_⟩
    apply le_trans _ (WithTop.coe_le_coe.mpr hu)
    apply hittingAfter_le_of_mem bot_le
    change a ≤ ‖D u ω‖
    rw [Real.norm_eq_abs]
    exact hle.trans ((le_max_left _ _).trans (le_abs_self _))

end IsStableProcessSpace

end ProbabilityTheory
