/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.LocalizedGains

import MathFinLib.Probability.Martingales.MartingaleFrozen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Order.Compact

/-!
# When can a price path have positive mass?

For a prescribed continuous path with a positive move, take the last time
the path equals its initial price before the move. Trade from that time
and stop at an arbitrarily small loss. The trade makes a fixed positive
gain on the event that the price follows the prescribed path. The same
argument applies to a negative move after reversing the position.

Thus a path of positive mass is constant under NFLVR. On a countable
sample space the cost of a cover must meet the claim almost surely in cash.

## Main results

* `eq_initial_of_path_mass` rules out positive mass on a nonconstant trajectory.
* `noFreeLunchVanishingRisk_iff_constant_of_countable_paths` characterizes NFLVR
  for continuous coordinates each supported on countably many paths.
* `IsStableProcessSpace.covered_iff_nonpos_of_countable` characterizes covers
  on a countable sample space.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

atoms, continuous prices, stopping, no free lunch, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory Filter Set TopologicalSpace

namespace ProbabilityTheory

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Submodule ℝ (I → Ω → ℝ)}
    {X : I → Ω → ℝ}

omit [OrderTop I] [SecondCountableTopology I] in
/-- A positive excursion begins at a last zero before the chosen positive value. -/
lemma exists_last_zero_before_pos {x : I → ℝ} (hx : Continuous x) (h₀ : x ⊥ = 0)
    {t : I} (ht : 0 < x t) :
    ∃ s ≤ t, x s = 0 ∧ ∀ u ∈ Icc s t, 0 ≤ x u := by
  let A := Icc ⊥ t ∩ {s | x s = 0}
  have hc : IsCompact A := isCompact_Icc.inter_right (isClosed_eq hx continuous_const)
  obtain ⟨s, hs, hm⟩ := hc.exists_isMaxOn ⟨⊥, ⟨le_rfl, bot_le⟩, h₀⟩ continuousOn_id
  refine ⟨s, hs.1.2, hs.2, ?_⟩
  rintro u ⟨hu, hut⟩
  by_contra! h
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc hut hx.continuousOn
    (show (0 : ℝ) ∈ Icc (x u) (x t) from ⟨h.le, ht.le⟩)
  have hvs : v ≤ s := hm (show v ∈ A from ⟨⟨bot_le, hv.2⟩, he⟩)
  exact h.ne (by rwa [le_antisymm hv.1 (hvs.trans hu)])

omit [IsProbabilityMeasure P] in
/-- With a stable process space, positive mass on a prescribed trajectory
forces the entire trajectory of each gain to be zero. -/
theorem IsStableProcessSpace.eq_zero_of_path_mass (hg : IsStableProcessSpace 𝓕 G)
    (ht : MeasureTheory.Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))))
    (hX : X ∈ G) {ω₀ : Ω} (h : P {ω | ∀ u, X u ω = X u ω₀} ≠ 0) (t : I) :
    X t ω₀ = 0 := by
  have upper (Y : I → Ω → ℝ) (hy : Y ∈ G) (hY : P {ω | ∀ u, Y u ω = Y u ω₀} ≠ 0) :
      Y t ω₀ ≤ 0 := by
    by_contra! hpos
    obtain ⟨s, hst, hs, hseg⟩ :=
      exists_last_zero_before_pos (hg.continuous Y hy ω₀) (hg.start Y hy ω₀) hpos
    let d := denseSeq I
    let A := ⋂ k, {ω | Y (d k) ω = Y (d k) ω₀}
    have hm : MeasurableSet A := MeasurableSet.iInter fun k ↦
      measurableSet_eq_fun (hg.measurable hy (d k)) measurable_const
    have hA (ω) (hω : ω ∈ A) (u : I) : Y u ω = Y u ω₀ := by
      exact (denseRange_denseSeq I).induction_on (p := fun u ↦ Y u ω = Y u ω₀) u
        (isClosed_eq (hg.continuous Y hy ω) (hg.continuous Y hy ω₀))
        (fun k ↦ mem_iInter.mp hω k)
    apply hY
    refine measure_mono_null (t := A) ?_ ?_
    · exact fun ω hω ↦ mem_iInter.mpr fun k ↦ hω (d k)
    refine ht A hm fun ε hε ↦ ?_
    let H := fun _ : Ω ↦ (Y t ω₀)⁻¹
    have hz := hg.step hy hst (h := H) measurable_const ⟨‖(Y t ω₀)⁻¹‖, fun _ ↦ le_rfl⟩
    obtain ⟨V, hv, hvlo, _, he⟩ := hg.stopLoss hz hε
    refine ⟨V ⊤, ⟨V, hv, rfl⟩, ae_of_all _ fun ω ↦ ?_⟩
    by_cases ha : ω ∈ A
    · have hl (u) : -ε < H ω * (Y (min u t) ω - Y (min u s) ω) := by
        apply (neg_lt_zero.mpr hε).trans_le
        apply mul_nonneg (inv_nonneg.mpr hpos.le)
        rcases le_total s u with hu | hu
        · rw [min_eq_right hu, hA ω ha, hA ω ha, hs, sub_zero]
          exact hseg _ ⟨le_min hu hst, min_le_right _ _⟩
        · rw [min_eq_left hu, min_eq_left (hu.trans hst), sub_self]
      rw [indicator_of_mem ha, he ω hl, min_eq_right le_top, min_eq_right le_top,
        hA ω ha, hA ω ha, hs, sub_zero]
      unfold H
      rw [inv_mul_cancel₀ hpos.ne']
      exact sub_le_self _ hε.le
    · rw [indicator_of_notMem ha, zero_sub]
      exact hvlo _ _
  have hn : P {ω | ∀ u, (-X) u ω = (-X) u ω₀} ≠ 0 := by simpa using h
  exact le_antisymm (upper X hX h) (neg_nonpos.mp (upper (-X) (G.neg_mem hX) hn))

/-- No prescribed nonconstant continuous trajectory can carry positive mass
under a law satisfying the vanishing-risk test. -/
theorem eq_initial_of_path_mass (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hna : NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S)) (j : J)
    (x : I → ℝ) (h : P {ω | ∀ u, S j u ω = x u} ≠ 0) (t : I) :
    x t = x ⊥ := by
  obtain ⟨ω₀, hω⟩ := nonempty_of_measure_ne_zero h
  have hx : Continuous x := (funext hω : (fun u ↦ S j u ω₀) = x) ▸ hc j ω₀
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (⊥ : I) ≤ ⊤ from bot_le)) hx.norm.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x v‖
  let Y := exitFamily S (j, n)
  have he (ω : Ω) (hw : ∀ u, S j u ω = x u) (u : I) : Y u ω = x u := by
    let τ := hittingAfter (S j) {z | (n : ℝ) ≤ ‖z‖} ⊥
    have hτ : (u : WithTop I) < τ ω := by
      apply lt_of_not_ge
      intro hu
      obtain ⟨s, _, hs⟩ := (MathFinLib.hittingAfter_le_iff_of_isClosed
        (isClosed_le (continuous_const (y := (n : ℝ))) continuous_norm) (hc j ω) ⊥ u).mp hu
      change (n : ℝ) ≤ ‖S j s ω‖ at hs
      rw [hw s] at hs
      exact hn.not_ge (hs.trans (hv (show s ∈ Icc ⊥ ⊤ from ⟨bot_le, le_top⟩)))
    change stoppedProcess (fun w ↦ {ω | ⊥ < τ ω}.indicator (S j w)) τ u ω = x u
    rw [stoppedProcess_eq_of_le hτ.le, indicator_of_mem (lt_of_le_of_lt bot_le hτ), hw u]
  let V := Y - fun _ ↦ Y ⊥
  have hm : V ∈ localizedGains 𝓕 S := .coord (j, n)
  have hp : P {ω | ∀ u, V u ω = V u ω₀} ≠ 0 := by
    refine fun hz ↦ h (measure_mono_null ?_ hz)
    intro ω hw u
    simp only [V, Pi.sub_apply, he ω hw, he ω₀ hω]
  have hg := isStableProcessSpace_localizedGains ha hc
  have hz := hg.eq_zero_of_path_mass (hna.noSmallLoss hg) hm hp t
  simpa only [V, Pi.sub_apply, he ω₀ hω, sub_eq_zero] using hz

/-- With countably many possible paths for each coordinate the continuous
vanishing-risk test is equivalent to almost sure constancy over time. -/
theorem noFreeLunchVanishingRisk_iff_constant_of_countable_paths
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hp : ∀ j, ∃ B : Set (I → ℝ), B.Countable ∧
      ∀ᵐ ω ∂P, (fun t ↦ S j t ω) ∈ B) :
    NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S) ↔
    ∀ j, ∀ᵐ ω ∂P, ∀ t, S j t ω = S j ⊥ ω := by
  constructor
  · intro hna j
    obtain ⟨B, hB, hb⟩ := hp j
    have he : ∀ᵐ ω ∂P, ∀ x ∈ B, (∀ u, S j u ω = x u) → ∀ t, x t = x ⊥ := by
      refine (ae_ball_iff hB).mpr fun x _ ↦ ?_
      by_cases h : P {ω | ∀ u, S j u ω = x u} = 0
      · exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hw hx ↦ (hw hx).elim
      · exact ae_of_all P fun _ _ ↦ eq_initial_of_path_mass ha hc hna j x h
    filter_upwards [he, hb] with ω hw hx
    exact hw _ hx (fun _ ↦ rfl)
  · intro h
    obtain ⟨ha', _, hb'⟩ := exitFamily_properties ha hc
    apply (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
    have hr : P ≪ P := Measure.AbsolutelyContinuous.rfl
    refine ⟨P, ⟨inferInstance, hr, hr⟩, (isLocalMartingale_iff_martingale_exitFamily ha hc).mpr ?_⟩
    intro k
    obtain ⟨C, hC⟩ := hb' k
    have hi : Integrable (exitFamily S k ⊥) P :=
      Integrable.of_bound ((ha' k ⊥).mono (𝓕.le ⊥)).aestronglyMeasurable C (ae_of_all _ (hC _))
    refine (martingale_const_fun 𝓕 P (ha' k ⊥) hi).congr_ae (ha' k) fun t ↦ ?_
    filter_upwards [h k.1] with ω hw
    unfold exitFamily stoppedFamily stoppedProcess
    by_cases hω : ω ∈ {ω | (⊥ : WithTop I) < hittingAfter (S k.1) {x | k.2 ≤ ‖x‖} ⊥ ω}
    · simp only [indicator_of_mem hω, hw]
    · simp only [indicator_of_notMem hω]

/-- On a countable sample space every covered claim is nonpositive almost
surely. In particular a cash amount covers a claim precisely when it bounds
the claim in each state of positive probability. -/
theorem IsStableProcessSpace.covered_iff_nonpos_of_countable [Countable Ω]
    (hg : IsStableProcessSpace 𝓕 G) (hna : NoFreeLunchVanishingRisk 𝓕 P G)
    (f : Ω → ℝ) : Covered 𝓕 P G f ↔ ∀ᵐ ω ∂P, f ω ≤ 0 := by
  constructor
  · intro hf
    obtain ⟨Z, _, hz, _, _, _, he⟩ := hf.uniform_limit
    apply ae_iff_of_countable.mpr
    intro ω hw
    obtain ⟨y, hy, hle⟩ := ae_iff_of_countable.mp he ω hw
    refine hle.trans (le_of_tendsto (hy.tendsto_at ⊤) (Eventually.of_forall fun n ↦ ?_))
    apply le_of_eq
    refine hg.eq_zero_of_path_mass (hna.noSmallLoss hg) (hz n) ?_ ⊤
    exact fun h ↦ hw (measure_mono_null (singleton_subset_iff.mpr fun _ ↦ rfl) h)
  · exact fun hf ↦ hg.covered_of_le G.zero_mem hf

end ProbabilityTheory
