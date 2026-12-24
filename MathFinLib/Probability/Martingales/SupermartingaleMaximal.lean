/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag

/-!
# The maximal inequality for nonnegative right-continuous supermartingales

A nonnegative supermartingale `X` with a first time `⊥` is ever at least `ε` with probability at
most `𝔼[X_⊥] / ε`. The bound is over all times at once: a supermartingale has its largest mean at
the first time, so no horizon enters. For a submartingale the largest mean is at the last time, and
Doob's inequality (Mathlib's `maximal_ineq`, BrownianMotion's `maximal_ineq_ennreal`) is up to a
horizon.

The times form a linear order with a second-countable order topology, so `ℕ` and `ℝ≥0` are both
covered. Paths are right-continuous almost surely; in discrete time every path is.

For finitely many times the proof goes back from the first one. On the part of `𝓕_s` where
`X_s ≥ ε`, Markov's inequality applies to `X_s`. On the rest the later times are covered by
induction, and the two bounds add up to an integral of `X_s`, which the supermartingale property
carries to any earlier time. Countably many times are an increasing limit. A right-continuous path
exceeds a level at some time iff it does so at a time of a fixed countable set, one that meets
every right neighbourhood (Mathlib's `exists_countable_subset_mem_closure_inter_Ici`).

## Main results

* `MeasureTheory.Supermartingale.mul_measure_le_iSup_le`:
  `ε · P(sup_t X_t ≥ ε) ≤ 𝔼[X_⊥]` for every `ε` in `[0, ∞]`.
* `MeasureTheory.Supermartingale.measure_exists_le_le`: `P(∃ t, X_t ≥ ε) ≤ 𝔼[X_⊥] / ε` for a real
  `ε > 0`.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Chapter II

## Tags

maximal inequality, nonnegative supermartingale, Ville inequality, right-continuous paths,
MSC 60G44, MSC 60G42
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕] {X : ι → Ω → ℝ}

/-- The maximal inequality at finitely many times, all at or after `s`, on an event `A` known at
time `s`. -/
theorem Supermartingale.mul_measure_inter_exists_mem_finset_le (hX : Supermartingale X 𝓕 P)
    (h0 : ∀ t, 0 ≤ᵐ[P] X t) (ε : ℝ≥0∞) (J : Finset ι) :
    ∀ s, (∀ t ∈ J, s ≤ t) → ∀ A, MeasurableSet[𝓕 s] A →
      ε * P (A ∩ {ω | ∃ t ∈ J, ε ≤ ENNReal.ofReal (X t ω)})
        ≤ ∫⁻ ω in A, ENNReal.ofReal (X s ω) ∂P := by
  -- the supermartingale property for the nonnegative integral
  have hle {s t : ι} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
      ∫⁻ ω in A, ENNReal.ofReal (X t ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (X s ω) ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable t).restrict (ae_restrict_of_ae (h0 t)),
      ← ofReal_integral_eq_lintegral_ofReal (hX.integrable s).restrict (ae_restrict_of_ae (h0 s))]
    exact ENNReal.ofReal_le_ofReal (hX.setIntegral_le hst hA)
  induction J using Finset.induction_on_min with
  | empty => simp
  | insert a J haJ ih =>
    intro s hs A hA
    have hsa : s ≤ a := hs a (Finset.mem_insert_self a J)
    have hA' : MeasurableSet[𝓕 a] A := 𝓕.mono hsa A hA
    let B := {ω | ε ≤ ENNReal.ofReal (X a ω)}
    have hB : MeasurableSet[𝓕 a] B := measurableSet_le measurable_const
      (hX.stronglyMeasurable a).measurable.ennreal_ofReal
    have hBm : MeasurableSet B := 𝓕.le a B hB
    have h1 : ε * P (A ∩ B) ≤ ∫⁻ ω in A ∩ B, ENNReal.ofReal (X a ω) ∂P := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' ((𝓕.le a A hA').inter hBm) fun ω hω ↦ hω.2
    have h2 := ih a (fun t ht ↦ (haJ t ht).le) (A \ B) (hA'.diff hB)
    calc ε * P (A ∩ {ω | ∃ t ∈ insert a J, ε ≤ ENNReal.ofReal (X t ω)})
        ≤ ε * (P (A ∩ B) + P ((A \ B) ∩ {ω | ∃ t ∈ J, ε ≤ ENNReal.ofReal (X t ω)})) := by
          gcongr
          refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
          obtain ⟨hωA, t, ht, hω⟩ := hω
          by_cases hωB : ω ∈ B
          · exact Or.inl ⟨hωA, hωB⟩
          · refine Or.inr ⟨⟨hωA, hωB⟩, t, (Finset.mem_insert.1 ht).resolve_left ?_, hω⟩
            rintro rfl
            exact hωB hω
      _ ≤ ∫⁻ ω in A ∩ B, ENNReal.ofReal (X a ω) ∂P
            + ∫⁻ ω in A \ B, ENNReal.ofReal (X a ω) ∂P := by
          rw [mul_add]
          exact add_le_add h1 h2
      _ = ∫⁻ ω in A, ENNReal.ofReal (X a ω) ∂P := lintegral_inter_add_sdiff _ _ hBm
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal (X s ω) ∂P := hle hsa hA

variable [OrderBot ι]

/-- The maximal inequality at the times of a countable set. -/
theorem Supermartingale.mul_measure_exists_mem_le_of_countable (hX : Supermartingale X 𝓕 P)
    (h0 : ∀ t, 0 ≤ᵐ[P] X t) (ε : ℝ≥0∞) {S : Set ι} (hS : S.Countable) :
    ε * P {ω | ∃ t ∈ S, ε ≤ ENNReal.ofReal (X t ω)} ≤ ENNReal.ofReal (∫ ω, X ⊥ ω ∂P) := by
  have := hS.to_subtype
  classical
  let E (J : Finset S) := {ω | ∃ t ∈ J.image Subtype.val, ε ≤ ENNReal.ofReal (X t ω)}
  have hE : {ω | ∃ t ∈ S, ε ≤ ENNReal.ofReal (X t ω)} = ⋃ J, E J := by
    ext ω
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_image]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨{⟨t, ht⟩}, t, ⟨⟨t, ht⟩, Finset.mem_singleton_self _, rfl⟩, h⟩,
      fun ⟨_, t, ⟨s, _, hs⟩, h⟩ ↦ ⟨t, hs ▸ s.2, h⟩⟩
  have hmono : Monotone E := fun J K hJK ω ⟨t, ht, h⟩ ↦ ⟨t, Finset.image_subset_image hJK ht, h⟩
  rw [hE, hmono.directed_le.measure_iUnion, ENNReal.mul_iSup,
    ofReal_integral_eq_lintegral_ofReal (hX.integrable ⊥) (h0 ⊥)]
  refine iSup_le fun J ↦ ?_
  simpa only [Set.univ_inter, Measure.restrict_univ] using
    hX.mul_measure_inter_exists_mem_finset_le h0 ε (J.image Subtype.val) ⊥ (fun _ _ ↦ bot_le)
      Set.univ MeasurableSet.univ

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **The maximal inequality for nonnegative right-continuous supermartingales.** Let `X` be a
supermartingale that is nonnegative almost surely at each time and has right-continuous paths
almost surely. Then `ε · P(sup_t X_t ≥ ε) ≤ 𝔼[X_⊥]`, the supremum over all times and `⊥` the first
time. It holds for every `ε` in `[0, ∞]`; at `ε = ∞` it says that the supremum is almost surely
finite. -/
theorem Supermartingale.mul_measure_le_iSup_le (hX : Supermartingale X 𝓕 P)
    (h0 : ∀ t, 0 ≤ᵐ[P] X t) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (ε : ℝ≥0∞) :
    ε * P {ω | ε ≤ ⨆ t, ENNReal.ofReal (X t ω)} ≤ ENNReal.ofReal (∫ ω, X ⊥ ω ∂P) := by
  obtain ⟨S, -, hS, hSV⟩ := exists_countable_subset_mem_closure_inter_Ici (Set.univ : Set ι)
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_
  refine le_trans ?_ (hX.mul_measure_exists_mem_le_of_countable h0 a hS)
  refine mul_le_mul_right (hb.le.trans (measure_mono_ae ?_)) a
  filter_upwards [hc] with ω hω h
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 (ha.trans_le h)
  have hright : ContinuousWithinAt (fun s ↦ ENNReal.ofReal (X s ω)) (Set.Ici t) t :=
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_Ioi_iff_Ici.1 (hω t))
  have : (𝓝[S ∩ Set.Ici t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hSV t (Set.mem_univ t))
  have hle : 𝓝[S ∩ Set.Ici t] t ≤ 𝓝[≥] t := nhdsWithin_mono t Set.inter_subset_right
  obtain ⟨s, hs, hsS⟩ := (((hright.eventually (lt_mem_nhds ht)).filter_mono hle).and
    self_mem_nhdsWithin).exists
  exact ⟨s, hsS.1, hs.le⟩

/-- **The maximal inequality, for a real level.** A nonnegative right-continuous supermartingale is
ever at least `ε > 0` with probability at most `𝔼[X_⊥] / ε`. -/
theorem Supermartingale.measure_exists_le_le (hX : Supermartingale X 𝓕 P)
    (h0 : ∀ t, 0 ≤ᵐ[P] X t) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t, ε ≤ X t ω} ≤ ENNReal.ofReal ((∫ ω, X ⊥ ω ∂P) / ε) := by
  rw [ENNReal.ofReal_div_of_pos hε, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hε))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ (hX.mul_measure_le_iSup_le h0 hc (ENNReal.ofReal ε))
  refine mul_le_mul_right (measure_mono ?_) _
  rintro ω ⟨t, ht⟩
  exact (ENNReal.ofReal_le_ofReal ht).trans (le_iSup (fun t ↦ ENNReal.ofReal (X t ω)) t)

end MeasureTheory
