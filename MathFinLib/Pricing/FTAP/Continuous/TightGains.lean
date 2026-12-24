/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Bounded profits from the absence of vanishing-risk trades

Suppose that the payoffs in a convex cone, for example a linear space, can cover no
non-null event at arbitrarily small sure loss. Then its payoffs with a fixed lower
bound are bounded in probability.

The probabilistic step selects a fixed event and finite blocks of trials. If
the success probabilities stay bounded below, every sufficiently late selected
block succeeds at every point of that event. No independence is required.

## Main definitions

* `Payoff.NoSmallLoss` excludes covering a fixed non-null event at arbitrarily small loss.

## Main results

* `exists_event_subset_windows` selects a fixed event covered by successive finite blocks.
* `Payoff.NoSmallLoss.bounded_in_probability` controls all gains above a given floor.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

boundedness in probability, vanishing risk, terminal gains, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- Success probabilities bounded away from zero imply a positive-measure event
covered by a finite window of successes from every sufficiently late date. -/
lemma exists_event_subset_windows {E : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (E n))
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ n, δ ≤ P.real (E n)) :
    ∃ A : Set Ω, MeasurableSet A ∧ P A ≠ 0 ∧
      ∀ᶠ n in atTop, ∃ l : ℕ, ∀ ω ∈ A, ∃ k < l, ω ∈ E (n + k) := by
  let U (n : ℕ) := ⋃ k : ℕ, E (n + k)
  let L := ⋂ n, U n
  have hu : Antitone U := by
    intro i j hij ω hω
    obtain ⟨k, hk⟩ := mem_iUnion.mp hω
    exact mem_iUnion.mpr ⟨j - i + k, by rwa [show i + (j - i + k) = j + k by omega]⟩
  have hmU (n) : MeasurableSet (U n) := MeasurableSet.iUnion fun _ ↦ hm _
  have hmL : MeasurableSet L := MeasurableSet.iInter hmU
  have hL : P L ≠ 0 := by
    have hl := tendsto_measure_iInter_atTop (fun n ↦ (hmU n).nullMeasurableSet) hu
      ⟨0, measure_ne_top P _⟩
    have hpos : δ ≤ P.real L := by
      refine ge_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top P _)
        |>.comp hl) (Eventually.of_forall fun n ↦ (h n).trans (measureReal_mono ?_))
      exact fun ω hω ↦ mem_iUnion.mpr ⟨0, by simpa using hω⟩
    exact (measureReal_ne_zero_iff).mp (hδ.trans_le hpos).ne'
  let W (n l : ℕ) := {ω | ∃ k < l, ω ∈ E (n + k)}
  have hmW (n l) : MeasurableSet (W n l) := by
    rw [show W n l = ⋃ k, ⋃ (_ : k < l), E (n + k) by ext; simp [W]]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hm _
  have he (n) : ∃ l : ℕ, P (L \ W n l) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    have ha : Antitone fun l ↦ L \ W n l :=
      fun _ _ hab _ hx ↦ ⟨hx.1, fun ⟨k, hk, hw⟩ ↦ hx.2 ⟨k, hk.trans_le hab, hw⟩⟩
    have ht := tendsto_measure_iInter_atTop
      (fun l ↦ (hmL.diff (hmW n l)).nullMeasurableSet) ha ⟨0, measure_ne_top P _⟩
    have hz : (⋂ l, L \ W n l) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ω hω
      have hw := mem_iInter.mp hω
      obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp (hw 0).1 n)
      exact (hw (k + 1)).2 ⟨k, Nat.lt_succ_self _, hk⟩
    rw [hz, measure_empty] at ht
    exact (ht.eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ n by
      exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))))).exists
  choose l hl using he
  have hs : ∑' n, P (L \ W n (l n)) < ∞ :=
    lt_of_le_of_lt (tsum_le_tsum hl) (tsum_geometric_lt_top.mpr (by simp))
  let A (N : ℕ) := ⋂ n, ⋂ (_ : N ≤ n), W n (l n)
  have ha : ∃ N, P (A N) ≠ 0 := by
    by_contra! hzero
    apply hL
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_eventually_notMem hs.ne,
      ae_all_iff.mpr (fun N ↦ (measure_eq_zero_iff_ae_notMem.mp (hzero N) : ∀ᵐ ω ∂P, ω ∉ A N))]
      with ω hw hz
    intro hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hw
    exact hz N (mem_iInter.mpr fun n ↦ mem_iInter.mpr fun hn ↦
      Classical.byContradiction fun hf ↦ hN n hn ⟨hω, hf⟩)
  obtain ⟨N, hN⟩ := ha
  refine ⟨A N, MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ hmW n _, hN, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ⟨l n, fun ω hω ↦ mem_iInter.mp (mem_iInter.mp hω n) hn⟩

namespace Payoff

variable {G : PointedCone ℝ (Ω → ℝ)}

/-- A fixed event cannot be covered at arbitrarily small sure loss unless it is null. -/
def NoSmallLoss (P : Measure Ω) (G : PointedCone ℝ (Ω → ℝ)) : Prop :=
  ∀ A : Set Ω, MeasurableSet A →
    (∀ ε : ℝ, 0 < ε → ∃ x ∈ G, ∀ᵐ ω ∂P, A.indicator (fun _ ↦ (1 : ℝ)) ω - ε ≤ x ω) → P A = 0

lemma sum_risk (n l : ℕ) :
    ∑ k ∈ Finset.range l, (1 / 2 : ℝ) ^ (n + k) ≤ (1 / 2 : ℝ) ^ n * 2 := by
  simp_rw [pow_add]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := (summable_geometric_of_lt_one (le_of_lt one_half_pos) one_half_lt_one :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k).sum_le_tsum (Finset.range l) fun _ _ ↦ by positivity
  rw [tsum_geometric_of_lt_one one_half_pos.le one_half_lt_one] at h
  exact h.trans (by norm_num)

/-- With sufficiently small sure loss, the probability of making a unit profit
is uniformly small over all payoffs. -/
theorem NoSmallLoss.probability_unit {δ : ℝ} (h : NoSmallLoss P G)
    (hm : ∀ x ∈ G, AEStronglyMeasurable x P) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ G, (∀ᵐ ω ∂P, -b ≤ x ω) → P.real {ω | 1 ≤ x ω} < δ := by
  by_contra! hn
  choose x hx hb he using fun n : ℕ ↦ hn ((1 / 2 : ℝ) ^ n) (by positivity)
  have hy (n : ℕ) := (hm (x n) (hx n)).ae_eq_mk
  obtain ⟨A, hA, hne, hw⟩ := exists_event_subset_windows
    (E := fun n ↦ {ω | 1 ≤ (hm (x n) (hx n)).mk (x n) ω})
    (fun n ↦ measurableSet_le measurable_const (hm (x n) (hx n)).stronglyMeasurable_mk.measurable)
    hδ fun n ↦ (he n).trans_eq (measureReal_congr (by
      filter_upwards [hy n] with ω hω
      exact propext_iff.1 (congrArg (1 ≤ ·) hω)))
  refine hne (h A hA fun ε hε ↦ ?_)
  have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le
      (one_half_lt_one (α := ℝ))).mul_const 2
  obtain ⟨n, ⟨l, hl⟩, hg⟩ := (hw.and (ht.eventually (ge_mem_nhds hε))).exists
  refine ⟨∑ k ∈ Finset.range l, x (n + k), G.sum_mem fun _ _ ↦ hx _, ?_⟩
  filter_upwards [ae_all_iff.mpr hb, ae_all_iff.mpr hy] with ω hω hyω
  let z (k : ℕ) := x (n + k) ω + (1 / 2 : ℝ) ^ (n + k)
  have hz (k) : 0 ≤ z k := neg_le_iff_add_nonneg.mp (hω _)
  have hd : A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ ∑ k ∈ Finset.range l, z k := by
    by_cases ha : ω ∈ A
    · obtain ⟨k, hk, hk'⟩ := hl ω ha
      rw [indicator_of_mem ha]
      refine le_trans ?_ (Finset.single_le_sum (f := z) (fun i _ ↦ hz i) (Finset.mem_range.mpr hk))
      exact le_add_of_le_of_nonneg (le_of_le_of_eq hk' (hyω _).symm) (by positivity)
    · rw [indicator_of_notMem ha]
      exact Finset.sum_nonneg fun i _ ↦ hz i
  dsimp only [z] at hd
  rw [Finset.sum_add_distrib] at hd
  rw [Finset.sum_apply]
  exact sub_le_iff_le_add.mpr (hd.trans (add_le_add le_rfl ((sum_risk n l).trans hg)))

/-- Payoffs with a common lower bound are bounded in probability. -/
theorem NoSmallLoss.bounded_in_probability (h : NoSmallLoss P G)
    (hm : ∀ x ∈ G, AEStronglyMeasurable x P) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ G, (∀ᵐ ω ∂P, -a ≤ x ω) → P.real {ω | R ≤ x ω} < δ := by
  obtain ⟨b, hb, he⟩ := h.probability_unit hm hδ
  let R := (|a| + 1) / b
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R, hR, fun x hx hx' ↦ ?_⟩
  have hbr : a ≤ b * R := by
    unfold R
    rw [mul_div_cancel₀ _ hb.ne']
    exact (le_abs_self a).trans (le_add_of_nonneg_right zero_le_one)
  have hs := he (R⁻¹ • x) (G.smul_mem (inv_nonneg.2 hR.le) hx) (by
    filter_upwards [hx'] with ω hω
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hR, neg_mul]
    exact (neg_le_neg hbr).trans hω)
  refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hs
  change 1 ≤ (R⁻¹ • x) ω
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hR, one_mul]
  exact hω

end Payoff

end MeasureTheory
