/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Analysis.WeakStarConvergence
import MathFinLib.Probability.Analysis.KreinSmulianCone
public import MathFinLib.Probability.Analysis.L1Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Weak-star closed convex sets and bounded convergence

In `L∞` of a probability space, a convex set is weak-star closed exactly when it
is closed under uniformly bounded almost sure limits. In the harder direction,
a point outside the set can be separated in `L¹` from each bounded part of the set. Use `L¹`
duality twice, first to turn the separating functional on `L¹` into an integrable test, then to
pass from the bounded parts to the whole set by the Krein–Šmulian theorem.

## Main definitions

* `Lp.ClosedUnderBoundedConvergence` requires closure under almost sure limits of uniformly
  bounded sequences.

## Main results

* `Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence` characterises the weak-star
  closed convex sets of real bounded random variables on a probability space.

## References

* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Section 2.6

## Tags

Fatou property, weak-star closed convex set, bounded convergence, Krein–Šmulian, MSC 46E30
-/

@[expose] public section

open Filter Set Metric
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Closure under almost sure limits of uniformly bounded sequences. -/
def Lp.ClosedUnderBoundedConvergence (K : Set (Lp ℝ ∞ P)) : Prop :=
  ∀ (u : ℕ → Lp ℝ ∞ P) (f : Lp ℝ ∞ P), (∀ n, u n ∈ K) →
    (∃ c : ℝ, ∀ n, ∀ᵐ ω ∂P, ‖u n ω‖ ≤ c) →
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) → f ∈ K

/-- A bounded payoff is integrable under every absolutely continuous finite measure. -/
lemma MemLp.integrable_of_ac_top {Q : Measure Ω} [IsFiniteMeasure Q] {f : Ω → ℝ}
    (hf : MemLp f ∞ P) (h : Q ≪ P) : Integrable f Q :=
  Integrable.of_bound (hf.aestronglyMeasurable.mono_ac h) _
    (h.ae_le (ae_le_lpNorm_exponent_top hf))

namespace Lp

/-- The chosen representative of an essentially bounded payoff is bounded by its norm
almost surely. -/
lemma ae_le_norm_top (x : Lp ℝ ∞ P) : ∀ᵐ ω ∂P, ‖x ω‖ ≤ ‖x‖ := by
  simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp x)

variable [IsProbabilityMeasure P]

/-- A point outside the set stays outside the `L¹` closure of each bounded part of it. -/
lemma toL1_notMem_closure {K : Set (Lp ℝ ∞ P)}
    (hs : Lp.ClosedUnderBoundedConvergence K) {x : Lp ℝ ∞ P} (hx : x ∉ K) (r : ℝ) :
    toL1OfProb ∞ x ∉ closure (toL1OfProb ∞ '' (K ∩ closedBall 0 r)) := by
  intro h
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp h
  choose u hu he using hv
  have hlim : Tendsto (fun n ↦ toL1OfProb ∞ (u n)) atTop (𝓝 (toL1OfProb ∞ x)) := by
    simpa only [he] using ht
  obtain ⟨s, _, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine hx (hs (fun n ↦ u (s n)) x (fun n ↦ (hu (s n)).1) ⟨r, fun n ↦ ?_⟩ hseq)
  have hn : ‖u (s n)‖ ≤ r := mem_closedBall_zero_iff.mp (hu (s n)).2
  exact (ae_le_norm_top (u (s n))).mono fun _ hω ↦ hω.trans hn

/-- The weak-star closure of each bounded part of a convex set closed under bounded convergence
stays inside the set. -/
lemma weakStarClosure_inter_closedBall_subset {K : Set (Lp ℝ ∞ P)}
    (hc : Convex ℝ K) (hs : Lp.ClosedUnderBoundedConvergence K) (r : ℝ) :
    Lp.weakStarClosure (K ∩ closedBall 0 r) ⊆ K := by
  intro x hx
  by_contra hn
  have hv := (hc.inter (convex_closedBall 0 r)).linear_image (toL1OfProb (Q := P) ∞).toLinearMap
  obtain ⟨F, a, hF, ha⟩ := geometric_hahn_banach_closed_point hv.closure
    isClosed_closure (toL1_notMem_closure hs hn r)
  obtain ⟨v, _, he⟩ := Lp.exists_bounded_dual F
  have hm (y : Lp ℝ ∞ P) : Lp.integralPairing P y (toL1OfProb ∞ v) = F (toL1OfProb ∞ y) := by
    rw [Lp.integralPairing_apply, he]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm (y ω) (v ω))
  have hle : Lp.integralPairing P x (toL1OfProb ∞ v) ≤ a :=
    closure_minimal (X := WeakBilin (Lp.integralPairing P))
      (t := {y | Lp.integralPairing P y (toL1OfProb ∞ v) ≤ a})
      (fun y hy ↦ (hm y).trans_le (hF _ (subset_closure ⟨y, hy, rfl⟩)).le)
      (isClosed_le (WeakBilin.eval_continuous _ _) continuous_const) hx
  exact (ha.trans_eq (hm x).symm).not_ge hle

lemma integralPairing_rep (F : Lp ℝ 1 P →L[ℝ] ℝ) :
    ∃ x : Lp ℝ ∞ P, ‖x‖ ≤ ‖F‖ ∧ ∀ z, Lp.integralPairing P x z = F z := by
  obtain ⟨x, hx, he⟩ := Lp.exists_bounded_dual F
  refine ⟨x, ?_, fun z ↦ by rw [Lp.integralPairing_apply, he]⟩
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg F) hx

/-- **Weak-star closed convex sets.** A convex set of bounded functions is weak-star closed exactly
when it is closed under uniformly bounded almost sure convergence. -/
theorem weakStarClosure_eq_iff_closedUnderBoundedConvergence
    {K : Set (Lp ℝ ∞ P)} (hc : Convex ℝ K) :
    Lp.weakStarClosure K = K ↔ Lp.ClosedUnderBoundedConvergence K := by
  constructor
  · rintro he u f hu ⟨c, hb⟩ ht
    exact he ▸ Lp.mem_weakStarClosure_of_bounded_convergence hu hb ht
  · intro hs
    have hv (x : Lp ℝ ∞ P) : Continuous (Lp.integralPairing P x) :=
      (((ContinuousLinearMap.mul ℝ ℝ).lpPairing P ∞ 1) x).continuous
    exact ((WeakBilin.isClosed_iff_closure_inter_closedBall_subset (Lp.integralPairing P)
      integralPairing_rep hc hv).2 (weakStarClosure_inter_closedBall_subset hc hs)).closure_eq

end Lp

end MeasureTheory
