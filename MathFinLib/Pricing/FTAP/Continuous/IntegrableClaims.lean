/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.LowerBoundedClaims
public import MathFinLib.Pricing.FTAP.Continuous.TerminalDuality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# When is a claim superhedgeable for finite capital?

An equivalent local martingale law is tested on bounded elementary gains.
A countable mixture therefore remains a pricing law. If expectations of
an integrable claim could grow arbitrarily large, weighting a suitable
sequence of laws geometrically would give a law under which the claim
fails to be integrable.

Under NFLVR this gives a finite, attained superhedging price for every
measurable claim bounded below and integrable under each equivalent local
martingale law.
No separate bound on the set of expectations is required.

## Main results

* `sum_mem_localMartingaleLaws` gives closure under countable mixtures.
* `bddAbove_localMartingaleValues` bounds all valuations from one integrability test per law.
* `isLeast_superhedge_sSup_of_bddBelow` proves attainment at the supremum.
* `exists_superhedge_iff_integrable` characterizes finite superhedgeability.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]

## Tags

superhedging, integrability, local martingale measure, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P : Measure Ω} {f : Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))

include ha hc

/-- The equivalent local martingale laws are closed under countable mixtures. -/
theorem sum_mem_localMartingaleLaws {ι : Type*} [Countable ι]
    {Q : ι → Measure Ω} (hQ : ∀ i, Q i ∈ localMartingaleLaws 𝓕 P S)
    {w : ι → ℝ≥0∞} (hw : ∑' i, w i = 1) :
    (Measure.sum fun i ↦ w i • Q i) ∈ localMartingaleLaws 𝓕 P S := by
  let R := Measure.sum fun i ↦ w i • Q i
  have hprob (i) := (hQ i).1.isProb
  have hr : IsProbabilityMeasure R := by
    constructor
    simp [R, Measure.sum_apply, hw]
  have hrp : R ≪ P := by
    intro A hA
    unfold R
    rw [Measure.sum_apply_of_countable, tsum_eq_zero_iff]
    exact fun i ↦ ((hQ i).1.ac.smul_left (w i)) hA
  have hpr : P ≪ R := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      simp [h] at hw
    intro A hA
    apply (hQ i).1.ac'
    apply Measure.absolutelyContinuous_smul hi
    exact le_antisymm ((Measure.le_sum (fun i ↦ w i • Q i) i A).trans_eq hA) bot_le
  refine ⟨⟨hr, hrp, hpr⟩, (integral_zero_localizedGains_iff hrp ha hc).mp ?_⟩
  intro x hx
  have hi := (Lp.memLp x).integrable_of_ac_top hrp
  rw [integral_sum_measure hi]
  refine (tsum_congr (g := fun _ ↦ (0 : ℝ)) ?_).trans tsum_zero
  intro i
  rw [integral_smul_measure, (integral_zero_localizedGains_iff
    (hQ i).1.ac ha hc).mpr (hQ i).2 x hx, smul_zero]

/-- Integrability law by law already bounds the set of expectations above. -/
theorem bddAbove_localMartingaleValues
    (hi : ∀ Q ∈ localMartingaleLaws 𝓕 P S, Integrable f Q) :
    BddAbove (localMartingaleValues 𝓕 P S f) := by
  let w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  have hp (n) : 0 < w n := by unfold w; positivity
  have hw : (∑' n, ENNReal.ofReal (w n)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hp n).le) (summable_geometric_two' 1),
      tsum_geometric_two', ENNReal.ofReal_one]
  by_contra h
  have hlarge (n : ℕ) : ∃ Q ∈ localMartingaleLaws 𝓕 P S, (n : ℝ) / w n < ∫ ω, f ω ∂Q := by
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hn⟩ := not_bddAbove_iff.mp h (n / w n)
    exact ⟨Q, hQ, hn⟩
  choose Q hQ hlarge using hlarge
  let R := Measure.sum fun n ↦ ENNReal.ofReal (w n) • Q n
  have hR := sum_mem_localMartingaleLaws ha hc hQ hw
  have hiR := (hi R hR).norm
  obtain ⟨n, hn⟩ := exists_nat_gt (∫ ω, ‖f ω‖ ∂R)
  have hle : ENNReal.ofReal (w n) • Q n ≤ R :=
    Measure.le_sum (fun n ↦ ENNReal.ofReal (w n) • Q n) n
  have hbound := integral_mono_measure hle (ae_of_all _ fun _ ↦ norm_nonneg _) hiR
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp n).le, smul_eq_mul] at hbound
  have hval : (∫ ω, f ω ∂Q n) ≤ ∫ ω, ‖f ω‖ ∂Q n :=
    integral_mono (hi _ (hQ n)) (hi _ (hQ n)).norm fun _ ↦ Real.le_norm_self _
  exact hn.not_ge (((div_lt_iff₀' (hp n)).mp (hlarge n)).le.trans
    ((mul_le_mul_of_nonneg_left hval (hp n).le).trans hbound))

variable [IsProbabilityMeasure P] {b : ℝ} (hf : Measurable f) (hb : ∀ᵐ ω ∂P, b ≤ f ω)
    (hn : NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S))

include hf hb hn

/-- **The least superhedging cost for claims bounded below.** The supremum is
finite and feasible when the claim is integrable under every pricing law. -/
theorem isLeast_superhedge_sSup_of_bddBelow
    (hi : ∀ Q ∈ localMartingaleLaws 𝓕 P S, Integrable f Q) :
    IsLeast {a : ℝ | Covered 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a)}
      (sSup (localMartingaleValues 𝓕 P S f)) := by
  have hex := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn
  refine ⟨(covered_sub_const_iff_of_bddBelow ha hc hf hb hn _).mpr fun Q hQ ↦
    ⟨hi Q hQ, le_csSup (bddAbove_localMartingaleValues ha hc hi) ⟨Q, hQ, rfl⟩⟩, ?_⟩
  intro a h
  apply csSup_le (hex.image _)
  rintro _ ⟨Q, hQ, rfl⟩
  exact ((covered_sub_const_iff_of_bddBelow ha hc hf hb hn a).mp h Q hQ).2

/-- A measurable claim bounded from below has a finite superhedge exactly
when it is integrable under each equivalent local martingale law. -/
theorem exists_superhedge_iff_integrable :
    (∃ a : ℝ, Covered 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a)) ↔
    ∀ Q ∈ localMartingaleLaws 𝓕 P S, Integrable f Q := by
  constructor
  · rintro ⟨a, h⟩ Q hQ
    exact ((covered_sub_const_iff_of_bddBelow ha hc hf hb hn a).mp h Q hQ).1
  · exact fun hi ↦ ⟨_, (isLeast_superhedge_sSup_of_bddBelow ha hc hf hb hn hi).1⟩

end MathFinLib
