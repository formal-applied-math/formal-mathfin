/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.FiniteBellmanOptimality
public import MathFinLib.Probability.Discrete.DoobDecomposition

/-!
# First contact on a prescribed exercise schedule

For a Snell envelope with a restricted exercise set, first contact only tests the
payoff at permitted dates. Maturity is always eligible. Before first contact, the
envelope equals its conditional continuation value, including at dates with no
exercise right. The Doob predictable part is therefore constant before contact.

## Main definitions

* `snellContactOn`: first contact of the envelope with the reward on the exercise schedule.

## Main results

* `snellContactOn_spec`: the contact lies on the schedule or is maturity and the envelope pays
  the reward there.
* `snellContactOn_before`: continuation equals the envelope before the first contact.
* `predictablePart_succ_ae_eq`: the one-step change of the Doob predictable part as a
  conditional expectation of the next value less the current value.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.3.

## Tags

Snell envelope, Bermudan exercise, stopping time, Doob decomposition, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter

namespace MathFinLib

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {E : Set ℕ} {Z : ℕ → Ω → ℝ}

/-- The first contact at a date in `E` or at maturity `N`. -/
noncomputable def snellContactOn (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (E : Set ℕ) (Z : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℕ := by
  classical
  exact hittingBtwn (fun n ω ↦ if n ∈ E ∨ n = N then
    snellEnvelope P 𝓕 E Z N n ω - Z (min n N) ω else 1) {0} 0 N

theorem snellContactOn_le (N : ℕ) (ω : Ω) : snellContactOn P 𝓕 E Z N ω ≤ N := by
  classical
  exact hittingBtwn_le ω

/-- When every date is permitted, the scheduled rule is the usual first contact. -/
theorem snellContactOn_univ (N : ℕ) : snellContactOn P 𝓕 univ Z N = snellContact P 𝓕 Z N := by
  classical
  simp [snellContactOn, snellContact]

/-- The first permitted contact is a stopping time. -/
theorem snellContactOn_stopping (hZ : Adapted 𝓕 Z) (N : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ (snellContactOn P 𝓕 E Z N ω : WithTop ℕ) := by
  classical
  unfold snellContactOn
  refine Adapted.isStoppingTime_hittingBtwn ?_ (measurableSet_singleton 0)
  intro n
  by_cases hn : n ∈ E ∨ n = N
  · simp only [ite_eq_left hn]
    change Measurable[𝓕 n] (snellEnvelope P 𝓕 E Z N n - Z (min n N))
    exact (snellEnvelope_stronglyAdapted hZ N n).measurable.sub
      ((hZ (min n N)).mono (𝓕.mono (min_le_left _ _)) le_rfl)
  · simpa only [ite_eq_right hn] using (measurable_const : Measurable[𝓕 n] (fun _ : Ω ↦ (1 : ℝ)))

/-- At first contact the exercise date is eligible and the value equals its payoff. -/
theorem snellContactOn_spec (N : ℕ) (ω : Ω) :
    (snellContactOn P 𝓕 E Z N ω ∈ E ∨ snellContactOn P 𝓕 E Z N ω = N) ∧
    snellEnvelope P 𝓕 E Z N (snellContactOn P 𝓕 E Z N ω) ω =
      Z (snellContactOn P 𝓕 E Z N ω) ω := by
  classical
  let gap (n : ℕ) (ω : Ω) := if n ∈ E ∨ n = N then
    snellEnvelope P 𝓕 E Z N n ω - Z (min n N) ω else 1
  have he : ∃ n ∈ Icc 0 N, gap n ω ∈ ({0} : Set ℝ) :=
    ⟨N, ⟨Nat.zero_le _, le_rfl⟩, by simp [gap, snellEnvelope_after_horizon le_rfl]⟩
  have hz : gap (snellContactOn P 𝓕 E Z N ω) ω ∈ ({0} : Set ℝ) := hittingBtwn_mem_set he
  have hτ := snellContactOn_le (P := P) (𝓕 := 𝓕) (E := E) (Z := Z) N ω
  by_cases h : snellContactOn P 𝓕 E Z N ω ∈ E ∨ snellContactOn P 𝓕 E Z N ω = N
  · exact ⟨h, sub_eq_zero.mp (by simpa [gap, h, min_eq_left hτ] using hz)⟩
  · simp [gap, h] at hz

/-- Prior to the first permitted contact, the envelope equals conditional continuation. -/
theorem snellContactOn_before (N i : ℕ) (ω : Ω)
    (hi : i < snellContactOn P 𝓕 E Z N ω) :
    P[snellEnvelope P 𝓕 E Z N (i + 1) | 𝓕 i] ω = snellEnvelope P 𝓕 E Z N i ω := by
  classical
  have hiN : i < N := hi.trans_le (snellContactOn_le N ω)
  by_cases hE : i ∈ E
  · unfold snellContactOn at hi
    have hn := notMem_of_lt_hittingBtwn (s := ({0} : Set ℝ)) hi (Nat.zero_le i)
    have hne : snellEnvelope P 𝓕 E Z N i ω ≠ Z i ω := by
      simpa only [ite_eq_left (Or.inl hE), mem_singleton_iff, min_eq_left hiN.le, sub_eq_zero]
        using hn
    have hdom : Z i ω ≤ snellEnvelope P 𝓕 E Z N i ω := by
      simpa only [min_eq_left hiN.le] using
        snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z) (N := N) (Or.inl hE) ω
    have hlt := lt_of_le_of_ne hdom hne.symm
    have hrec := congrFun (snellEnvelope_succ_of_mem (P := P) (𝓕 := 𝓕) (Z := Z) hiN hE) ω
    rw [hrec] at hlt
    exact (hrec.trans (max_eq_right ((lt_max_iff.mp hlt).resolve_left (lt_irrefl _)).le)).symm
  · exact congrFun (snellEnvelope_succ_of_notMem (P := P) (𝓕 := 𝓕) (Z := Z) hiN hE).symm ω

/-- The predictable increment subtracts the known current value from expected next value. -/
theorem predictablePart_succ_ae_eq [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : StronglyAdapted 𝓕 U) (hi : ∀ n, Integrable (U n) P) (n : ℕ) :
    predictablePart U 𝓕 P (n + 1) =ᵐ[P]
      fun ω ↦ predictablePart U 𝓕 P n ω + P[U (n + 1) | 𝓕 n] ω - U n ω := by
  have hself := condExp_of_stronglyMeasurable (𝓕.le n) (hU n) (hi n)
  filter_upwards [condExp_sub (hi (n + 1)) (hi n) (𝓕 n)] with ω hω
  rw [predictablePart_add_one, Pi.add_apply, hω, Pi.sub_apply, hself, add_sub_assoc]

end MathFinLib
