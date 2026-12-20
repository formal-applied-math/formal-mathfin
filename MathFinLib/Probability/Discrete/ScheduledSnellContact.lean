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
* `predictablePart_scheduledSnell_antitone`: the predictable part is almost surely nonincreasing.
* `predictablePart_eq_zero_through_snellContactOn`: the predictable part remains zero through
  first eligible contact, almost surely.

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

/-- By date `n` it is known whether first contact occurs at or after `n`. -/
theorem measurableSet_le_snellContactOn (hZ : Adapted 𝓕 Z) (N n : ℕ) :
    MeasurableSet[𝓕 n] {ω | n ≤ snellContactOn P 𝓕 E Z N ω} := by
  let τ := snellContactOn P 𝓕 E Z N
  have he : {ω | n ≤ τ ω} = {ω | (n : WithTop ℕ) ≤ (τ ω : WithTop ℕ)} := by
    refine Set.ext fun ω ↦ ?_
    change n ≤ τ ω ↔ (n : WithTop ℕ) ≤ (τ ω : WithTop ℕ)
    exact (WithTop.coe_le_coe : (n : WithTop ℕ) ≤ (τ ω : WithTop ℕ) ↔ n ≤ τ ω).symm
  change MeasurableSet[𝓕 n] {ω | n ≤ τ ω}
  rw [he]
  exact (snellContactOn_stopping (P := P) (E := E) hZ N).measurableSet_ge_of_countable n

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

/-- The Doob predictable part of the scheduled Snell envelope is nonincreasing almost surely. -/
theorem predictablePart_scheduledSnell_antitone [IsProbabilityMeasure P]
    (hZ : Adapted 𝓕 Z) (hi : ∀ n, Integrable (Z n) P) (N : ℕ) :
    ∀ᵐ ω ∂P, Antitone fun n ↦ predictablePart (snellEnvelope P 𝓕 E Z N) 𝓕 P n ω := by
  let U := snellEnvelope P 𝓕 E Z N
  have hU : Supermartingale U 𝓕 P := snellEnvelope_supermartingale hZ hi N
  have hstep (n : ℕ) : predictablePart U 𝓕 P (n + 1) ≤ᵐ[P] predictablePart U 𝓕 P n := by
    filter_upwards [predictablePart_succ_ae_eq hU.stronglyAdapted hU.integrable n,
      hU.condExp_ae_le n.le_succ] with ω he hd
    rw [he, add_sub_assoc]
    exact add_le_of_nonpos_right (sub_nonpos.mpr hd)
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  exact antitone_nat_of_succ_le hω

/-- The Doob predictable part stays zero until and including first eligible contact. -/
theorem predictablePart_eq_zero_through_snellContactOn [IsProbabilityMeasure P]
    (hZ : Adapted 𝓕 Z) (hi : ∀ n, Integrable (Z n) P) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ n ≤ snellContactOn P 𝓕 E Z N ω,
      predictablePart (snellEnvelope P 𝓕 E Z N) 𝓕 P n ω = 0 := by
  have hU := snellEnvelope_stronglyAdapted (P := P) (X := E) hZ N
  filter_upwards [ae_all_iff.2 (predictablePart_succ_ae_eq hU (snellEnvelope_integrable hi N))]
    with ω hω
  intro n
  induction n with
  | zero => simp [predictablePart_zero]
  | succ n ih =>
    intro hn
    have hτ := Nat.lt_of_succ_le hn
    rw [hω n, snellContactOn_before N n ω hτ, add_sub_cancel_right]
    exact ih hτ.le

end MathFinLib
