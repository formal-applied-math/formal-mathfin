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

## Main results

* `measurableSet_le_snellContactOn`: by date `n` it is known whether the first contact
  `snellContactOn` (`FiniteBellmanOptimality.lean`) is at or after `n`.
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

/-- The Doob predictable part of the scheduled Snell envelope is nonincreasing almost surely. -/
theorem predictablePart_scheduledSnell_antitone [IsProbabilityMeasure P]
    (hZ : Adapted 𝓕 Z) (hi : ∀ n, Integrable (Z n) P) (N : ℕ) :
    ∀ᵐ ω ∂P, Antitone fun n ↦ predictablePart (snellEnvelope P 𝓕 E Z N) 𝓕 P n ω :=
  (snellEnvelope_supermartingale hZ hi N).ae_antitone_predictablePart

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
