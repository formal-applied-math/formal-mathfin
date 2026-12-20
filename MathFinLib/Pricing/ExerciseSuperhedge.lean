/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAP
public import MathFinLib.Probability.Discrete.SnellEnvelope

/-!
# Dynamic hedging of an exercise payoff

An exercise hedge holds a predictable portfolio and permits predictable cumulative
withdrawals. Discounted wealth equals initial capital plus discounted trading gains
less cumulative consumption, and must cover the reward at every permitted exercise
date, including maturity. Under an equivalent martingale measure, the gross wealth
dominates discounted wealth after withdrawals. Snell minimality therefore bounds every
hedging capital below by the initial Snell value.

## Main definitions

* `IsExerciseSuperhedge`: a bounded predictable hedge with increasing consumption.

## Main results

* `IsExerciseSuperhedge.initialSnellValue_le`: every such hedge starts from capital at least
  the initial Snell value under an equivalent martingale measure.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.3.
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  Theorems 4.4.2–4.4.4 for the American binomial hedge.

## Tags

American exercise, Bermudan exercise, superhedging, predictable trading, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An exercise hedge covers the discounted reward at every eligible date and at maturity.
The cash withdrawals are recorded by the predictable cumulative consumption `C`. -/
structure IsExerciseSuperhedge (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (S : ℕ → Ω → F)
    (E : Set ℕ) (Z : ℕ → Ω → ℝ) (N : ℕ) (x : ℝ) (φ : ℕ → Ω → F) (C : ℕ → Ω → ℝ) : Prop where
  holdings_predictable : ∀ n < N, StronglyMeasurable[𝓕 n] (φ (n + 1))
  holdings_bounded : ∃ K : ℝ, ∀ n ≤ N, ∀ ω, ‖φ n ω‖ ≤ K
  consumption_predictable : ∀ n < N, StronglyMeasurable[𝓕 n] (C (n + 1))
  consumption_zero : C 0 = 0
  consumption_increasing : ∀ n < N, C n ≤ C (n + 1)
  dominates : ∀ n ≤ N, (n ∈ E ∨ n = N) → ∀ ω,
    Z n ω ≤ x + martingaleTransform φ S n ω - C n ω

namespace IsExerciseSuperhedge

variable {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {S : ℕ → Ω → F} {E : Set ℕ} {Z : ℕ → Ω → ℝ}
  {N : ℕ} {x : ℝ} {φ : ℕ → Ω → F} {C : ℕ → Ω → ℝ}

/-- Increasing cumulative consumption started at zero is nonnegative through the horizon. -/
theorem consumption_nonneg (h : IsExerciseSuperhedge 𝓕 S E Z N x φ C) (n : ℕ) (hn : n ≤ N) :
    0 ≤ C n := by
  induction n with
  | zero => rw [h.consumption_zero]
  | succ n ih => exact (ih (Nat.le_of_succ_le hn)).trans (h.consumption_increasing n hn)

variable [CompleteSpace F]

/-- Under an equivalent martingale measure for the discounted assets, the initial value
of the Snell envelope is a lower bound for every superhedging capital. -/
theorem initialSnellValue_le {P Q : Measure Ω} (h : IsExerciseSuperhedge 𝓕 S E Z N x φ C)
    (hQ : IsEMM 𝓕 P S N Q) (hZ : ∀ n, Integrable (Z n) Q) {v : ℝ}
    (hzero : snellEnvelope Q 𝓕 E Z N 0 = fun _ ↦ v) : v ≤ x := by
  have := hQ.isProb
  obtain ⟨G, hG, hpref⟩ := hQ.exists_martingale_gains_eq_through_horizon
    h.holdings_predictable h.holdings_bounded
  have hw := (martingale_const 𝓕 Q x).add hG
  have hbound (n : ℕ) (hn : n ≤ N) (he : n ∈ E ∨ n = N) :
      Z n ≤ᵐ[Q] ((fun _ _ ↦ x) + G) n := ae_of_all _ fun ω ↦ by
    change Z n ω ≤ x + G n ω
    rw [hpref n hn]
    exact (h.dominates n hn he ω).trans (sub_le_self _ (h.consumption_nonneg n hn ω))
  have hle := snellEnvelope_le_supermartingale hw.supermartingale hZ hbound (Nat.zero_le N)
  rw [hzero, hpref 0 (Nat.zero_le N), martingaleTransform_zero] at hle
  simpa only [Pi.add_apply, Pi.zero_apply, add_zero, eventually_const] using hle

end IsExerciseSuperhedge

end MathFinLib
