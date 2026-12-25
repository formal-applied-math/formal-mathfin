/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A stop loss and a profit target on a position without drift

A trader holds a position whose gain is `σ X_t`, where `X` is a Brownian motion under the pricing
law and `σ > 0` is the volatility of the gain. The position is closed at the first time the gain
is `−L` (the stop loss) or `G` (the target).

* The target is reached with probability `L / (L + G)`, whatever `σ` is. With a stop at `1` and a
  target of `99` this is one percent. `Applications/CreditLineTarget.lean` proves that no strategy
  with the credit line `L` does better on a finite horizon. This position is held until it is
  closed, with no horizon, and has exactly that probability.
* The mean holding time is `L G / σ²`. With `L = 1`, `G = 99` and `σ = 3` it is `11`.
* A trader without a stop who waits for a gain of `G` gets it almost surely
  (`IsBrownianReal.ae_hittingAfter_Ici_ne_top`). The probability that
  the loss is at least `L` at some time before is `G / (L + G)`, positive for every `L`, so no
  credit line is enough.

The gain has no drift, trading is free, and the position is closed exactly at the level it reaches,
since the path has no jumps.

## Main results

* `measureReal_target_eq`: the probability of the target.
* `integral_holdingTime`: the mean holding time.
* `measureReal_loss_before_target`: the probability of a loss of `L` before the target.
* `stop_one_target_ninetynine`: the numbers above.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Example 4.2 and
  Calculation 4.15

## Tags

stop loss, profit target, credit line, doubling strategy, exit time, gambler's ruin, JEL G11,
MSC 60J65
-/

@[expose] public section

namespace MathFinLib.Examples.StopLossTarget

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {σ L G : ℝ}

/-- The gain at time `t` of a position with volatility `σ`. -/
def gain (σ : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := σ * X t ω

/-- The time at which the position is closed: the first time the gain is `−L` or `G`. -/
noncomputable def closingTime (σ L G : ℝ) (X : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (gain σ X) (Ioo (-L) G)ᶜ 0

omit mΩ in
/-- The position is closed when `X` leaves the interval `(−L/σ, G/σ)`. -/
theorem closingTime_eq (hσ : 0 < σ) :
    closingTime σ L G X = hittingAfter X (Ioo (-L / σ) (G / σ))ᶜ 0 := by
  change hittingAfter X ((σ * ·) ⁻¹' (Ioo (-L) G)ᶜ) 0 = _
  rw [preimage_compl, preimage_const_mul_Ioo₀ _ _ hσ]

/-- **The probability of the target.** A position without drift, closed at a loss of `L` or a gain
of `G`, is closed at the gain with probability `L / (L + G)`. -/
theorem measureReal_target_eq (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (hσ : 0 < σ) (hL : 0 < L) (hG : 0 < G) :
    P.real {ω | stoppedValue (gain σ X) (closingTime σ L G X) ω = G} = L / (L + G) := by
  have h := hB.measureReal_stoppedValue_eq_upper hX hc (lo := -L / σ) (hi := G / σ)
    (div_neg_of_neg_of_pos (neg_lt_zero.2 hL) hσ) (div_pos hG hσ)
  rw [← closingTime_eq hσ] at h
  simp only [stoppedValue, gain, eq_div_iff hσ.ne'] at h ⊢
  simp only [mul_comm σ, h]
  rw [show G / σ - -L / σ = (L + G) / σ by ring, neg_div,
    div_div_div_cancel_right₀ hσ.ne', neg_div, neg_neg]

/-- **The mean holding time** of the position is `L G / σ²`. -/
theorem integral_holdingTime (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (hσ : 0 < σ) (hL : 0 < L) (hG : 0 < G) :
    ∫ ω, ((closingTime σ L G X ω).untopA : ℝ) ∂P = L * G / σ ^ 2 := by
  rw [closingTime_eq hσ, (hB.integral_exitTime_Ioo hX hc
    (div_neg_of_neg_of_pos (neg_lt_zero.2 hL) hσ) (div_pos hG hσ)).2]
  field_simp

/-- **The loss of a trader without a stop.** The probability that the loss is at least `L` at a time
before the gain first reaches `G` is `G / (L + G)`. -/
theorem measureReal_loss_before_target (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (hσ : 0 < σ) (hL : 0 < L) (hG : 0 < G) :
    P.real {ω | ∃ t : ℝ≥0, t < hittingAfter (gain σ X) (Ici G) 0 ω ∧ gain σ X t ω ≤ -L}
      = G / (L + G) := by
  have h := hB.measureReal_exists_le_before_hittingAfter_Ici hX hc (lo := -L / σ) (hi := G / σ)
    (div_neg_of_neg_of_pos (neg_lt_zero.2 hL) hσ) (div_pos hG hσ)
  have he : hittingAfter (gain σ X) (Ici G) 0 = hittingAfter X (Ici (G / σ)) 0 := by
    change hittingAfter X ((σ * ·) ⁻¹' Ici G) 0 = _
    rw [preimage_const_mul_Ici₀ _ hσ]
  simp only [le_div_iff₀ hσ] at h
  simp only [he, gain, mul_comm σ, h]
  rw [show G / σ - -L / σ = (L + G) / σ by ring, div_div_div_cancel_right₀ hσ.ne']

/-- A stop at `1` and a target of `99`, at a volatility of `3`: the target is reached with
probability one percent, and the mean holding time is `11`. -/
theorem stop_one_target_ninetynine (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t ↦ X t ω) :
    P.real {ω | stoppedValue (gain 3 X) (closingTime 3 1 99 X) ω = 99} = 1 / 100 ∧
      ∫ ω, ((closingTime 3 1 99 X ω).untopA : ℝ) ∂P = 11 := by
  rw [measureReal_target_eq hB hX hc (by norm_num) one_pos (by norm_num),
    integral_holdingTime hB hX hc (by norm_num) one_pos (by norm_num)]
  norm_num

end MathFinLib.Examples.StopLossTarget
