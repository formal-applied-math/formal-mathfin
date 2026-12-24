/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAPMultiState
public import Mathlib.Tactic.LinearCombination

/-!
# The market with two states

One asset is traded over one period. Its excess return is `a` in one state and `b` in the other.
This is the market `fun _ : Fin 1 ↦ ![a, b]` of `Pricing/FTAP/FTAPMultiState.lean`. With two states
the absence of arbitrage is a condition on signs: either both returns are zero, or one is positive
and the other is negative.

A martingale measure gives the two states weights for which the mean return is zero, so it writes
`0` as an average of `a` and `b`. When `a ≠ b` there is only one way to do this. The state with
return `a` has the weight `b / (b - a)`, and by symmetry the state with return `b` has the weight
`a / (a - b)`. One function, `centringWeight`, gives both.

`Pricing/PricingKernel.lean` discounts these weights to state prices, and
`Models/Binomial/BinomialFromFTAP.lean` finds the risk-neutral probability of the binomial model
among them.

## Main definitions

* `centringWeight`: the weight of the state with return `a` when the other state has return `b`.

## Main results

* `centringWeight_add_swap`, `centringWeight_mul_add_swap`, `centringWeight_pos`: the two weights
  sum to one and centre the return, and they are positive when the returns have opposite signs.
* `eq_centringWeight`: no other weights sum to one and centre the return.
* `hasEMMMultiState_two_iff`: there is a martingale measure exactly when both returns are zero or
  they have opposite signs.
* `not_hasArbitrageMultiState_two_iff`: the same condition for the absence of arbitrage.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  §1.1
* [T. Nagy, *From Itô to Black--Scholes: A Machine-Verified Derivation in Lean 4*][Nagy2026], §7, an
  earlier Lean proof for two states

## Tags

fundamental theorem of asset pricing, two-state market, arbitrage, risk-neutral probability,
one-period binomial, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

variable {a b : ℝ}

/-! ### The weights -/

/-- The weight of the state with return `a` when the other state has return `b`. With the weights
`centringWeight a b` and `centringWeight b a` the mean return is zero. -/
noncomputable def centringWeight (a b : ℝ) : ℝ :=
  b / (b - a)

/-- The two weights sum to one. -/
theorem centringWeight_add_swap (h : a ≠ b) : centringWeight a b + centringWeight b a = 1 := by
  rw [centringWeight, centringWeight, ← neg_sub b a, div_neg, ← sub_eq_add_neg, ← sub_div,
    div_self (sub_ne_zero.2 h.symm)]

/-- The mean return is zero for the two weights. -/
theorem centringWeight_mul_add_swap (a b : ℝ) :
    centringWeight a b * a + centringWeight b a * b = 0 := by
  rw [centringWeight, centringWeight, ← neg_sub b a, div_neg]
  ring

/-- The weights are positive when the returns have opposite signs. -/
theorem centringWeight_pos (h : a * b < 0) : 0 < centringWeight a b := by
  rw [centringWeight]
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos_of_neg_of_neg hb (by linarith)
  · exact div_pos hb (by linarith)

/-- **The weights are unique**: if `p + q = 1` and `p a + q b = 0`, then `p` is the weight of the
state with return `a`. -/
theorem eq_centringWeight {p q : ℝ} (h : a ≠ b) (hsum : p + q = 1) (h0 : p * a + q * b = 0) :
    p = centringWeight a b := by
  rw [centringWeight, eq_div_iff (sub_ne_zero.2 h.symm)]
  linear_combination b * hsum - h0

/-! ### No arbitrage -/

/-- **A market with two states has a martingale measure exactly when both returns are zero or they
have opposite signs.** -/
theorem hasEMMMultiState_two_iff :
    HasEMMMultiState (fun _ : Fin 1 ↦ ![a, b]) ↔ (a = 0 ∧ b = 0) ∨ a * b < 0 := by
  constructor
  · rintro ⟨q, hq, -, hfair⟩
    have h : q 0 * a + q 1 * b = 0 := by simpa [Fin.sum_univ_two] using hfair 0
    rcases eq_or_ne b 0 with rfl | hb
    · exact Or.inl ⟨by simpa [(hq 0).ne'] using h, rfl⟩
    · -- `q 0 * (a * b) = -(q 1 * b ^ 2)`, and the right side is negative
      have h1 : 0 < q 1 * b ^ 2 := mul_pos (hq 1) (by positivity)
      exact Or.inr <| not_le.1 fun hab ↦ by linarith [mul_nonneg (hq 0).le hab,
        show q 0 * (a * b) = -(q 1 * b ^ 2) by linear_combination b * h]
  · rintro (⟨rfl, rfl⟩ | h)
    · exact hasEMM_multi_of_pos_dual (q := fun _ ↦ 1) (fun _ ↦ one_pos) fun _ ↦ by
        simp [Fin.sum_univ_two]
    · have hne : a ≠ b := by
        rintro rfl
        exact (mul_self_nonneg a).not_gt h
      exact ⟨![centringWeight a b, centringWeight b a],
        Fin.forall_fin_two.2 ⟨centringWeight_pos h, centringWeight_pos (mul_comm a b ▸ h)⟩,
        by simpa [Fin.sum_univ_two] using centringWeight_add_swap hne,
        fun _ ↦ by simpa [Fin.sum_univ_two] using centringWeight_mul_add_swap a b⟩

/-- **A market with two states has no arbitrage exactly when both returns are zero or they have
opposite signs.** -/
theorem not_hasArbitrageMultiState_two_iff :
    ¬ HasArbitrageMultiState (fun _ : Fin 1 ↦ ![a, b]) ↔ (a = 0 ∧ b = 0) ∨ a * b < 0 :=
  (hasEMM_multi_iff_not_hasArbitrage _).symm.trans hasEMMMultiState_two_iff

end MathFinLib
