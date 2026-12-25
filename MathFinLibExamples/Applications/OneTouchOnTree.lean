/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A one-touch priced on a tree

The question: a client buys a one-touch. It pays 1 in one year if a stock at 100 reaches 120 at any
time before. A desk prices it on a Cox–Ross–Rubinstein tree with the volatility 20% and the
interest rate 5%. Which number does the tree approach as the steps get finer, and what does the
contract have to do with a digital call struck at the barrier?

The payoff depends on the whole path of the stock, so the convergence of the tree at one date, which
gives the prices of calls and digitals, does not answer the first question. Donsker's theorem does:
the path of the tree converges in law to geometric Brownian motion.

`tendsto_sample_oneTouch` gives the limit
`e^{-0.05} (Φ(0.15 - 5 log 1.2) + 1.2^{1.5} Φ(-0.15 - 5 log 1.2))`. The figures of the table were
computed outside Lean:

| steps | price of the one-touch |
|---|---|
| 50 | 0.3535 |
| 200 | 0.3887 |
| 252 | 0.3757 |
| 1,000 | 0.3898 |
| 8,000 | 0.3900 |
| limit | 0.3926 |

The theorem has no rate, and the table shows why a desk should not read one into it: the tree with
252 steps is further from the limit than the tree with 200. The nodes of a tree rarely lie on the
barrier, and the tree then prices the first level of nodes above it.

`tendsto_oneTouch_two_digitals` answers the second question when the interest rate is half the
squared volatility, for example 2% at 20%. The logarithm of the stock then has no drift under the
pricing measure, and the tree prices converge to exactly two digital calls struck at the barrier.
In numbers: 0.3548 for the one-touch and 0.1774 for the digital. After the touch the stock is as
likely to end above the barrier as below it, so the digital pays in half of the cases in which the
one-touch pays. At 5% the rule is off: two digitals cost 0.4245 and the one-touch 0.3926.

The spot, the barrier and the rates are illustrative. The tree watches the barrier at its own
dates, so the limit is the price under continuous monitoring. There are no dividends, and the
volatility and the interest rate are constant.

## References

* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]

## Tags

one-touch, digital option, barrier option, binomial tree, Cox–Ross–Rubinstein, Donsker's theorem,
reflection principle, JEL G13, MSC 91G20, MSC 60F17
-/

@[expose] public section

namespace MathFinLib.Examples.OneTouchOnTree

open MeasureTheory ProbabilityTheory Filter Contracts Contracts.Binomial
open scoped NNReal Topology

/-- The one-touch on the tree with `n` steps: it pays 1 at `T` if the spot is at or above `H` at one
of the dates `0, T / n, …, T`. -/
noncomputable def oneTouch (H : ℝ) (T : ℝ≥0) (n : ℕ) : Contract Unit :=
  upAndIn H (.const 1) () T ((List.range n).map fun k : ℕ ↦ (k * T / n : ℝ≥0))

/-- **The limit of the sample.** For a spot of 100, a barrier of 120, one year, the interest rate 5%
and the volatility 20%, the prices of the one-touch in the trees converge to
`e^{-0.05} (Φ(0.15 - 5 log 1.2) + 1.2^{1.5} Φ(-0.15 - 5 log 1.2))`. Here `P n` is any law of the
moves and `Q n` a pricing measure of the tree with `n` steps, for all large `n`; for independent
moves with one probability in `(0, 1)` there is one (`exists_isPricingMeasure_crrMarket`). -/
theorem tendsto_sample_oneTouch {P Q : ℕ → Measure (ℕ → Bool)}
    (hQ : ∀ᶠ n in atTop, (crrMarket (P n) 100 0.05 0.2 1 n).IsPricingMeasure 1 (Q n)) :
    Tendsto (fun n ↦ (crrMarket (P n) 100 0.05 0.2 1 n).price (Q n) (oneTouch 120 1 n)) atTop
      (𝓝 (Real.exp (-0.05) * (Phi (0.15 - 5 * Real.log 1.2)
        + 1.2 ^ (1.5 : ℝ) * Phi (-0.15 - 5 * Real.log 1.2)))) := by
  have h := tendsto_crr_price_oneTouch (S₀ := 100) (H := 120) (r := 0.05) (σ := 0.2) (T := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos hQ
  have h1 : Real.log (100 / 120) = -Real.log 1.2 := by
    rw [← Real.log_inv]
    norm_num
  have h2 : bsd2 100 120 0.05 0.2 (1 : ℝ≥0) = 0.15 - 5 * Real.log 1.2 := by
    rw [bsd2, bsd1, h1, NNReal.coe_one, Real.sqrt_one]
    ring
  have h3 : -bsd2 (120 ^ 2 / 100) 120 0.05 0.2 (1 : ℝ≥0) = -0.15 - 5 * Real.log 1.2 := by
    rw [bsd2, bsd1, show (120 ^ 2 / 100 / 120 : ℝ) = 1.2 by norm_num, NNReal.coe_one,
      Real.sqrt_one]
    ring
  have h4 : barrierReflection 100 120 ((0.05 - 0.2 ^ 2 / 2) / 0.2 ^ 2) = 1.2 ^ (1.5 : ℝ) := by
    rw [barrierReflection_eq_rpow _ (by norm_num)]
    norm_num
  rw [h2, h3, h4, NNReal.coe_one, mul_one] at h
  exact h

/-- **A one-touch is worth two digitals.** Let the interest rate be `σ² / 2`, let `0 < S₀ < H` and
`σ, T > 0`. Then the prices of the one-touch with barrier `H` in the trees converge to twice the
Black–Scholes value of the digital call struck at `H`. Here `Q n` is a pricing measure of the tree
with `n` steps for all large `n`, and `Z` is standard normal under `R`. -/
theorem tendsto_oneTouch_two_digitals {P Q : ℕ → Measure (ℕ → Bool)} {S₀ H σ : ℝ} {T : ℝ≥0}
    (hS : 0 < S₀) (hH : S₀ < H) (hσ : 0 < σ) (hT : 0 < T)
    (hQ : ∀ᶠ n in atTop, (crrMarket (P n) S₀ (σ ^ 2 / 2) σ T n).IsPricingMeasure T (Q n))
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) R) :
    Tendsto (fun n ↦ (crrMarket (P n) S₀ (σ ^ 2 / 2) σ T n).price (Q n) (oneTouch H T n)) atTop
      (𝓝 (2 * (digitalCall H T).value R (fun _ _ ↦ Real.exp (-(σ ^ 2 / 2) * T))
        (BlackScholes.assets S₀ (σ ^ 2 / 2) σ T Z))) := by
  have hH0 := hS.trans hH
  have h1 : bsd2 (H ^ 2 / S₀) H (σ ^ 2 / 2) σ T = -bsd2 S₀ H (σ ^ 2 / 2) σ T := by
    have h : H ^ 2 / S₀ / H = (S₀ / H)⁻¹ := by
      field_simp
    have h' : σ * √(T : ℝ) ≠ 0 := by positivity
    rw [bsd2, bsd2, bsd1, bsd1, h, Real.log_inv]
    field_simp
    rw [Real.sq_sqrt T.coe_nonneg]
    ring
  rw [BlackScholes.value_digitalCall ⟨⟨hS, hσ, hT, hZ⟩, hH0⟩]
  have h2 := tendsto_crr_price_oneTouch hS hH hσ hT hQ
  rw [h1, neg_neg, sub_self, zero_div, barrierReflection, mul_zero, zero_mul, Real.exp_zero,
    one_mul, ← two_mul, mul_left_comm] at h2
  exact h2

end MathFinLib.Examples.OneTouchOnTree
