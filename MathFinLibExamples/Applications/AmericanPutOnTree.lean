/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# What a fine tree says about early exercise

A desk prices an American put and the European put on the same Cox–Ross–Rubinstein tree and reads
the difference as the value of early exercise. The tree is only a tool; the desk wants the value in
the Black–Scholes market. Can it trust the tree?

As the number of steps grows, the difference on the tree converges to the difference in the
Black–Scholes market. For a stock without dividends and a positive rate that limit is positive and
at most the interest on the strike, `K (1 - e^{-rT})`. So on every fine enough tree the difference
is positive, and below any number larger than this interest (`treePremium_pos_and_lt`).

For a strike of 100, six months and a rate of 4%: fix the spot and the volatility. Then every tree
with enough steps has a pricing measure and gives early exercise a value strictly between 0 and 2
(`half_year_put`). How many steps are enough depends on the spot and the volatility.

## What the library supplies

* `tendsto_americanPrice_sub_price_crrMarket_put`: the difference on the tree converges to the
  difference in the Black–Scholes market.
* `Binomial.exists_isPricingMeasure_crrMarket`: a fine enough tree has a pricing measure.
* `BlackScholes.price_europeanPut_lt_americanPrice_iff`: the limit is positive for a positive rate.
* `BlackScholes.americanPrice_le_price_europeanPut_add_interest`: it is at most the interest on the
  strike.

## What it does not supply

How fine is fine enough. The limit comes without a rate. The number of steps cannot be chosen once
for all spots: on a tree with `n` steps and a spot above `K · exp(σ √(nT))` the put pays nothing at
any node, and both prices are 0.

## Source

K. Amin and A. Khanna, *Convergence of American option values from discrete- to continuous-time
financial models* (1994), for convergence results of this kind. The contract is illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.AmericanPutOnTree

open MathFinLib MathFinLib.Contracts
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- The price of the American put less the price of the European put on the tree with `n` steps,
under the law `Q` of the flips. -/
noncomputable def treePremium (P Q : Measure (ℕ → Bool)) (S₀ r σ K : ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  (Binomial.crrMarket P S₀ r σ T n).americanPrice Q (europeanPutPayoff K) T -
    (Binomial.crrMarket P S₀ r σ T n).price Q (europeanPut K T)

variable {S₀ r σ K : ℝ} {T : ℝ≥0}

/-- **On a fine tree early exercise is worth something, and hardly more than the interest on the
strike.** Let the spot, the volatility, the maturity, the strike and the rate be positive, and let
`c` be larger than `K (1 - e^{-rT})`. On every tree with enough steps, under every pricing measure,
the difference of the two prices is positive and less than `c`. -/
theorem treePremium_pos_and_lt (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) (hr : 0 < r)
    {c : ℝ} (hc : K * (1 - Real.exp (-r * T)) < c) (P : Measure (ℕ → Bool)) :
    ∀ᶠ n in atTop, ∀ Q, (Binomial.crrMarket P S₀ r σ T n).IsPricingMeasure T Q →
      0 < treePremium P Q S₀ r σ K T n ∧ treePremium P Q S₀ r σ K T n < c := by
  have hW := isBrownianReal_brownian.toIsPreBrownianReal
  have hWm (t : ℝ≥0) : Measurable (brownian t) := measurable_brownian t
  have hpos := sub_pos.mpr ((BlackScholes.price_europeanPut_lt_americanPrice_iff (m := r) hWm hW
    continuous_brownian hσ le_rfl hK hr.le hS₀ hT).mpr hr)
  have hle := (sub_le_iff_le_add'.mpr (BlackScholes.americanPrice_le_price_europeanPut_add_interest
    (m := r) hWm hW continuous_brownian hσ le_rfl hK hr.le hS₀ hT)).trans_lt hc
  -- at each `n` take a tree on which the claim fails, if there is one, and any priced tree if not
  obtain ⟨PQ, hPQ⟩ := Filter.skolem.mp <| (eventually_ge_atTop ⌈crrFourierCutoff r σ T⌉₊).mono
    fun n hn ↦ show ∃ PQ : Measure (ℕ → Bool) × Measure (ℕ → Bool),
        (Binomial.crrMarket PQ.1 S₀ r σ T n).IsPricingMeasure T PQ.2 ∧
        (0 < treePremium PQ.1 PQ.2 S₀ r σ K T n ∧ treePremium PQ.1 PQ.2 S₀ r σ K T n < c →
          ∀ Q, (Binomial.crrMarket P S₀ r σ T n).IsPricingMeasure T Q →
            0 < treePremium P Q S₀ r σ K T n ∧ treePremium P Q S₀ r σ K T n < c) by
      by_cases hbad : ∃ Q, (Binomial.crrMarket P S₀ r σ T n).IsPricingMeasure T Q ∧
        ¬(0 < treePremium P Q S₀ r σ K T n ∧ treePremium P Q S₀ r σ K T n < c)
      · obtain ⟨Q, hQ, hQc⟩ := hbad
        exact ⟨(P, Q), hQ, fun h ↦ absurd h hQc⟩
      · obtain ⟨Q, hQ⟩ := Binomial.exists_isPricingMeasure_crrMarket (p := 1 / 2) (by norm_num)
          (NNReal.half_lt_self one_ne_zero) hσ hT (Nat.ceil_le.mp hn) S₀
        exact ⟨(_, Q), hQ, fun _ Q' hQ' ↦ by_contra fun h ↦ hbad ⟨Q', hQ', h⟩⟩
  have hlim := tendsto_americanPrice_sub_price_crrMarket_put (m := r) hW hWm continuous_brownian
    hS₀ hσ hT hK (hPQ.mono fun _ h ↦ h.1)
    (BlackScholes.isPricingMeasure_constGirsanovMeasure hW hWm hσ.ne' le_rfl)
  filter_upwards [hPQ, hlim.eventually (lt_mem_nhds hpos), hlim.eventually (gt_mem_nhds hle)]
    with n h h₁ h₂ using h.2 ⟨h₁, h₂⟩

/-- **A six-month put struck at 100, at a rate of 4%.** Let the flips go up with any physical
probability `0 < p < 1`. At every spot and volatility, every tree with enough steps has a pricing
measure, and under each of them early exercise is worth more than 0 and less than 2. -/
theorem half_year_put {p : ℝ≥0} (hp₀ : 0 < p) (hp₁ : p < 1) (hS₀ : 0 < S₀) (hσ : 0 < σ) :
    ∀ᶠ n in atTop,
      (∃ Q, (Binomial.crrMarket (coinFlipMeasure p hp₁.le) S₀ (4 / 100) σ (1 / 2)
        n).IsPricingMeasure (1 / 2) Q) ∧
      ∀ Q, (Binomial.crrMarket (coinFlipMeasure p hp₁.le) S₀ (4 / 100) σ (1 / 2)
        n).IsPricingMeasure (1 / 2) Q →
        0 < treePremium (coinFlipMeasure p hp₁.le) Q S₀ (4 / 100) σ 100 (1 / 2) n ∧
          treePremium (coinFlipMeasure p hp₁.le) Q S₀ (4 / 100) σ 100 (1 / 2) n < 2 := by
  have hT : (0 : ℝ≥0) < 1 / 2 := by norm_num
  refine ((eventually_ge_atTop ⌈crrFourierCutoff (4 / 100) σ (1 / 2 : ℝ≥0)⌉₊).mono fun n hn ↦
    Binomial.exists_isPricingMeasure_crrMarket hp₀ hp₁ hσ hT (Nat.ceil_le.mp hn) S₀).and
    (treePremium_pos_and_lt hS₀ hσ hT (by norm_num) (by norm_num) ?_ _)
  have h := Real.add_one_lt_exp (x := -(4 / 100) * ((1 / 2 : ℝ≥0) : ℝ)) (by norm_num)
  push_cast at h ⊢
  linarith

end MathFinLib.Examples.AmericanPutOnTree
