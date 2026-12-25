/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.Binomial.American
public import MathFinLib.Models.Binomial.Market
public import MathFinLib.Pricing.AmericanPrice
public import MathFinLib.Probability.Martingales.GridStopping
public import MathFinLib.Probability.Discrete.DiscreteStoppingValue

/-!
# The binomial American price is the market's American price

The binomial market (`Models/Binomial/Market.lean`) is a `Market` in continuous time whose
information, spot and money market change only at the dates `n h`. Let an exercise right pay `G` of
the spot at the time of exercise. Its American price `Market.americanPrice` under the risk-neutral
coin flips is the binomial American price `americanPrice u d ρ G N S₀` of the Bellman recursion,
with `N = ⌊T / h⌋₊`. Three identities chain:

* the deflated exercise value is the discounted payoff `e^{−ρ n} G(Sₙ)`
  (`binomialExerciseReward`) read on the grid (`exerciseValue_market`);
* stopping on the grid is discrete stopping (`stoppingValue_comp_floorDiv`);
* the discrete stopping value is the expectation of the Snell envelope at `0`
  (`stoppingValue_eq_integral_snellEnvelope`), which is almost surely the Bellman price
  (`americanPrice_eq_snellEnvelope`).

So the tree's backward recursion computes the supremum, over all stopping rules of the market, of
the expected deflated exercise value: the optimal stopping problem, not only the recursion.

Let `S₀ > 0`, let the tree admit no arbitrage and let `T` be a date of the grid. Every pricing
measure of the market is then the risk-neutral law on the flips made by the horizon
(`trim_eq_of_isPricingMeasure`), and the stopping value sees only these flips. So every pricing
measure gives the same American price.

## Main definitions

* `binomialExerciseReward`: the discounted exercise payoff along a binomial path.

## Main results

* `Contracts.Binomial.exerciseValue_market`: the deflated exercise value is
  `e^{−ρ n} G(Sₙ)` with `n = ⌊t / h⌋₊`.
* `Contracts.Binomial.americanPrice_market_coinFlipMeasure`: for `h > 0` and the CRR probability
  `q`, the American price in the binomial market under `coinFlipMeasure q`, with horizon `T`, is
  `americanPrice u d ρ G ⌊T / h⌋₊ S₀`; `americanPrice_market_europeanPutPayoff` is the put.
* `Contracts.Binomial.americanPrice_eq_of_isPricingMeasure`: for `S₀ > 0`, no arbitrage and `T` on
  the step `N`, every pricing measure gives the American price `americanPrice u d ρ G N S₀`.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  4.4
* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], §6.1

## Tags

American put, American option, binomial tree, Snell envelope, optimal stopping, market, pricing
measure, MSC 91G20, MSC 60G40, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib

/-- The payoff from exercise at a tree date, in initial money-market units. -/
noncomputable def binomialExerciseReward (S₀ u d r : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (ω : ℕ → Bool) : ℝ := Real.exp (-r * n) * g (spotPath S₀ u d n ω)

/-- The discounted exercise reward at a tree date depends only on the observed flips. -/
theorem binomialExerciseReward_pathAdaptedAt (S₀ u d r : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    PathAdaptedAt n (binomialExerciseReward S₀ u d r g n) := by
  intro ω ω' h
  simp only [binomialExerciseReward, pathAdaptedAt_spotPath S₀ u d n ω ω' h]

namespace Contracts.Binomial

variable {u d ρ h S₀ : ℝ} {G : ℝ → ℝ} {g : ℝ≥0 → Payoff Unit} {T : ℝ≥0}

/-- If exercise at the time `t` pays `G` of the spot at `t`, then its deflated value in the binomial
market is the discounted payoff after the steps made: `e^{−ρ n} G(Sₙ)` with `n = ⌊t / h⌋₊`. -/
theorem exerciseValue_market (P : Measure (ℕ → Bool)) (S₀ : ℝ) (hh : 0 ≤ h) {t : ℝ≥0}
    (hg : ∀ s : Scenario Unit, (g t).eval s = G (s () t)) :
    (market P S₀ u d ρ hh).exerciseValue g t =
      binomialExerciseReward S₀ u d ρ G ⌊(t : ℝ) / h⌋₊ := by
  funext ω
  rw [Market.exerciseValue, hg]
  simp [binomialExerciseReward, Market.deflator, market, DiscreteMarket.ofTimeChange, scenarioAt,
    div_eq_mul_inv, ← Real.exp_neg]

/-- **The American price in the binomial market is a discrete stopping value.** Let `h > 0` and let
exercise at a time `t ≤ T` pay `G` of the spot at `t`. Under any measure `Q` the American price is
the value of stopping the discounted payoff of the tree within `⌊T / h⌋₊` steps. -/
theorem americanPrice_market_eq_stoppingValue (hh : 0 < h) (P Q : Measure (ℕ → Bool)) (S₀ : ℝ)
    (hg : ∀ t ≤ T, ∀ s : Scenario Unit, (g t).eval s = G (s () t)) :
    (market P S₀ u d ρ hh.le).americanPrice Q g T =
      stoppingValue Q flipFiltration (binomialExerciseReward S₀ u d ρ G) ⌊(T : ℝ) / h⌋₊ := by
  rw [Market.americanPrice_eq_stoppingValue]
  exact (stoppingValue_congr fun t ht ω ↦
    congrFun (exerciseValue_market P S₀ hh.le (hg t ht)) ω).trans
      (stoppingValue_comp_floorDiv (monotone_floor_div hh.le) hh Q _ T)

/-- **The binomial American price is the market's American price.** Let `h > 0` and let exercise at
a time `t ≤ T` pay `G` of the spot at `t`. For the risk-neutral probability `q = crrUpProb u d ρ`,
the American price (`Market.americanPrice`) in the binomial market under the coin flips
`coinFlipMeasure q`, with horizon `T`, is the Bellman price of the tree with `⌊T / h⌋₊` steps. -/
theorem americanPrice_market_coinFlipMeasure (hh : 0 < h) {q : ℝ≥0} (hq : q ≤ 1)
    (hqcrr : crrUpProb u d ρ = q) (P : Measure (ℕ → Bool)) (S₀ : ℝ)
    (hg : ∀ t ≤ T, ∀ s : Scenario Unit, (g t).eval s = G (s () t)) :
    (market P S₀ u d ρ hh.le).americanPrice (coinFlipMeasure q hq) g T =
      americanPrice u d ρ G ⌊(T : ℝ) / h⌋₊ S₀ := by
  have hZ := binomialExerciseReward_pathAdaptedAt S₀ u d ρ G
  rw [americanPrice_market_eq_stoppingValue hh P _ S₀ hg]
  calc _ = ∫ ω, snellEnvelope (coinFlipMeasure q hq) flipFiltration Set.univ
          (binomialExerciseReward S₀ u d ρ G) ⌊(T : ℝ) / h⌋₊ 0 ω ∂coinFlipMeasure q hq :=
        stoppingValue_eq_integral_snellEnvelope
          (fun n ↦ (stronglyMeasurable_flipFiltration_iff.2 (hZ n)).measurable)
          (fun n ↦ (hZ n).integrable (coinFlipMeasure q hq)) _
    _ = ∫ _, americanPrice u d ρ G ⌊(T : ℝ) / h⌋₊ S₀ ∂coinFlipMeasure q hq :=
        integral_congr_ae (americanPrice_eq_snellEnvelope hq hqcrr G S₀ ⌊(T : ℝ) / h⌋₊)
    _ = _ := by simp

/-- **The binomial American put is the market's American put.** For a step `h > 0` and the
risk-neutral probability `q = crrUpProb u d ρ`, the American price of the put
(`Market.americanPrice` of the exercise right `europeanPutPayoff K`) in the binomial market under
the coin flips `coinFlipMeasure q`, with horizon `T`, is the Bellman price of the tree with
`⌊T / h⌋₊` steps. -/
theorem americanPrice_market_europeanPutPayoff (hh : 0 < h) {q : ℝ≥0} (hq : q ≤ 1)
    (hqcrr : crrUpProb u d ρ = q) (P : Measure (ℕ → Bool)) (S₀ K : ℝ) (T : ℝ≥0) :
    (market P S₀ u d ρ hh.le).americanPrice (coinFlipMeasure q hq) (europeanPutPayoff K) T =
      americanPrice u d ρ (fun S ↦ max (K - S) 0) ⌊(T : ℝ) / h⌋₊ S₀ :=
  americanPrice_market_coinFlipMeasure hh hq hqcrr P S₀ fun _ _ _ ↦ rfl

/-- **Every pricing measure of the binomial market gives an American claim its tree price.** Let
`S₀ > 0`, let the tree have no arbitrage, a step `h > 0` and `N` steps up to `T`. Let exercise at a
time `t ≤ T` pay `G` of the spot at `t`. Under every pricing measure up to `T`, whatever the
physical law, the American price is the Bellman price `americanPrice u d ρ G N S₀`. -/
theorem americanPrice_eq_of_isPricingMeasure {P Q : Measure (ℕ → Bool)} {N : ℕ} (hS₀ : 0 < S₀)
    (hna : BinomialNoArb u d ρ) (hh : 0 < h) (hTN : (T : ℝ) / h = N)
    (hg : ∀ t ≤ T, ∀ s : Scenario Unit, (g t).eval s = G (s () t))
    (hQ : (market P S₀ u d ρ hh.le).IsPricingMeasure T Q) :
    (market P S₀ u d ρ hh.le).americanPrice Q g T = americanPrice u d ρ G N S₀ := by
  obtain ⟨q, hq, hqcrr⟩ := hna.exists_nnreal_crrUpProb
  have hN : ⌊(T : ℝ) / h⌋₊ = N := by rw [hTN, Nat.floor_natCast]
  rw [← hN, ← americanPrice_market_coinFlipMeasure hh hq hqcrr P S₀ hg,
    americanPrice_market_eq_stoppingValue hh P Q S₀ hg,
    americanPrice_market_eq_stoppingValue hh P _ S₀ hg, hN]
  exact stoppingValue_eq_of_trim_eq (StronglyAdapted.isStronglyProgressive_of_discrete fun n ↦
    stronglyMeasurable_flipFiltration_iff.2 (binomialExerciseReward_pathAdaptedAt S₀ u d ρ G n))
    (trim_eq_of_isPricingMeasure hq hS₀ hna hqcrr hh hTN hQ)

end Contracts.Binomial

end MathFinLib
