/-
Copyright (c) 2026 Raphael Coelho, Aleksey Salkutsan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Aleksey Salkutsan
-/
module

public import MathFinLib.Choice.Utility.VonNeumannMorgenstern
public import MathFinLib.Probability.Laws.Quantile
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Convex.Slope

/-!
# Stochastic dominance and expected utility

Two lotteries on a common finite grid `x₀ < x₁ < ⋯ < xₙ` of outcomes are given by weight functions
`p q : ℕ → ℝ` on the indices `0, …, n`, and the distribution function at the `k`-th grid point is
the cumulative weight `cumWeight p k = ∑_{i ≤ k} pᵢ`. The lottery `p` **dominates `q` to the first
order** when its distribution function is pointwise smaller, `F_p ≤ F_q` (`FirstOrderDominates`),
and **to the second order** when the integral of its distribution function from the bottom of the
grid is smaller at every grid point, `∫_{x₀}^{x_k} F_p ≤ ∫_{x₀}^{x_k} F_q` (`SecondOrderDominates`;
the distribution function is the step function equal to `F(x_j)` on `[x_j, x_{j+1})`, so the
integral is `∑_{j < k} (x_{j+1} − x_j) F(x_j)`).

The classical characterisations of the two orders by expected utility (Hadar and Russell 1969;
Rothschild and Stiglitz 1970) run one way on the grid:

* **first order** (`expectedUtility_le_of_firstOrderDominates`): if `p` dominates `q` to the first
  order, `E_p[u] ≥ E_q[u]` for every nondecreasing `u`;
* **second order** (`expectedUtility_le_of_secondOrderDominates`): if `p` dominates `q` to the
  second order, `E_p[u] ≥ E_q[u]` for every nondecreasing concave `u`.

The proof of the first is one summation by parts against the increments `u(x_{i+1}) − u(x_i) ≥ 0`
of the nondecreasing `u`, with the total masses equal. The second is a second summation by parts:
the increments are `sᵢ (x_{i+1} − xᵢ)` with slopes `sᵢ ≥ 0` that decrease with `i` by concavity
(`ConcaveOn.slope_anti_adjacent`), and the partial sums of `(x_{i+1} − xᵢ)(F_q − F_p)(xᵢ)` are
nonnegative by the hypothesis. The expectation is the von Neumann–Morgenstern
`expectedUtility` of `Choice/Utility/VonNeumannMorgenstern.lean`, at the outcome utilities
`i ↦ u (xᵢ)`. The weights need not be probabilities: only that they have equal total mass.

For general probability laws on `ℝ`, first-order dominance is equivalent to the ordering of
expectations for all bounded nondecreasing utilities. The quantile transform compares both
expectations on the unit interval. The converse tests the indicators of upper half-lines.

The converses on the grid are not proved, and neither is second-order dominance for general laws.

## Main definitions

* `cumWeight`: the distribution function `F(x_k) = ∑_{i ≤ k} pᵢ` at a grid point.
* `FirstOrderDominates`: `F_p(x_k) ≤ F_q(x_k)` at every grid point.
* `SecondOrderDominates`: `∑_{j < k} (x_{j+1} − x_j) F_p(x_j) ≤ ∑_{j < k} (x_{j+1} − x_j) F_q(x_j)`
  at every grid point.

## Main results

* `expectedUtility_le_of_firstOrderDominates`: first-order dominance gives the expected-utility
  ordering for nondecreasing `u`.
* `expectedUtility_le_of_secondOrderDominates`: second-order dominance gives it for nondecreasing
  concave `u`.
* `cdf_le_cdf_iff_integral_monotone_le`: for probability laws on `ℝ`, first-order dominance is
  equivalent to the expected-utility ordering for all bounded nondecreasing `u`.

## References

* [J. Hadar and W. R. Russell, *Rules for ordering uncertain prospects*][HadarRussell1969]
* [M. Rothschild and J. E. Stiglitz, *Increasing risk: I. A definition*][RothschildStiglitz1970]

## Tags

stochastic dominance, first-order dominance, second-order dominance, expected utility, summation
by parts, risk aversion, MSC 60E15, MSC 91B16, JEL D81
-/

@[expose] public section

namespace MathFinLib

open Finset

/-- The **cumulative weight** `∑_{i ≤ k} pᵢ`: the distribution function of the lottery `p` at the
`k`-th grid point. -/
def cumWeight (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), p i

/-- **First-order stochastic dominance** on the grid `0, …, n`: the lottery `p` has a pointwise
smaller distribution function than `q`, `F_p(x_k) ≤ F_q(x_k)` for every `k ≤ n`. -/
def FirstOrderDominates (n : ℕ) (p q : ℕ → ℝ) : Prop :=
  ∀ k ≤ n, cumWeight p k ≤ cumWeight q k

/-- **Second-order stochastic dominance** on the grid `x₀ < ⋯ < xₙ`: the integral of the
distribution function of `p` over `[x₀, x_k]` is at most that of `q`, for every `k ≤ n`. The
distribution function is the step function equal to `F(x_j)` on `[x_j, x_{j+1})`. -/
def SecondOrderDominates (n : ℕ) (x p q : ℕ → ℝ) : Prop :=
  ∀ k ≤ n, ∑ j ∈ range k, (x (j + 1) - x j) * cumWeight p j ≤
    ∑ j ∈ range k, (x (j + 1) - x j) * cumWeight q j

/-- **Summation by parts for expectations**: for two weight functions of equal total mass on
`0, …, n` and any `f`, the difference of the expectations `∑ pᵢ f(i) − ∑ qᵢ f(i)` is
`∑_{i < n} (f(i+1) − f(i)) (F_q(i) − F_p(i))`. -/
lemma sum_mul_sub_sum_mul_eq {n : ℕ} {p q : ℕ → ℝ}
    (hmass : ∑ i ∈ range (n + 1), p i = ∑ i ∈ range (n + 1), q i) (f : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), p i * f i - ∑ i ∈ range (n + 1), q i * f i =
      ∑ i ∈ range n, (f (i + 1) - f i) * (cumWeight q i - cumWeight p i) := by
  have h := Finset.sum_range_by_parts f (fun i ↦ p i - q i) (n + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  have h0 : ∑ i ∈ range (n + 1), (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hmass, sub_self]
  have e1 : ∑ i ∈ range (n + 1), p i * f i - ∑ i ∈ range (n + 1), q i * f i =
      ∑ i ∈ range (n + 1), f i * (p i - q i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 (i : ℕ) : ∑ j ∈ range (i + 1), (p j - q j) = cumWeight p i - cumWeight q i := by
    simp only [cumWeight, Finset.sum_sub_distrib]
  rw [e1, h, h0, mul_zero, zero_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e2]; ring

/-- **First-order dominance gives the expected-utility ordering** for nondecreasing utilities:
if the lottery `p` dominates `q` to the first order on the grid `x₀ ≤ ⋯ ≤ xₙ`, and both have the
same total mass, then `E_q[u] ≤ E_p[u]` for every nondecreasing `u`. Summation by parts moves the
expectation onto the nonnegative increments `u(x_{i+1}) − u(xᵢ)` against `F_q − F_p ≥ 0`. -/
theorem expectedUtility_le_of_firstOrderDominates {n : ℕ} {x p q : ℕ → ℝ} {u : ℝ → ℝ}
    (hmass : ∑ i ∈ range (n + 1), p i = ∑ i ∈ range (n + 1), q i)
    (hd : FirstOrderDominates n p q) (hx : Monotone x) (hu : Monotone u) :
    expectedUtility (range (n + 1)) (fun i ↦ u (x i)) q ≤
      expectedUtility (range (n + 1)) (fun i ↦ u (x i)) p := by
  have h := sum_mul_sub_sum_mul_eq hmass fun i ↦ u (x i)
  have hS : 0 ≤ ∑ i ∈ range n, (u (x (i + 1)) - u (x i)) * (cumWeight q i - cumWeight p i) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.2 (hu (hx (Nat.le_succ i))))
      (sub_nonneg.2 (hd i (by have := Finset.mem_range.1 hi; omega)))
  simp only [expectedUtility]
  linarith

/-- The key sum of the second-order case is nonnegative: `∑_{i < n} (u(x_{i+1}) − u(xᵢ))
(F_q − F_p)(xᵢ) ≥ 0` for a nondecreasing concave `u` on a strictly increasing grid when `p`
dominates `q` to the second order. A second summation by parts against the decreasing slopes. -/
lemma sum_increment_mul_nonneg {n : ℕ} {x p q : ℕ → ℝ} {u : ℝ → ℝ}
    (hd : SecondOrderDominates n x p q) (hx : StrictMono x) (hu : Monotone u)
    (hc : ConcaveOn ℝ Set.univ u) :
    0 ≤ ∑ i ∈ range n, (u (x (i + 1)) - u (x i)) * (cumWeight q i - cumWeight p i) := by
  rcases n with _ | m
  · simp
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ i, s i = (u (x (i + 1)) - u (x i)) / (x (i + 1) - x i) :=
    ⟨_, fun _ ↦ rfl⟩
  have hh (i : ℕ) : 0 < x (i + 1) - x i := sub_pos.2 (hx (Nat.lt_succ_self i))
  have hs0 (i : ℕ) : 0 ≤ s i := by
    rw [hs]
    exact div_nonneg (sub_nonneg.2 (hu (hx.monotone (Nat.le_succ i)))) (hh i).le
  have hsa (i : ℕ) : s (i + 1) ≤ s i := by
    rw [hs, hs]
    exact hc.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) (hx (Nat.lt_succ_self i))
      (hx (Nat.lt_succ_self (i + 1)))
  have hterm (i : ℕ) : (u (x (i + 1)) - u (x i)) * (cumWeight q i - cumWeight p i) =
      s i * ((x (i + 1) - x i) * (cumWeight q i - cumWeight p i)) := by
    have := (hh i).ne'
    rw [hs]
    field_simp
  have hE (k : ℕ) (hk : k ≤ m + 1) :
      0 ≤ ∑ j ∈ range k, (x (j + 1) - x j) * (cumWeight q j - cumWeight p j) := by
    have := hd k hk
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  simp only [hterm]
  have h2 := Finset.sum_range_by_parts s
    (fun i ↦ (x (i + 1) - x i) * (cumWeight q i - cumWeight p i)) (m + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h2
  rw [h2]
  have h3 : ∑ i ∈ range m, (s (i + 1) - s i) *
      ∑ j ∈ range (i + 1), (x (j + 1) - x j) * (cumWeight q j - cumWeight p j) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hsa i))
      (hE (i + 1) (by have := Finset.mem_range.1 hi; omega))
  linarith [mul_nonneg (hs0 m) (hE (m + 1) le_rfl)]

/-- **Second-order dominance gives the expected-utility ordering** for nondecreasing concave
utilities: if the lottery `p` dominates `q` to the second order on the strictly increasing grid
`x₀ < ⋯ < xₙ`, and both have the same total mass, then `E_q[u] ≤ E_p[u]` for every nondecreasing
concave `u`. -/
theorem expectedUtility_le_of_secondOrderDominates {n : ℕ} {x p q : ℕ → ℝ} {u : ℝ → ℝ}
    (hmass : ∑ i ∈ range (n + 1), p i = ∑ i ∈ range (n + 1), q i)
    (hd : SecondOrderDominates n x p q) (hx : StrictMono x) (hu : Monotone u)
    (hc : ConcaveOn ℝ Set.univ u) :
    expectedUtility (range (n + 1)) (fun i ↦ u (x i)) q ≤
      expectedUtility (range (n + 1)) (fun i ↦ u (x i)) p := by
  have h := sum_mul_sub_sum_mul_eq hmass fun i ↦ u (x i)
  have hS := sum_increment_mul_nonneg hd hx hu hc
  simp only [expectedUtility]
  linarith

open MeasureTheory ProbabilityTheory Set in
/-- The first-order stochastic order of probability laws on `ℝ` agrees with the order of
expectations against all bounded nondecreasing real-valued functions. -/
theorem cdf_le_cdf_iff_integral_monotone_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    (∀ x, cdf ν x ≤ cdf μ x) ↔
      ∀ u : ℝ → ℝ, Monotone u → (∃ C, ∀ x, |u x| ≤ C) → ∫ x, u x ∂μ ≤ ∫ x, u x ∂ν := by
  constructor
  · intro h u hu ⟨C, hC⟩
    have integrable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable u ρ :=
      .of_bound hu.measurable.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)
    have hμ := (integrable μ).aestronglyMeasurable
    have hν := (integrable ν).aestronglyMeasurable
    rw [integral_eq_setIntegral_quantile hμ, integral_eq_setIntegral_quantile hν]
    refine setIntegral_mono_on ((integrableOn_comp_quantile_iff hμ).2 (integrable μ))
      ((integrableOn_comp_quantile_iff hν).2 (integrable ν)) measurableSet_Ioo ?_
    intro p hp
    exact hu ((quantile_le_iff hp).2
      (((quantile_le_iff (μ := ν) hp).1 le_rfl).trans (h (quantile ν p))))
  · intro h x
    let u : ℝ → ℝ := (Ioi x).indicator (1 : ℝ → ℝ)
    have hu : Monotone u := by
      intro a b hab
      by_cases ha : x < a
      · simp [u, ha, ha.trans_le hab]
      · by_cases hb : x < b <;> simp [u, ha, hb]
    have hb : ∀ a, |u a| ≤ 1 := fun a ↦ by
      by_cases ha : x < a <;> simp [u, ha]
    have ht := h u hu ⟨1, hb⟩
    simp only [u, integral_indicator_one measurableSet_Ioi] at ht
    simp only [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real] at ht
    linarith only [ht]

end MathFinLib
