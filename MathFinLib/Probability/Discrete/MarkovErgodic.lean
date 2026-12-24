/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.MarkovAlmostSure

/-!
# The ergodic theorem for finite Markov chains, in mean square

For an irreducible chain on a finite state space with stationary distribution `π`, the time
average `(1/n) ∑_{k<n} f(X_k)` of any function `f` converges to `∑ⱼ πⱼ f(j)` in `L²`, under the law
`chainLaw K i` of the chain started at any state `i` (Saporito Theorem 1.4.32, finite state space,
mean-square form).

It is the almost-sure theorem (`ae_tendsto_timeAverage`) with dominated convergence: on a finite
space `f` is bounded, so the time averages and their stationary mean are bounded by `∑ₓ |f x|`,
and the squared error tends to `0` almost surely under a bound that is constant.

## Main results

* `MathFinLib.FiniteMarkov.tendsto_integral_sq_timeAverage`: the mean-square ergodic theorem,
  `E_i[((1/n) ∑_{k<n} f(X_k) - ∑ⱼ πⱼ f(j))²] → 0`.
* `MathFinLib.FiniteMarkov.tendsto_integral_sq_occupation`: the fraction of time spent in the
  state `j`
  converges to `π j` in mean square.

## Implementation notes

This is the mean-square form, not the almost-sure form of the textbook; it needs neither
aperiodicity nor the convergence theorem. The state space is finite, so positive recurrence is
automatic.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 1.4.32

## Tags

Markov chain, ergodic theorem, time average, stationary distribution, mean-square convergence,
dominated convergence, MSC 60J10, MSC 37A25
-/

@[expose] public section

namespace MathFinLib.FiniteMarkov

open MeasureTheory Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (K : S → PMF S) (i : S)

/-- **The ergodic theorem for finite Markov chains, in mean square** (Saporito Theorem 1.4.32,
finite state space): for an irreducible chain with stationary distribution `π`, started at any
state `i`, the time average `(1/n) ∑_{k<n} f(X_k)` converges to `∑ⱼ πⱼ f(j)` in `L²`. -/
theorem tendsto_integral_sq_timeAverage (hirr : IsIrreducible (transitionMatrix K))
    {π : Convexity.StdSimplex ℝ S} (hπ : IsStationary (transitionMatrix K) π) (f : S → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)
        - ∑ j, π.weights j * f j) ^ 2 ∂chainLaw K i) atTop (𝓝 0) := by
  haveI : Nonempty S := ⟨i⟩
  set B := ∑ x, |f x| with hB
  have hf (x : S) : |f x| ≤ B :=
    Finset.single_le_sum (f := fun y ↦ |f y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ ↦ abs_nonneg (f x)
  have hc : |∑ j, π.weights j * f j| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |π.weights j * f j| ≤ ∑ j, π.weights j * B :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (π.weights_nonneg j)]
            exact mul_le_mul_of_nonneg_left (hf j) (π.weights_nonneg j)
      _ = B := by rw [← Finset.sum_mul, π.total_of_fintype, one_mul]
  suffices h : Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)
      - ∑ j, π.weights j * f j) ^ 2 ∂chainLaw K i) atTop
      (𝓝 (∫ _ : ℕ → S, (0 : ℝ) ∂chainLaw K i)) by simpa using h
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
  · have hm : Measurable fun ω : ℕ → S ↦ ∑ k ∈ Finset.range n, f (ω k) :=
      Finset.measurable_sum _ fun k _ ↦ (measurable_of_finite f).comp (measurable_pi_apply k)
    exact (((hm.const_mul _).sub_const _).pow_const 2).aestronglyMeasurable
  · rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    rw [two_mul]
    refine add_le_add ?_ hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hB0
    · rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (Nat.cast_pos.2 hn)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun k ↦ |f (ω k)|) B
        fun k _ ↦ hf (ω k)
  · filter_upwards [ae_tendsto_timeAverage K (PMF.pure i) hirr hπ f] with ω hω
    simpa using ((hω.sub_const (∑ j, π.weights j * f j)).pow 2)

/-- **Occupation frequencies**: the fraction of time `(1/n) #{k < n : X_k = j}` that the chain
spends in the state `j` converges to `π j` in mean square. -/
theorem tendsto_integral_sq_occupation (hirr : IsIrreducible (transitionMatrix K))
    {π : Convexity.StdSimplex ℝ S} (hπ : IsStationary (transitionMatrix K) π) (j : S) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (if ω k = j then (1 : ℝ) else 0)
        - π.weights j) ^ 2 ∂chainLaw K i) atTop (𝓝 0) := by
  simpa using
    tendsto_integral_sq_timeAverage K i hirr hπ (fun x ↦ if x = j then (1 : ℝ) else 0)

end MathFinLib.FiniteMarkov
