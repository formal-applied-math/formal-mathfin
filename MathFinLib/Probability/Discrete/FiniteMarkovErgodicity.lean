/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.FiniteMarkovChain

/-!
# Finite irreducible chains: positivity and recurrence

For a Markov chain on a finite state space with irreducible transition matrix this file adds the
two facts the Perron–Frobenius picture needs beside what `FiniteMarkovChain` and `MarkovErgodic`
prove: every state is **recurrent** (the chain started at `i` returns to `i` with probability
one, hence visits it infinitely often), and the stationary distribution is **strictly positive**.
Recurrence is the divergence of `∑ₙ (Pⁿ) i i`: the row sums `∑ⱼ (Pⁿ) i j = 1` are not
summable in `n`, so some column `j` has a divergent sum, and `(P^{n+m}) i i ≥ (Pⁿ) i j (Pᵐ) j i`
with `(Pᵐ) j i > 0` transfers the divergence to the diagonal. No aperiodicity is used.

## Main results

* `MathFinLib.FiniteMarkov.not_summable_pow_diag`: `∑ₙ (Pⁿ) i i = ∞` for an irreducible
  row-stochastic matrix.
* `MathFinLib.FiniteMarkov.chainLaw_return_eq_one_of_isIrreducible`: an irreducible finite chain
  returns to its starting state with probability one.
* `MathFinLib.FiniteMarkov.chainLaw_visits_infinitely_often_of_isIrreducible`: and visits it
  infinitely often with probability one.
* `MathFinLib.FiniteMarkov.IsStationary.weights_pos`: a stationary distribution of an irreducible
  chain charges every state.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorems 1.3.12 and 1.4.25

## Tags

Markov chain, recurrence, positive stationary distribution, irreducible chain, ergodic theorem,
Perron–Frobenius, MSC 60J10, MSC 37A25
-/

@[expose] public section

namespace MathFinLib.FiniteMarkov

open Matrix Filter Topology MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- The Chapman–Kolmogorov inequality: a path `i → j → k` in `n` then `m` steps is one of the
paths `i → k` in `n + m` steps. -/
lemma pow_mul_pow_le_pow_add (hP : P ∈ rowStochastic ℝ S) (n m : ℕ) (i j k : S) :
    (P ^ n) i j * (P ^ m) j k ≤ (P ^ (n + m)) i k := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun l ↦ (P ^ n) i l * (P ^ m) l k)
    (fun l _ ↦ mul_nonneg (nonneg_of_mem_rowStochastic (pow_mem hP n))
      (nonneg_of_mem_rowStochastic (pow_mem hP m))) (Finset.mem_univ j)

/-- The `n`-step return probabilities of an irreducible stochastic matrix are not summable:
`∑ₙ (Pⁿ) i i = ∞`. -/
lemma not_summable_pow_diag (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible) (i : S) :
    ¬ Summable fun n : ℕ ↦ (P ^ n) i i := fun hs ↦ by
  have hcol (j : S) : Summable fun n : ℕ ↦ (P ^ n) i j := by
    obtain ⟨m, -, hm⟩ := exists_pow_pos hirr j i
    refine Summable.of_nonneg_of_le (fun n ↦ nonneg_of_mem_rowStochastic (pow_mem hP n))
      (fun n ↦ ?_) (((summable_nat_add_iff m).2 hs).mul_left (((P ^ m) j i)⁻¹))
    calc (P ^ n) i j = ((P ^ m) j i)⁻¹ * ((P ^ n) i j * (P ^ m) j i) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_pow_le_pow_add hP n m i j i)
        (inv_nonneg.2 hm.le)
  have hone : (fun n : ℕ ↦ ∑ j, (P ^ n) i j) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ (Matrix.mem_rowStochastic_iff_sum.1 (pow_mem hP n)).2 i
  have := summable_sum (s := Finset.univ) fun j _ ↦ hcol j
  rw [hone] at this
  exact one_ne_zero ((summable_const_iff _).1 this)

section Chain

variable [MeasurableSpace S] [MeasurableSingletonClass S] (K : S → PMF S)

/-- **Recurrence of a finite irreducible chain**: the chain started at `i` returns to `i` with
probability one. -/
theorem chainLaw_return_eq_one_of_isIrreducible (hirr : (transitionMatrix K).IsIrreducible)
    (i : S) : chainLaw K i {ω | ∃ n, 0 < n ∧ ω n = i} = 1 := by
  rw [chainLaw_return_eq_one_iff_tsum_eq_top]
  by_contra h
  refine not_summable_pow_diag (transitionMatrix_mem_rowStochastic K) hirr i ?_
  simpa only [chainLaw_visit_toReal_eq_pow K] using ENNReal.summable_toReal h

/-- A finite irreducible chain visits its starting state infinitely often with probability
one. -/
theorem chainLaw_visits_infinitely_often_of_isIrreducible
    (hirr : (transitionMatrix K).IsIrreducible) (i : S) :
    chainLaw K i (limsup (fun n ↦ {ω : ℕ → S | ω n = i}) atTop) = 1 :=
  chainLaw_visits_infinitely_often_eq_one K i (chainLaw_return_eq_one_of_isIrreducible K hirr i)

end Chain

/-- A stationary distribution of an irreducible stochastic matrix charges every state. -/
lemma IsStationary.weights_pos (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {π : Convexity.StdSimplex ℝ S} (hπ : IsStationary P π) (j : S) : 0 < π.weights j := by
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < π.weights i := by
    by_contra h
    push_neg at h
    linarith [π.total_of_fintype, Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ h i]
  exact pos_of_isIrreducible hP hirr π.weights_nonneg hπ.sum_mul hi₁ j

end MathFinLib.FiniteMarkov
