/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.FiniteMarkovChain
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The Poisson equation of a finite irreducible chain

For a stochastic matrix `P` on a finite state space, irreducible, with stationary distribution `π`,
and any function `f`, the equation `(I - P) g = f - π f` has a solution `g`. The constants are the
only solutions of `(I - P) g = 0` (the maximum principle, `eq_of_mulVec_eq_self`), so `I - P` has
rank `n - 1`; its range lies in the hyperplane `{h | π · h = 0}`, since `π P = π`, of the same
dimension, hence is that hyperplane (`exists_poisson_solution`).

The solution turns the centred time average `∑_{k<n} (f(X_k) - π f)` into a martingale plus a
bounded remainder, which is how the almost-sure ergodic theorem is proved
(`Probability/Discrete/MarkovAlmostSure.lean`).

## Main results

* `MathFinLib.FiniteMarkov.eq_of_mulVec_eq_self`: a `P`-harmonic function of an irreducible chain is
  constant.
* `MathFinLib.FiniteMarkov.exists_poisson_solution`: `(I - P) g = f - π f` is solvable.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 1.4.25
* [D. Williams, *Probability with Martingales*][Williams1991], §12.1

## Tags

Markov chain, Poisson equation, stationary distribution, maximum principle, harmonic function,
fundamental matrix, MSC 60J10
-/

@[expose] public section

namespace MathFinLib.FiniteMarkov

open Matrix Module

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- **Maximum principle**: a function `g` with `P g = g` for an irreducible stochastic matrix is
constant. -/
lemma eq_of_mulVec_eq_self [Nonempty S] (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {g : S → ℝ} (hg : P *ᵥ g = g) (i j : S) : g i = g j := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max g
  have hpow (n : ℕ) : (P ^ n) *ᵥ g = g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hg, ih]
  have hall (j : S) : g j = g i₀ := by
    obtain ⟨n, -, hn⟩ := exists_pow_pos hirr i₀ j
    have h1 : ∑ l, (P ^ n) i₀ l = 1 := (Matrix.mem_rowStochastic_iff_sum.1 (pow_mem hP n)).2 i₀
    have h2 : ∑ l, (P ^ n) i₀ l * g l = g i₀ := congrFun (hpow n) i₀
    have hsum : ∑ l, (P ^ n) i₀ l * (g i₀ - g l) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, h2, ← Finset.sum_mul, h1]
      ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg
      (nonneg_of_mem_rowStochastic (pow_mem hP n)) (sub_nonneg.2 (hi₀ l))).1 hsum j
      (Finset.mem_univ j)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn.ne'
    · linarith
  rw [hall i, hall j]

/-- **The Poisson equation**: for an irreducible stochastic matrix with stationary distribution
`π`, every `f` has a `g` with `g - P g = f - π f`. -/
theorem exists_poisson_solution [Nonempty S] (hP : P ∈ rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {π : Convexity.StdSimplex ℝ S} (hπ : IsStationary P π) (f : S → ℝ) :
    ∃ g : S → ℝ, g - P *ᵥ g = f - fun _ ↦ π.weights ⬝ᵥ f := by
  let T : (S → ℝ) →ₗ[ℝ] (S → ℝ) := Matrix.mulVecLin (1 - P)
  let φ : (S → ℝ) →ₗ[ℝ] ℝ := ∑ i, π.weights i • LinearMap.proj i
  have hφ (g : S → ℝ) : φ g = π.weights ⬝ᵥ g := by simp [φ, dotProduct]
  have hT (g : S → ℝ) : T g = g - P *ᵥ g := by simp [T, Matrix.sub_mulVec]
  have hrange : LinearMap.range T ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, hφ, hT, dotProduct_sub, Matrix.dotProduct_mulVec, hπ, sub_self]
  have hone : (fun _ ↦ (1 : ℝ) : S → ℝ) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact fun h ↦ one_ne_zero (congrFun h i)
  have hker : LinearMap.ker T ≤ Submodule.span ℝ {(fun _ ↦ 1 : S → ℝ)} := fun g hg ↦ by
    rw [LinearMap.mem_ker, hT, sub_eq_zero] at hg
    obtain ⟨i₀⟩ := ‹Nonempty S›
    rw [Submodule.mem_span_singleton]
    exact ⟨g i₀, funext fun j ↦ by
      simpa using eq_of_mulVec_eq_self hP hirr hg.symm i₀ j⟩
  have hφtop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun r ↦
    ⟨fun _ ↦ r, by rw [hφ]; simp [dotProduct, ← Finset.sum_mul, π.total_of_fintype]⟩
  have hk : finrank ℝ (LinearMap.ker T) ≤ 1 :=
    (Submodule.finrank_mono hker).trans (finrank_span_singleton hone).le
  have hrT := LinearMap.finrank_range_add_finrank_ker T
  have hrφ := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφtop, finrank_top, Module.finrank_self] at hrφ
  have hrange_eq : LinearMap.range T = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_le hrange (by omega)
  have hmem : f - (fun _ ↦ π.weights ⬝ᵥ f) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, hφ, dotProduct_sub]
    simp [dotProduct, ← Finset.sum_mul, π.total_of_fintype]
  rw [← hrange_eq] at hmem
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, by rw [← hT]; exact hg⟩

end MathFinLib.FiniteMarkov
