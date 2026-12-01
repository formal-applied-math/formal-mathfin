/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Init
public import MathFin.Probability.Discrete.MarkovPathMeasure

/-!
# The clustering test: exceptions of a two-state chain

The count test of a backtest is not allowed to stop at the count: the exceptions must also be
independent — four exceptions in one week with the right yearly total is inconsistent with the
model, because it says the model is missing the volatility clustering that produced them. This
file states the independence of exceptions at the level of path laws on two states: the
independence null is the chain whose next-state law does not depend on the current state
(`constTransition`); its cylinder probabilities factor per day
(`markovPathMeasure_constTransition_cylinder`), two chains share all cylinder probabilities
exactly when their transition laws agree (`markovPathMeasure_cylinders_eq_iff`), and the cluster
likelihood ratio of a path — the chain's cylinder probability divided by the independence
benchmark's — is the product of the per-day transition ratios
(`clusterLikelihoodRatio_eq_prod`) and, for full-support initial and benchmark laws, equals `1` on every path exactly when
every transition equals that specified benchmark law (`clusterLikelihoodRatio_eq_one_iff`).

## Main definitions

* `constTransition ν`: the independence benchmark for exceptions — the same next-state law `ν`
  after every current state.
* `clusterLikelihoodRatio init P ν path n`: the chain's `n`-cylinder probability at `path`
  divided by the benchmark's.

## Main results

* `markovPathMeasure_constTransition_cylinder`: under the benchmark, every cylinder probability
  is the initial probability times the product of the per-day benchmark masses.
* `markovPathMeasure_cylinders_eq_iff`: two chains with an initial law that charges both states
  have the same cylinder probabilities on all paths exactly when their transition laws agree.
* `clusterLikelihoodRatio_eq_prod`: the likelihood ratio is the product of the per-day ratios
  `P (path k) (path (k+1)) / ν (path (k+1))`.
* `clusterLikelihoodRatio_eq_one_iff`: the ratio is identically `1` exactly when `P i j = ν j`
  for both states `i` — no clustering.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 24 §24.9 (the
  clustering passage: exceptions arriving in a cluster are inconsistent with the model)
* [B. Christoffersen, *Evaluating Interval Forecasts*][Christoffersen1998]

## Tags

backtesting, exceptions, clustering, independence, Markov chain, likelihood ratio,
MSC 60J10, MSC 62P05, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- The independence benchmark for exceptions: the next-state law does not depend on the
current state. Under this transition every day's exception probability is the same, so the
exceptions carry no memory. -/
def constTransition (ν : PMF Bool) : Bool → PMF Bool := fun _ ↦ ν

/-- Under the independence benchmark, every cylinder probability factors as the initial
probability times the product of the per-day masses: the day-by-day form of "the exceptions are
independent". -/
theorem markovPathMeasure_constTransition_cylinder (init : PMF Bool) (ν : PMF Bool)
    (path : ℕ → Bool) (n : ℕ) :
    markovPathMeasure init (constTransition ν) (pathCylinder path n)
      = init (path 0) * ∏ k ∈ Finset.range n, ν (path (k + 1)) := by
  rw [markovPathMeasure_cylinder init (constTransition ν) path n]
  exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ rfl)

/-- **Independence of exceptions is transition-independence.** Two chains over the same initial
law, charging both states, have the same cylinder probabilities on all paths exactly when their
transition laws agree. For a two-state chain the agreement of the transitions is the statement
that the next-exception probability does not depend on whether the current day was an
exception. -/
theorem markovPathMeasure_cylinders_eq_iff {init : PMF Bool} {P Q : Bool → PMF Bool}
    (hinit : ∀ i : Bool, init i ≠ 0) :
    (∀ (path : ℕ → Bool) (n : ℕ),
        markovPathMeasure init P (pathCylinder path n)
          = markovPathMeasure init Q (pathCylinder path n))
      ↔ ∀ i j : Bool, P i j = Q i j := by
  constructor
  · intro hall i j
    have h := hall (fun k ↦ if k = 0 then i else j) 1
    rw [markovPathMeasure_cylinder, markovPathMeasure_cylinder] at h
    simp only [Finset.prod_range_one, ite_true, ite_eq_right (Nat.succ_ne_zero 0)] at h
    by_cases hQ : (Q i) j = 0
    · rw [hQ, mul_zero, mul_eq_zero] at h
      rcases h with hc | hc
      · exact absurd hc (hinit i)
      · rw [hQ]
        exact hc
    · have hinvt : (init i)⁻¹ * init i = 1 :=
        ENNReal.inv_mul_cancel (hinit i) (PMF.apply_ne_top init i)
      have h2 := congrArg (fun x : ℝ≥0∞ ↦ (init i)⁻¹ * x) h
      rw [← mul_assoc, ← mul_assoc, hinvt, one_mul, one_mul] at h2
      exact h2
  · intro h path n
    rw [show P = Q from by
      funext i
      exact Subtype.ext (funext (h i))]

/-! ### The cluster likelihood ratio -/

/-- The **cluster likelihood ratio** of a path: the chain's cylinder probability at `path`
divided by the independence benchmark's cylinder probability. The value is junk where the
benchmark's cylinder mass is `0` — that is, where `init (path 0) = 0` or some `ν (path (k+1))`
is `0` — and the theorems about it carry the corresponding positivity hypotheses. -/
noncomputable def clusterLikelihoodRatio (init : PMF Bool) (P : Bool → PMF Bool) (ν : PMF Bool)
    (path : ℕ → Bool) (n : ℕ) : ℝ≥0∞ :=
  markovPathMeasure init P (pathCylinder path n)
    / markovPathMeasure init (constTransition ν) (pathCylinder path n)

/-- The cluster likelihood ratio is the product of the per-day transition ratios: the
benchmark masses and the initial probability cancel. -/
theorem clusterLikelihoodRatio_eq_prod {init : PMF Bool} {P : Bool → PMF Bool} {ν : PMF Bool}
    {path : ℕ → Bool} {n : ℕ} (hinit : init (path 0) ≠ 0) (hν : ∀ j : Bool, ν j ≠ 0) :
    clusterLikelihoodRatio init P ν path n
      = ∏ k ∈ Finset.range n, P (path k) (path (k + 1)) / ν (path (k + 1)) := by
  rw [clusterLikelihoodRatio, markovPathMeasure_cylinder, markovPathMeasure_cylinder]
  simp only [constTransition]
  rw [ENNReal.mul_div_mul_left _ _ hinit (PMF.apply_ne_top init (path 0)),
    ← ENNReal.prod_div_distrib (f := fun k : ℕ ↦ P (path k) (path (k + 1)))
      (g := fun k : ℕ ↦ ν (path (k + 1))) (by
        intro i _ j _ _
        exact Or.inl (hν (path (i + 1))))]

/-- **No clustering, exactly as transition-independence.** The cluster likelihood ratio is
identically `1` on all paths exactly when the chain's transition law is the independence
benchmark. -/
theorem clusterLikelihoodRatio_eq_one_iff {init : PMF Bool} {P : Bool → PMF Bool} {ν : PMF Bool}
    (hν : ∀ j : Bool, ν j ≠ 0) (hinit : ∀ i : Bool, init i ≠ 0) :
    (∀ (path : ℕ → Bool) (n : ℕ), clusterLikelihoodRatio init P ν path n = 1)
      ↔ ∀ i j : Bool, P i j = ν j := by
  constructor
  · intro hall i j
    have h := hall (fun k ↦ if k = 0 then i else j) 1
    rw [clusterLikelihoodRatio_eq_prod (hinit i) hν] at h
    simp only [Finset.prod_range_one, ite_true, ite_eq_right (Nat.succ_ne_zero 0)] at h
    rw [div_eq_mul_inv] at h
    have h3 := congrArg (fun x : ℝ≥0∞ ↦ x * ν j) h
    rw [mul_assoc, ENNReal.inv_mul_cancel (hν j) (PMF.apply_ne_top ν j), mul_one, one_mul] at h3
    exact h3
  · intro h path n
    have hPQ : P = constTransition ν := by
      funext i
      exact Subtype.ext (funext (h i))
    rw [clusterLikelihoodRatio, hPQ, markovPathMeasure_constTransition_cylinder]
    have hne : init (path 0) * ∏ k ∈ Finset.range n, ν (path (k + 1)) ≠ 0 :=
      mul_ne_zero (hinit (path 0)) (Finset.prod_ne_zero_iff.2 fun k _ ↦ hν _)
    have hprod1 : ∏ x ∈ Finset.range n, ν (path (x + 1)) ≤ 1 :=
      Finset.prod_le_one (fun k _ ↦ PMF.coe_le_one ν _)
    have hnt : init (path 0) * ∏ k ∈ Finset.range n, ν (path (k + 1)) ≠ ∞ := by
      intro hc
      rw [ENNReal.mul_eq_top] at hc
      rcases hc with hc | hc
      · exact absurd hc.2 (ne_of_lt (lt_of_le_of_lt hprod1 (by norm_num)))
      · exact PMF.apply_ne_top init (path 0) hc.1
    refine ENNReal.div_self hne hnt

end MathFin
