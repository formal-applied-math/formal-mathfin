/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Discrete.FiniteMarkovChain
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The regime filter

A regime is a finite Markov chain that nobody observes. What is observed is a signal, drawn at
each date from a law that depends on the current regime: a large loss or none, a rating, a return
rounded to a grid. The filter keeps one weight per regime. At time `0` it starts from the law of
the regime, multiplies each weight by the probability its regime gives to the first observation,
and divides by the sum. At each later date it first moves the weights by the switching
probabilities, then does the same with the new observation.

This file proves that these weights are conditional probabilities. The pair (regime, observation)
is a Markov chain, and `pathLaw` is its law on trajectories, an instance of `markovPathMeasure`.
Under that law the filter's weight for the regime `s` at time `n` is the conditional probability
that the regime at time `n` is `s`, given the observations up to time `n` (`posterior_eq_cond`).
The step is the Markov property at time `n` (`markovPathMeasure_inter_shift`). The same argument
gives the forecast of the next observation, a mixture over the regimes with the predicted weights
(`cond_next_observation`).

No positivity is assumed. If the observations have probability zero, the filter divides `0` by `0`
and returns `0`, and conditioning on a null event gives the zero measure, so both sides agree. The
weights sum to one when the observations have positive probability.

The usual starting law is the stationary one. `predict` leaves a law unchanged exactly when it is
stationary for the transition matrix, in the sense of `FiniteMarkov.IsStationary`
(`isStationary_transitionMatrix_iff`). With two regimes `predict_eq_self_iff` computes it from the
two switching probabilities.

Observations take values in a countable type, because `markovPathMeasure` is the law of a chain on
a countable state space. Observation laws with densities are not covered, nor is the number of
observations a filter needs to notice a switch, `ln (1 / α) / D` in the source. The divergence `D`
of that formula, for two centred Gaussian laws, is `kl_gaussianReal_var_ratio`.

## Main definitions

* `emissionLaw`: the law of the pair (regime, observation) when the regime has a given law.
* `pathLaw`: the law of the regimes and the observations on trajectories.
* `observed`: the event that the observations up to time `n` are `y 0, …, y n`.
* `predict`, `update`: the two steps of the filter.
* `posterior`: the filter, started from a prior law of the regime.

## Main results

* `emissionLaw_apply`: the pair `(s, b)` has probability `p s * L s b`.
* `measurableSet_observed`: the event `observed y n` is measurable.
* `pathLaw_next`: the joint probability of the observations up to time `n` and of the next pair.
* `posterior_eq_cond`: the filter is the conditional law of the regime given the observations.
* `sum_posterior`: its weights sum to one when the observations have positive probability.
* `cond_next_observation`: the conditional law of the next observation.
* `isStationary_transitionMatrix_iff`: `predict` fixes exactly the stationary laws.
* `predict_eq_self_iff`: the stationary law of two regimes.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 21 §21.3 (the filter
  for two regimes, its stationary prior, and eq. (21.2))

## Tags

regime switching, hidden Markov model, filtering, Bayes' rule, posterior probability, forecast,
stationary distribution, MSC 60G35, MSC 60J10
-/

@[expose] public section

namespace MathFinLib.RegimeFilter

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

variable {ι β : Type*}

/-! ### The law of the regimes and the observations -/

/-- The law of the pair (regime, observation) when the regime has law `p` and the regime `s` emits
an observation of law `L s`. -/
noncomputable def emissionLaw (L : ι → PMF β) (p : PMF ι) : PMF (ι × β) :=
  p.bind fun s ↦ (L s).map (Prod.mk s)

/-- The pair `(s, b)` has probability `p s * L s b`. -/
lemma emissionLaw_apply (L : ι → PMF β) (p : PMF ι) (s : ι) (b : β) :
    emissionLaw L p (s, b) = p s * L s b := by
  classical
  rw [emissionLaw, PMF.bind_apply, tsum_eq_single s]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro c hc
      simp [Ne.symm hc]
  · intro t ht
    simp [PMF.map_apply, Ne.symm ht]

/-- The event that the observations up to time `n` are `y 0, …, y n`. -/
def observed (y : ℕ → β) (n : ℕ) : Set (ℕ → ι × β) := {ω | ∀ k ≤ n, (ω k).2 = y k}

/-! ### The filter -/

/-- The prediction step of the filter: the weights move by the switching probabilities. -/
noncomputable def predict [Fintype ι] (P : ι → PMF ι) (w : ι → ℝ≥0∞) (s : ι) : ℝ≥0∞ :=
  ∑ t, w t * P t s

/-- The update step: each weight is multiplied by the probability its regime gives to the
observation `b`, and the products are divided by their sum. -/
noncomputable def update [Fintype ι] (L : ι → PMF β) (w : ι → ℝ≥0∞) (b : β) (s : ι) : ℝ≥0∞ :=
  w s * L s b / ∑ u, w u * L u b

/-- The filter: `posterior init P L y n s` is the weight of the regime `s` after the observations
`y 0, …, y n`. It is the conditional probability of `s` by `posterior_eq_cond`. -/
noncomputable def posterior [Fintype ι] (init : PMF ι) (P : ι → PMF ι) (L : ι → PMF β)
    (y : ℕ → β) : ℕ → ι → ℝ≥0∞
  | 0 => update L init (y 0)
  | n + 1 => update L (predict P (posterior init P L y n)) (y (n + 1))

/-! ### The filter is the conditional law -/

section Law

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace β] [MeasurableSingletonClass β]

omit [MeasurableSingletonClass ι] in
/-- The event that the observations are `y 0, …, y n` is measurable. -/
lemma measurableSet_observed (y : ℕ → β) (n : ℕ) : MeasurableSet (observed (ι := ι) y n) :=
  (Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k) :
    Measurable fun (ω : ℕ → ι × β) k ↦ (ω k).2) (measurableSet_pathCylinder y n)

private lemma measurableSet_joint (y : ℕ → β) (n : ℕ) (s : ι) :
    MeasurableSet (observed y n ∩ {ω | (ω n).1 = s}) :=
  (measurableSet_observed y n).inter
    ((measurable_fst.comp (measurable_pi_apply n)) (measurableSet_singleton s))

variable [Countable β]

/-- The law on trajectories of the regimes and the observations: the regime starts with law `init`
and moves by `P`, and each regime `s` emits an observation of law `L s`. -/
noncomputable def pathLaw [Countable ι] (init : PMF ι) (P : ι → PMF ι) (L : ι → PMF β) :
    Measure (ℕ → ι × β) :=
  markovPathMeasure (emissionLaw L init) fun x ↦ emissionLaw L (P x.1)

variable (init : PMF ι) (P : ι → PMF ι) (L : ι → PMF β) (y : ℕ → β)

instance [Countable ι] : IsProbabilityMeasure (pathLaw init P L) :=
  inferInstanceAs (IsProbabilityMeasure (markovPathMeasure _ _))

private lemma pathLaw_zero [Countable ι] (s : ι) :
    pathLaw init P L (observed y 0 ∩ {ω | (ω 0).1 = s}) = init s * L s (y 0) := by
  have h : observed y 0 ∩ {ω | (ω 0).1 = s} = pathCylinder (fun _ ↦ (s, y 0)) 0 := by
    ext ω
    simp [observed, pathCylinder, Prod.ext_iff, and_comm]
  rw [h, pathLaw, markovPathMeasure_cylinder_zero, emissionLaw_apply]

variable [Fintype ι]

/-- The joint probabilities of the regime and an event sum to the probability of the event. -/
private lemma sum_joint (n : ℕ) {A : Set (ℕ → ι × β)} (hA : MeasurableSet A) :
    ∑ s, pathLaw init P L (A ∩ {ω | (ω n).1 = s}) = pathLaw init P L A := by
  have h := sum_measure_preimage_singleton (μ := (pathLaw init P L).restrict A) univ
    (f := fun ω : ℕ → ι × β ↦ (ω n).1) fun s _ ↦
      (measurable_fst.comp (measurable_pi_apply n)) (measurableSet_singleton s)
  simpa [Measure.restrict_apply' hA, Set.inter_comm A, Set.preimage] using h

/-- The observations up to time `n`, followed by the pair `(s, b)`: the regime moves from its
position at time `n` to `s`, and `s` emits `b`. This is the Markov property at time `n`. -/
theorem pathLaw_next (n : ℕ) (s : ι) (b : β) :
    pathLaw init P L (observed y n ∩ {ω | ω (n + 1) = (s, b)})
      = (∑ t, pathLaw init P L (observed y n ∩ {ω | (ω n).1 = t}) * P t s) * L s b := by
  have hU : observed y n ∩ {ω | ω (n + 1) = (s, b)}
      = ⋃ t ∈ (univ : Finset ι), (observed y n ∩ {ω | (ω n).1 = t}) ∩
          shiftBy n ⁻¹' stepCylinder (t, y n) (s, b) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, mem_stepCylinder, shiftBy,
      Set.mem_ofPred_eq, Nat.add_zero, mem_univ, exists_true_left]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(ω n).1, ⟨h1, rfl⟩, Prod.ext rfl (h1 n le_rfl), h2⟩
    · rintro ⟨t, ⟨h1, -⟩, -, h2⟩
      exact ⟨h1, h2⟩
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint fun t ↦
      (observed y n ∩ {ω | (ω n).1 = t}) ∩ shiftBy n ⁻¹' stepCylinder (t, y n) (s, b) :=
    fun t _ t' _ hne ↦ Set.disjoint_left.2 fun ω h h' ↦ hne (h.1.2.symm.trans h'.1.2)
  rw [hU, measure_biUnion_finset hd fun t _ ↦ (measurableSet_joint y n t).inter
    (measurable_shiftBy n (measurableSet_stepCylinder _ _)), sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  let B : Set (Π _ : Iic n, ι × β) :=
    {h | (∀ k, (h k).2 = y k) ∧ (h ⟨n, mem_Iic.2 le_rfl⟩).1 = t}
  have hB : observed y n ∩ {ω | (ω n).1 = t} = Preorder.frestrictLe n ⁻¹' B := by
    ext ω
    simp [observed, B]
  rw [hB, pathLaw, markovPathMeasure_inter_shift _ _ n (j := (t, y n)) B
    (fun h hh ↦ Prod.ext hh.2 (hh.1 _)) (measurableSet_stepCylinder _ _),
    markovPathMeasure_stepCylinder, emissionLaw_apply, mul_assoc]

private lemma pathLaw_succ (n : ℕ) (s : ι) :
    pathLaw init P L (observed y (n + 1) ∩ {ω | (ω (n + 1)).1 = s})
      = predict P (fun t ↦ pathLaw init P L (observed y n ∩ {ω | (ω n).1 = t})) s
        * L s (y (n + 1)) := by
  rw [predict, ← pathLaw_next]
  congr 1
  ext ω
  simp only [observed, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff, Nat.le_succ_iff,
    or_imp, forall_and, forall_eq]
  tauto

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma predict_div (w : ι → ℝ≥0∞) (c : ℝ≥0∞) (s : ι) :
    predict P (fun t ↦ w t / c) s = predict P w s / c := by
  simp only [predict, div_eq_mul_inv, sum_mul, mul_right_comm]

/-- The filter is the joint probability of the regime and the observations, divided by the
probability of the observations. -/
private lemma posterior_eq_div (n : ℕ) (s : ι) :
    posterior init P L y n s = pathLaw init P L (observed y n ∩ {ω | (ω n).1 = s})
      / pathLaw init P L (observed y n) := by
  induction n generalizing s with
  | zero =>
    rw [← sum_joint init P L 0 (measurableSet_observed y 0)]
    simp only [posterior, update, pathLaw_zero]
  | succ n ih =>
    have hJ (u : ι) : posterior init P L y n u = _ := ih u
    have hc (u : ι) : predict P (posterior init P L y n) u * L u (y (n + 1))
        = pathLaw init P L (observed y (n + 1) ∩ {ω | (ω (n + 1)).1 = u})
          * (pathLaw init P L (observed y n))⁻¹ := by
      rw [funext hJ, predict_div, div_eq_mul_inv, mul_right_comm, pathLaw_succ]
    simp only [posterior, update, hc, ← sum_mul]
    rw [sum_joint init P L (n + 1) (measurableSet_observed y (n + 1))]
    rcases eq_or_ne (pathLaw init P L (observed y n)) 0 with h0 | h0
    · have h1 : pathLaw init P L (observed y (n + 1) ∩ {ω | (ω (n + 1)).1 = s}) = 0 :=
        measure_mono_null (t := observed y n) (fun ω hω k hk ↦ hω.1 k (Nat.le_succ_of_le hk)) h0
      simp [h1]
    · exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
        (ENNReal.inv_ne_top.2 h0)

/-- **The filter is the conditional law of the regime.** After the observations `y 0, …, y n`, the
weight of the regime `s` is the conditional probability, under the law of the chain, that the
regime at time `n` is `s`. If the observations have probability zero, both sides are zero. -/
theorem posterior_eq_cond (n : ℕ) (s : ι) :
    posterior init P L y n s = (pathLaw init P L)[{ω | (ω n).1 = s} | observed y n] := by
  rw [posterior_eq_div, cond_apply (measurableSet_observed y n), mul_comm, div_eq_mul_inv]

/-- The weights of the filter sum to one when the observations have positive probability. -/
theorem sum_posterior {n : ℕ} (h : pathLaw init P L (observed y n) ≠ 0) :
    ∑ s, posterior init P L y n s = 1 := by
  simp only [posterior_eq_div, div_eq_mul_inv, ← sum_mul]
  rw [sum_joint init P L n (measurableSet_observed y n),
    ENNReal.mul_inv_cancel h (measure_ne_top _ _)]

/-- **The forecast of the filter.** Given the observations up to time `n`, the next observation
follows the mixture of the laws `L s`, weighted by the predicted probabilities of the regimes. -/
theorem cond_next_observation (n : ℕ) (b : β) :
    (pathLaw init P L)[{ω | (ω (n + 1)).2 = b} | observed y n]
      = ∑ s, predict P (posterior init P L y n) s * L s b := by
  have hb : MeasurableSet {ω : ℕ → ι × β | (ω (n + 1)).2 = b} :=
    (measurable_snd.comp (measurable_pi_apply (n + 1))) (measurableSet_singleton b)
  have h (s : ι) : predict P (posterior init P L y n) s * L s b
      = (pathLaw init P L (observed y n))⁻¹ * pathLaw init P L
        (observed y n ∩ {ω | (ω (n + 1)).2 = b} ∩ {ω | (ω (n + 1)).1 = s}) := by
    have he : observed y n ∩ {ω | (ω (n + 1)).2 = b} ∩ {ω | (ω (n + 1)).1 = s}
        = observed y n ∩ {ω | ω (n + 1) = (s, b)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff]
      tauto
    rw [he, pathLaw_next, funext (posterior_eq_div init P L y n), predict_div, div_eq_mul_inv,
      mul_right_comm, mul_comm, predict]
  rw [cond_apply (measurableSet_observed y n), sum_congr rfl fun s _ ↦ h s, ← mul_sum,
    sum_joint init P L (n + 1) ((measurableSet_observed y n).inter hb)]

end Law

/-! ### The stationary law -/

/-- A law of the regime is stationary for the transition matrix of `P` exactly when `predict` leaves
it unchanged. The point `π` of the simplex is the law `p` with real weights. -/
theorem isStationary_transitionMatrix_iff [Fintype ι] (P : ι → PMF ι) (p : PMF ι)
    (π : Convexity.StdSimplex ℝ ι) (h : ∀ s, π.weights s = (p s).toReal) :
    FiniteMarkov.IsStationary (transitionMatrix P) π ↔ predict P p = p := by
  unfold FiniteMarkov.IsStationary
  rw [funext_iff, funext_iff]
  refine forall_congr' fun s ↦ ?_
  have ht (t : ι) : p t * P t s ≠ ∞ := ENNReal.mul_ne_top (p.apply_ne_top t) ((P t).apply_ne_top s)
  rw [predict, ← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.2 fun t _ ↦ ht t)
    (p.apply_ne_top s), ENNReal.toReal_sum fun t _ ↦ ht t]
  simp [Matrix.vecMul, dotProduct, h, transitionMatrix_apply]

/-- With two regimes, `predict` leaves the law `p` unchanged exactly when the probability of the
regime `true` is the probability of switching to it, divided by the sum of the two switching
probabilities. The sum must be positive: a chain that never switches leaves every law unchanged. -/
theorem predict_eq_self_iff {P : Bool → PMF Bool} (h : P false true + P true false ≠ 0)
    (p : PMF Bool) :
    predict P p = p ↔ p true = P false true / (P false true + P true false) := by
  have hs (q : PMF Bool) : q true + q false = 1 := by
    rw [← Fintype.sum_bool, ← tsum_fintype (L := .unconditional _), q.tsum_coe]
  have h1 := hs p
  have h2 := hs (P true)
  have h3 := hs (P false)
  rw [ENNReal.eq_div_iff h
      (ENNReal.add_ne_top.2 ⟨(P false).apply_ne_top _, (P true).apply_ne_top _⟩),
    funext_iff, Bool.forall_bool, predict, predict, Fintype.sum_bool, Fintype.sum_bool]
  clear h hs
  lift p true to ℝ≥0 using p.apply_ne_top _ with x
  lift p false to ℝ≥0 using p.apply_ne_top _ with x'
  lift P true true to ℝ≥0 using (P true).apply_ne_top _ with a
  lift P true false to ℝ≥0 using (P true).apply_ne_top _ with a'
  lift P false true to ℝ≥0 using (P false).apply_ne_top _ with b
  lift P false false to ℝ≥0 using (P false).apply_ne_top _ with b'
  norm_cast at h1 h2 h3 ⊢
  simp only [← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one] at h1 h2 h3 ⊢
  constructor
  · rintro ⟨-, h4⟩
    linear_combination x * h2 + b * h1 - h4
  · intro h4
    constructor
    · linear_combination x' * h3 - b * h1 + h4
    · linear_combination x * h2 + b * h1 - h4

end MathFinLib.RegimeFilter
