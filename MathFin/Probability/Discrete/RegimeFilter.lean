/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import MathFin.Probability.Discrete.MarkovPathMeasure
public import MathFin.Probability.Discrete.ExceptionClustering
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The two-state regime filter

A regime is a latent two-state chain: volatility takes one of two values, the state switches
at random times, and the state is not observed. The Bayesian filter for it is cheap — predict
by the switching probability, update by Bayes against the two observation laws, renormalise:
"two multiplications per observation". This file states the filter on the library's Markov
path law: the joint (regime, observation) process is the Markov chain `regimeObsPathMeasure`
on `Bool × β` — the regime moves by the chain's transition `P`, the observation is drawn from
the regime's channel `L` — and its cylinder probabilities are exactly the weights the filter
recurses on (`regimeObs_cylinder_eq`, by `markovPathMeasure_cylinder`).

The headline, `regimePosterior_eq_cylinderMass`: the predict–update recursion
(`regimePosterior`) computes exactly the joint path law's regime weights normalized by the
total evidence weight — after the observations `y 0, …, y n`, the filter's weight for regime
`s` is the joint law's total mass on regime histories ending in `s` (with the observations as
given) divided by its total mass over all regime histories. Corollaries: the posterior is a
probability (`regimePosterior_nonneg`, `regimePosterior_sum_eq_one`,
`regimePosterior_mem_Icc`, the `[0, 1]` invariant), and the stationary prior implied by the
switching probabilities is a fixed point of the predict step (`regimeStationaryPrior`), which
is the prior the filter is started from so as not to open biased toward either regime.

The detection question — how many observations a regime shift takes to notice — is answered
by Wald's delay `≈ ln(1/α)/D`, whose denominator `D` is the per-observation
Kullback–Leibler discrimination information between the two regimes' observation laws. For
centred Gaussian observation laws with variance ratio `r = σ²_high/σ²_low`, `D = ½(r − 1 −
ln r)` is the library's `MathFin.kl_gaussianReal_var_ratio`
(`MathFin/Probability/Laws/Estimation.lean`); the delay itself is not restated here. The
delay names no quantity the filter computes, and the filter names no quantity the delay
needs: the connection between them is that both are read off the same two observation laws.

## Main definitions

* `regimeObsJoint`, `regimeObsKernel`, `regimeObsPathMeasure`: the joint (regime, observation)
  chain — the point mass of a pair `(s, b)` is `init s * (L s) b`, and the one-step law moves
  the regime by `P` and draws the observation from the new regime's channel `L`.
* `regimeObsWeight`: the cylinder probability of a (regime history, observations) pair.
* `filterPredict`, `filterUpdate`, `filterStep`: the predict, update and combined
  predict–update steps of the filter.
* `regimePosterior`: the filtered regime weights by the recursion.
* `regimeStationaryPrior`: the stationary prior implied by the switching probabilities.

## Main results

* `regimeObs_cylinder_eq`: the joint chain's cylinder probability along a paired path equals
  the product of the per-step masses.
* `regimeWeights_eq_cylinderMass`: the recursion's unnormalized weights are the joint law's
  total mass on regime histories ending in the regime.
* `regimePosterior_eq_cylinderMass`: the recursion computes the normalized regime weights —
  the filter is the chain's posterior.
* `regimePosterior_nonneg`, `regimePosterior_sum_eq_one`, `regimePosterior_mem_Icc`: the
  `[0, 1]` invariant.
* `regimeStationaryPrior_isPrior`, `regimeStationaryPrior_isFixedPoint`: the stationary prior
  exists and is a fixed point of the predict step.
* `regimePosterior_eq_cylinderMass_applies`, `regimeFilter_uniformInstance`: every hypothesis
  is satisfiable, on the uniform instance.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 21 §21.3 (the
  two-state filter; eq. (21.2)'s delay and discrimination information `D`)

## Tags

regime filter, hidden Markov model, Bayes recursion, two-state chain, filtering,
MSC 60J10, MSC 62M20
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]

/-! ### The joint (regime, observation) chain -/

/-- The joint (regime, observation) chain's initial law: the point mass of a pair `(s, b)` is
the prior mass of regime `s` times the mass `b` carries under `s`'s channel. -/
noncomputable def regimeObsJoint (init : PMF Bool) (L : Bool → PMF β) : PMF (Bool × β) :=
  PMF.ofFintype (fun q ↦ init q.1 * (L q.1) q.2) (by
    rw [Fintype.sum_prod_type]
    have key : ∀ s : Bool, ∑ b : β, init s * (L s) b = init s := fun s ↦ by
      rw [← Finset.mul_sum, show (∑ b : β, (L s) b = 1) from
        by simpa [tsum_fintype] using PMF.tsum_coe (L s), mul_one]
    rw [Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦ key s]
    exact (by simpa [tsum_fintype] using PMF.tsum_coe init))

/-- The joint chain's one-step law from a (regime, observation) pair: the regime moves by the
chain's transition `P`, then the observation is drawn from the *new* regime's channel `L`. -/
noncomputable def regimeObsKernel (P : Bool → PMF Bool) (L : Bool → PMF β) :
    Bool × β → PMF (Bool × β) :=
  fun t ↦ PMF.ofFintype (fun q ↦ (P t.1) q.1 * (L q.1) q.2) (by
    rw [Fintype.sum_prod_type]
    have key : ∀ s : Bool, ∑ b : β, (P t.1) s * (L s) b = (P t.1) s := fun s ↦ by
      rw [← Finset.mul_sum, show (∑ b : β, (L s) b = 1) from
        by simpa [tsum_fintype] using PMF.tsum_coe (L s), mul_one]
    rw [Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦ key s]
    exact (by simpa [tsum_fintype] using PMF.tsum_coe (P t.1)))

/-- The law of the joint (regime, observation) process on trajectories: the Markov path
measure of the joint chain. Its cylinder probabilities are the filter's weights
(`regimeObs_cylinder_eq`). -/
noncomputable def regimeObsPathMeasure (init : PMF Bool) (P : Bool → PMF Bool)
    (L : Bool → PMF β) : Measure (ℕ → Bool × β) :=
  markovPathMeasure (regimeObsJoint init L) (regimeObsKernel P L)

instance (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β) :
    IsProbabilityMeasure (regimeObsPathMeasure init P L) :=
  inferInstanceAs (IsProbabilityMeasure
    (markovPathMeasure (regimeObsJoint init L) (regimeObsKernel P L)))

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The joint path following regime history `h` and observations `y` up to time `n`
(the coordinates past `n` are never read by the cylinder). -/
def pairPath {n : ℕ} (h : Fin (n + 1) → Bool) (y : ℕ → β) : ℕ → Bool × β :=
  fun k ↦ if hk : k < n + 1 then (h ⟨k, hk⟩, y k) else (h ⟨n, by omega⟩, y n)

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
lemma pairPath_lt {n : ℕ} (h : Fin (n + 1) → Bool) (y : ℕ → β) {k : ℕ} (hk : k ≤ n) :
    pairPath h y k = (h ⟨k, by omega⟩, y k) := by
  simp [pairPath, show k < n + 1 from Nat.lt_succ_of_le hk]

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The weight the joint chain assigns to following regime history `h` with observations
`y` up to time `n`: the prior mass of the first regime, times the mass its first observation
carries, times the product over steps of (transition × new-regime observation). -/
noncomputable def regimeObsWeight (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    {n : ℕ} (h : Fin (n + 1) → Bool) (y : ℕ → β) : ℝ :=
  (init (h ⟨0, by omega⟩)).toReal * (L (h ⟨0, by omega⟩) (y 0)).toReal *
    ∏ k : Fin n, (P (h ⟨k, Nat.lt_succ_of_lt k.isLt⟩)
        (h ⟨k + 1, Nat.succ_lt_succ k.isLt⟩)).toReal *
      (L (h ⟨k + 1, Nat.succ_lt_succ k.isLt⟩) (y (k + 1))).toReal

/-- **The joint chain's cylinder probability is the filter's weight.** Under the joint
(regime, observation) chain, the probability of a trajectory that follows regime history `h`
with observations `y` up to time `n` is the initial pair mass times the product over steps of
the one-step masses — `markovPathMeasure_cylinder` (the path law of a Markov chain) applied
to the joint chain, whose initial law and one-step law carry the point masses by
construction. -/
theorem regimeObs_cylinder_eq (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    {n : ℕ} (h : Fin (n + 1) → Bool) (y : ℕ → β) :
    regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)
      = (init (h ⟨0, by omega⟩) * (L (h ⟨0, by omega⟩)) (y 0)) *
          ∏ k : Fin n, (P (h ⟨k, Nat.lt_succ_of_lt k.isLt⟩)
              (h ⟨k + 1, Nat.succ_lt_succ k.isLt⟩)) *
            (L (h ⟨k + 1, Nat.succ_lt_succ k.isLt⟩) (y (k + 1))) := by
  rw [regimeObsPathMeasure, markovPathMeasure_cylinder, Finset.prod_range,
    Finset.prod_congr rfl fun k (_ : k ∈ Finset.univ) ↦ by
      rw [pairPath_lt h y (Nat.le_of_lt k.isLt), pairPath_lt h y (by omega)],
    pairPath_lt h y (by omega)]
  simp only [regimeObsJoint, regimeObsKernel, PMF.ofFintype_apply]

/-- The cylinder mass of a (history, observations) pair, in `ℝ`: the weight. -/
lemma regimeObs_cylinder_toReal (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    {n : ℕ} (h : Fin (n + 1) → Bool) (y : ℕ → β) :
    (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal
      = regimeObsWeight init P L h y := by
  rw [regimeObs_cylinder_eq, regimeObsWeight, ENNReal.toReal_mul, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_mul]

/-! ### Appending a last state to a regime history -/

/-- The regime history `h` extended by the last state `c`. -/
private def finSnoc {m : ℕ} (h : Fin m → Bool) (c : Bool) : Fin (m + 1) → Bool :=
  fun k ↦ if hk : (k : ℕ) < m then h ⟨k, hk⟩ else c

private lemma finSnoc_of_lt {m : ℕ} (h : Fin m → Bool) (c : Bool) (k : Fin (m + 1))
    (hk : (k : ℕ) < m) :
    finSnoc h c k = h ⟨(k : ℕ), hk⟩ := by
  simp only [finSnoc]
  split
  · rfl
  · omega

private lemma finSnoc_of_ge {m : ℕ} (h : Fin m → Bool) (c : Bool) (k : Fin (m + 1))
    (hk : m ≤ (k : ℕ)) :
    finSnoc h c k = c := by
  simp only [finSnoc]
  split
  · omega
  · rfl

/-- Appending a last state is a bijection between (shorter history, last state) and
histories one step longer. -/
private def finSnocEquiv (m : ℕ) : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) where
  toFun p := finSnoc p.1 p.2
  invFun h := (fun k ↦ h (Fin.castSucc k), h (Fin.last m))
  left_inv p := by
    obtain ⟨h, c⟩ := p
    refine Prod.ext (funext fun k' ↦ ?_) ?_
    · dsimp only
      have hval : ((Fin.castSucc k' : Fin (m + 1)) : ℕ) < m := by
        simp [Fin.val_castSucc]
      rw [finSnoc_of_lt h c (Fin.castSucc k') hval]
      exact congrArg h (Fin.ext (Fin.val_castSucc k'))
    · dsimp only
      rw [finSnoc_of_ge h c (Fin.last m) (by simp [Fin.val_last])]
  right_inv h := by
    funext k
    dsimp only
    by_cases hk : (k : ℕ) < m
    · rw [finSnoc_of_lt (fun k' : Fin m ↦ h (Fin.castSucc k')) (h (Fin.last m)) k hk]
      exact congrArg h (Fin.ext (by simp [Fin.castSucc]))
    · have hk' : (k : ℕ) = m := by omega
      rw [finSnoc_of_ge (fun k' : Fin m ↦ h (Fin.castSucc k')) (h (Fin.last m)) k
        (by omega)]
      exact congrArg h (Fin.ext (by rw [Fin.val_last, hk']))

/-- Reindex a sum over histories one step longer through the appended last state. -/
private lemma sumFinSnoc {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    ∑ h : Fin (m + 1) → Bool, g h = ∑ h : Fin m → Bool, ∑ c : Bool, g (finSnoc h c) := by
  have h2 := Fintype.sum_prod_type
    (fun p : (Fin m → Bool) × Bool ↦ g (finSnoc p.1 p.2))
  exact (Fintype.sum_equiv (finSnocEquiv m).symm (fun x : Fin (m + 1) → Bool ↦ g x)
    (fun p : (Fin m → Bool) × Bool ↦ g (finSnoc p.1 p.2))
    (fun x ↦ (congrArg g ((finSnocEquiv m).right_inv x)).symm)).trans h2

/-- A sum over histories with a prescribed last state drops the last coordinate. -/
private lemma sumFinSnoc_last {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (t : Bool) :
    ∑ h ∈ Finset.univ.filter (fun h ↦ h (Fin.last m) = t), g h
      = ∑ h : Fin m → Bool, g (finSnoc h t) := by
  rw [Finset.sum_filter, sumFinSnoc]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) ↦ by
    rw [finSnoc_of_ge h c (Fin.last m) (by simp [Fin.val_last])]]
  rw [Finset.sum_ite_eq' Finset.univ t (fun c ↦ g (finSnoc h c))]
  simp

/-- Partition a sum over histories by their last state. -/
lemma sum_univ_partition_last {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    ∑ h : Fin (m + 1) → Bool, g h
      = ∑ t : Bool, ∑ h ∈ Finset.univ.filter (fun h ↦ h (Fin.last m) = t), g h := by
  calc ∑ h : Fin (m + 1) → Bool, g h
      = ∑ h ∈ Finset.univ, ∑ t : Bool, (if h (Fin.last m) = t then g h else 0) := by
        refine Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ) ↦ ?_
        rw [Finset.sum_ite_eq Finset.univ (h (Fin.last m)) (fun _ : Bool ↦ g h)]
        simp
    _ = ∑ t : Bool, ∑ h ∈ Finset.univ, (if h (Fin.last m) = t then g h else 0) :=
        Finset.sum_comm
    _ = ∑ t : Bool, ∑ h ∈ Finset.univ.filter (fun h ↦ h (Fin.last m) = t), g h := by
        exact Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦
          (Finset.sum_filter _ _).symm

/-! ### The filter -/

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The predict step of the two-state regime filter: the current regime weights pushed
through the chain's one-step transition law ("predict by the switching probability"). -/
noncomputable def filterPredict (P : Bool → PMF Bool) (w : Bool → ℝ) : Bool → ℝ :=
  fun s ↦ ∑ t, w t * (P t s).toReal

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The update step of the two-state regime filter: the predicted weights reweighted by the
observation's regime-conditional likelihoods and renormalised. The value is junk where the
evidence `∑ u, w u * (L u y).toReal` is `0` — the theorems about it carry the positivity that
rules this out. -/
noncomputable def filterUpdate (L : Bool → PMF β) (w : Bool → ℝ) (y : β) : Bool → ℝ :=
  fun s ↦ w s * (L s y).toReal / ∑ u, w u * (L u y).toReal

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- One filter step: predict by the transition law, then update on the new observation —
"two multiplications per observation". -/
noncomputable def filterStep (P : Bool → PMF Bool) (L : Bool → PMF β) (w : Bool → ℝ)
    (y : β) : Bool → ℝ :=
  filterUpdate L (filterPredict P w) y

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The two-state regime filter: `regimePosterior init P L y n s` is the filtered weight of
regime `s` after the observations `y 0, …, y n` — the recursion starts from the prior updated
on the first observation, and each further observation costs one predict–update step
(Bagaria ch. 21 §21.3). It is the joint chain's posterior probability of the regime given the
observations whenever the evidence is positive (`regimePosterior_eq_cylinderMass`,
`regimePosterior_sum_eq_one`); where the evidence is `0` the value is junk `0`. -/
noncomputable def regimePosterior (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) : ℕ → Bool → ℝ
  | 0 => filterUpdate L (fun s ↦ (init s).toReal) (y 0)
  | n + 1 => filterStep P L (regimePosterior init P L y n) (y (n + 1))

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The filter's unnormalized weights, by the forward recursion. -/
noncomputable def regimeWeights (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) : ℕ → Bool → ℝ
  | 0 => fun s ↦ (init s).toReal * (L s (y 0)).toReal
  | n + 1 => fun s ↦ (∑ t, regimeWeights init P L y n t * (P t s).toReal)
      * (L s (y (n + 1))).toReal

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
private lemma regimeWeights_zero (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) (s : Bool) :
    regimeWeights init P L y 0 s = (init s).toReal * (L s (y 0)).toReal := rfl

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
private lemma regimeWeights_succ (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) (n : ℕ) (s : Bool) :
    regimeWeights init P L y (n + 1) s
      = (∑ t, regimeWeights init P L y n t * (P t s).toReal)
          * (L s (y (n + 1))).toReal := rfl

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
private lemma regimePosterior_succ (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) (n : ℕ) :
    regimePosterior init P L y (n + 1)
      = filterStep P L (regimePosterior init P L y n) (y (n + 1)) := rfl

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
private lemma weightSnoc (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) {n : ℕ} (h : Fin (n + 1) → Bool) (c : Bool) :
    regimeObsWeight init P L (finSnoc h c) y
      = regimeObsWeight init P L h y * (P (h (Fin.last n)) c).toReal
          * (L c (y (n + 1))).toReal := by
  rw [regimeObsWeight, regimeObsWeight, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc]
  rw [Finset.prod_congr rfl fun k (_ : k ∈ Finset.univ) ↦ by
    rw [finSnoc_of_lt (m := n + 1) h c
        (⟨↑k, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt k.isLt)⟩ : Fin (n + 2))
        (Nat.lt_succ_of_lt k.isLt),
      finSnoc_of_lt (m := n + 1) h c
        (⟨↑k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ : Fin (n + 2))
        (Nat.succ_lt_succ k.isLt)]]
  simp only [Fin.val_last]
  rw [finSnoc_of_lt (m := n + 1) h c (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2))
      (Nat.zero_lt_succ n),
    finSnoc_of_lt (m := n + 1) h c
      (⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ : Fin (n + 2)) (Nat.lt_succ_self n),
    finSnoc_of_ge (m := n + 1) h c
      (⟨n + 1, Nat.succ_lt_succ (Nat.lt_succ_self n)⟩ : Fin (n + 2)) (Nat.le_refl (n + 1))]
  have hlastFin : ((Fin.last n : Fin (n + 1))) = ⟨n, Nat.lt_succ_self n⟩ := rfl
  rw [hlastFin]
  push_cast
  ring

/-! ### The recursion is the chain's posterior -/

/-- The recursion's unnormalized weights are the joint path law's total mass on regime
histories ending in the regime: each step appends one (transition, observation) pair to every
history, by `markovPathMeasure_cylinder`'s factorization. -/
theorem regimeWeights_eq_cylinderMass (init : PMF Bool) (P : Bool → PMF Bool)
    (L : Bool → PMF β) (y : ℕ → β) :
    ∀ (n : ℕ) (s : Bool),
    ∑ h ∈ Finset.univ.filter (fun h ↦ h (Fin.last n) = s),
      (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal
      = regimeWeights init P L y n s := by
  intro n
  induction n with
  | zero =>
      intro s
      rw [Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ.filter _) ↦
        regimeObs_cylinder_toReal init P L h y]
      rw [sumFinSnoc_last (fun h ↦ regimeObsWeight init P L h y) s, regimeWeights_zero]
      have hcard : ∀ h : Fin 0 → Bool, h = default := fun h ↦ Subsingleton.elim h default
      have hsum0 : ∑ h' : Fin 0 → Bool,
          regimeObsWeight init P L (finSnoc (m := 0) h' s) y
            = regimeObsWeight init P L (finSnoc (m := 0) default s) y := by
        rw [Finset.sum_congr rfl
          (f := fun h' : Fin 0 → Bool ↦
              regimeObsWeight init P L (finSnoc (m := 0) h' s) y)
          (g := fun _ : Fin 0 → Bool ↦
              regimeObsWeight init P L (finSnoc (m := 0) default s) y)
          (fun h (_ : h ∈ Finset.univ) ↦ by rw [hcard h]),
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        have hcard1 : Fintype.card (Fin 0 → Bool) = 1 := by decide
        rw [hcard1, Nat.cast_one, one_mul]
      rw [hsum0]
      simp only [regimeObsWeight]
      rw [finSnoc_of_ge (m := 0) default s (⟨0, Nat.zero_lt_one⟩ : Fin 1) (Nat.zero_le 0)]
      simp
  | succ n ih =>
      intro s
      rw [Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ.filter _) ↦
        regimeObs_cylinder_toReal init P L h y]
      rw [sumFinSnoc_last (fun h ↦ regimeObsWeight init P L h y) s,
        Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ) ↦ weightSnoc init P L y h s]
      rw [← Finset.sum_mul]
      rw [sum_univ_partition_last (fun h ↦ regimeObsWeight init P L h y *
        (P (h (Fin.last n)) s).toReal), Finset.sum_mul, regimeWeights_succ,
        Finset.sum_mul]
      have ihw : ∀ t : Bool, ∑ h ∈ Finset.univ.filter (fun h ↦ h (Fin.last n) = t),
          regimeObsWeight init P L h y = regimeWeights init P L y n t := fun t ↦ by
        rw [Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ.filter _) ↦
          (regimeObs_cylinder_toReal init P L h y).symm]
        exact ih t
      refine Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦ ?_
      rw [Finset.sum_congr rfl fun h (hm : h ∈ Finset.univ.filter _) ↦ by
        rw [(Finset.mem_filter.mp hm).2], ← Finset.sum_mul, ihw t]

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
private lemma regimePosterior_eq_weights_div (init : PMF Bool) (P : Bool → PMF Bool)
    (L : Bool → PMF β) (y : ℕ → β) :
    ∀ (n : ℕ), (∀ j ≤ n, 0 < ∑ u, regimeWeights init P L y j u) → ∀ s : Bool,
    regimePosterior init P L y n s
      = regimeWeights init P L y n s / ∑ u, regimeWeights init P L y n u := by
  intro n
  induction n with
  | zero =>
      intro _ s
      rfl
  | succ n ih =>
      intro hall s
      have hD : 0 < ∑ u, regimeWeights init P L y n u :=
        hall n (Nat.le_succ n)
      have hne : ∑ u, regimeWeights init P L y n u ≠ 0 := ne_of_gt
        (hall n (Nat.le_succ n))
      have hpre : ∀ u : Bool, filterPredict P (regimePosterior init P L y n) u
          = filterPredict P (regimeWeights init P L y n) u
              / ∑ u, regimeWeights init P L y n u := by
        intro u
        simp only [filterPredict, ih (fun j hj ↦ hall j (Nat.le_succ_of_le hj)),
          div_mul_eq_mul_div, ← Finset.sum_div]
      rw [regimePosterior_succ, filterStep, filterUpdate]
      simp only [hpre]
      simp only [filterPredict, div_mul_eq_mul_div, ← Finset.sum_div,
        regimeWeights_succ]
      field_simp

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The recursion's unnormalized weights are positive at every level: with a prior that
charges both regimes, a transition law that charges every move, and channels that charge
every observation, every (history, observations) pair carries positive weight. -/
private lemma regimeWeights_pos {init : PMF Bool} {P : Bool → PMF Bool} {L : Bool → PMF β}
    (y : ℕ → β) (hinit : ∀ t : Bool, init t ≠ 0) (hP : ∀ i j : Bool, P i j ≠ 0)
    (hL : ∀ t : Bool, ∀ b : β, (L t) b ≠ 0) :
    ∀ (j : ℕ) (t : Bool), 0 < regimeWeights init P L y j t := by
  intro j
  induction j with
  | zero =>
      intro t
      rw [regimeWeights_zero]
      exact mul_pos
        (ENNReal.toReal_pos_iff.mpr
          ⟨lt_of_le_of_ne zero_le (Ne.symm (hinit t)), Ne.lt_top (PMF.apply_ne_top _ _)⟩)
        (ENNReal.toReal_pos_iff.mpr
          ⟨lt_of_le_of_ne zero_le (Ne.symm (hL t _)), Ne.lt_top (PMF.apply_ne_top _ _)⟩)
  | succ j ih =>
      intro t
      rw [regimeWeights_succ]
      exact mul_pos
        (Finset.sum_pos'
          (fun u (_ : u ∈ Finset.univ) ↦ le_of_lt (mul_pos (ih u)
            (ENNReal.toReal_pos_iff.mpr
              ⟨lt_of_le_of_ne zero_le (Ne.symm (hP u t)), Ne.lt_top (PMF.apply_ne_top _ _)⟩)))
          ⟨default, Finset.mem_univ default, mul_pos (ih default)
            (ENNReal.toReal_pos_iff.mpr
              ⟨lt_of_le_of_ne zero_le (Ne.symm (hP default t)),
                Ne.lt_top (PMF.apply_ne_top _ _)⟩)⟩)
        (ENNReal.toReal_pos_iff.mpr
          ⟨lt_of_le_of_ne zero_le (Ne.symm (hL t _)), Ne.lt_top (PMF.apply_ne_top _ _)⟩)

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
private lemma regimeWeights_sum_pos {init : PMF Bool} {P : Bool → PMF Bool} {L : Bool → PMF β}
    (y : ℕ → β) (hinit : ∀ t : Bool, init t ≠ 0) (hP : ∀ i j : Bool, P i j ≠ 0)
    (hL : ∀ t : Bool, ∀ b : β, (L t) b ≠ 0) (j : ℕ) :
    0 < ∑ u, regimeWeights init P L y j u :=
  Finset.sum_pos' (fun u (_ : u ∈ Finset.univ) ↦ le_of_lt
    (regimeWeights_pos y hinit hP hL j u))
    ⟨default, Finset.mem_univ default, regimeWeights_pos y hinit hP hL j default⟩

/-- **The filter recursion is the chain's posterior.** The predict–update recursion computes
exactly the joint (regime, observation) chain's regime weights normalized by the total
evidence weight: the filter's weight for regime `s` after the observations `y 0, …, y n` is
the joint path law's total mass on regime histories ending in `s`, divided by its total mass
over all regime histories. -/
theorem regimePosterior_eq_cylinderMass (init : PMF Bool) (P : Bool → PMF Bool)
    (L : Bool → PMF β) (y : ℕ → β) (n : ℕ) (s : Bool)
    (hinit : ∀ t : Bool, init t ≠ 0) (hP : ∀ i j : Bool, P i j ≠ 0)
    (hL : ∀ t : Bool, ∀ b : β, (L t) b ≠ 0) :
    regimePosterior init P L y n s
      = (∑ h ∈ Finset.univ.filter (fun h ↦ h (Fin.last n) = s),
          (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal)
        / (∑ h : Fin (n + 1) → Bool,
          (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal) := by
  have hmass : ∀ h : Fin (n + 1) → Bool,
      (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal
        = regimeObsWeight init P L h y := fun h ↦ regimeObs_cylinder_toReal init P L h y
  have hall : ∀ j ≤ n, 0 < ∑ u, regimeWeights init P L y j u := fun j _ ↦
    regimeWeights_sum_pos y hinit hP hL j
  rw [regimePosterior_eq_weights_div init P L y n hall s,
    regimeWeights_eq_cylinderMass init P L y n s]
  congr 1
  rw [sum_univ_partition_last (g := fun h ↦
      (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal)]
  exact Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦
    (regimeWeights_eq_cylinderMass init P L y n t).symm

/-! ### The `[0, 1]` invariant -/

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The filter's posterior is nonnegative. -/
theorem regimePosterior_nonneg (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) (n : ℕ) (s : Bool)
    (hinit : ∀ t : Bool, init t ≠ 0) (hP : ∀ i j : Bool, P i j ≠ 0)
    (hL : ∀ t : Bool, ∀ b : β, (L t) b ≠ 0) :
    0 ≤ regimePosterior init P L y n s := by
  have hall : ∀ j ≤ n, 0 < ∑ u, regimeWeights init P L y j u := fun j _ ↦
    regimeWeights_sum_pos y hinit hP hL j
  rw [regimePosterior_eq_weights_div init P L y n hall s]
  exact div_nonneg (le_of_lt (regimeWeights_pos y hinit hP hL n s))
    (le_of_lt (hall n (Nat.le_refl n)))

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The filter's posterior weights sum to one: it is a probability distribution over the
two regimes. -/
theorem regimePosterior_sum_eq_one (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) (n : ℕ)
    (hinit : ∀ t : Bool, init t ≠ 0) (hP : ∀ i j : Bool, P i j ≠ 0)
    (hL : ∀ t : Bool, ∀ b : β, (L t) b ≠ 0) :
    ∑ s, regimePosterior init P L y n s = 1 := by
  have hD : 0 < ∑ u, regimeWeights init P L y n u :=
    regimeWeights_sum_pos y hinit hP hL n
  rw [Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦
    regimePosterior_eq_weights_div init P L y n (fun j _ ↦
      regimeWeights_sum_pos y hinit hP hL j) s, ← Finset.sum_div, div_self hD.ne']

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- **The `[0, 1]` invariant.** The filter's posterior for each regime lies in `[0, 1]`. -/
theorem regimePosterior_mem_Icc (init : PMF Bool) (P : Bool → PMF Bool) (L : Bool → PMF β)
    (y : ℕ → β) (n : ℕ) (s : Bool)
    (hinit : ∀ t : Bool, init t ≠ 0) (hP : ∀ i j : Bool, P i j ≠ 0)
    (hL : ∀ t : Bool, ∀ b : β, (L t) b ≠ 0) :
    regimePosterior init P L y n s ∈ Set.Icc (0 : ℝ) 1 := by
  have hD : 0 < ∑ u, regimeWeights init P L y n u :=
    regimeWeights_sum_pos y hinit hP hL n
  constructor
  · exact regimePosterior_nonneg init P L y n s hinit hP hL
  · rw [regimePosterior_eq_weights_div init P L y n (fun j _ ↦
      regimeWeights_sum_pos y hinit hP hL j) s, div_le_one hD, Fintype.sum_bool]
    cases s with
    | true =>
        have hw := regimeWeights_pos y hinit hP hL n false
        linarith
    | false =>
        have hw := regimeWeights_pos y hinit hP hL n true
        linarith

/-! ### The stationary prior -/

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The stationary prior implied by the switching probabilities: with `a` the
true-to-false switching probability and `b` the false-to-true one, the prior that charges
`true` with `b/(a+b)` and `false` with `a/(a+b)`. The value is junk where `a + b = 0` — both
switching probabilities zero, so the formula degenerates to `0/0`, which is not a prior
(the chain itself never mixes; every prior is then a fixed point of the predict step) — and
the theorems about it carry the positivity that rules this out. Started here, the filter
opens without bias toward either regime (Bagaria ch. 21 §21.3). -/
noncomputable def regimeStationaryPrior (P : Bool → PMF Bool) : Bool → ℝ :=
  fun s ↦ if s then (P false true).toReal / ((P false true).toReal + (P true false).toReal)
          else (P true false).toReal / ((P false true).toReal + (P true false).toReal)

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The stationary prior is a prior: it is nonnegative, at most one, and sums to one. -/
theorem regimeStationaryPrior_isPrior (P : Bool → PMF Bool)
    (hab : 0 < (P false true).toReal + (P true false).toReal) :
    (∀ s, 0 ≤ regimeStationaryPrior P s ∧ regimeStationaryPrior P s ≤ 1) ∧
      ∑ s, regimeStationaryPrior P s = 1 := by
  have ha : 0 ≤ (P true false).toReal := ENNReal.toReal_nonneg
  have hb : 0 ≤ (P false true).toReal := ENNReal.toReal_nonneg
  constructor
  · intro s
    cases s with
    | true =>
        simp only [regimeStationaryPrior]
        split
        · exact ⟨div_nonneg hb hab.le, by rw [div_le_one hab]; linarith⟩
        · exact (‹¬True› True.intro).elim
    | false =>
        simp only [regimeStationaryPrior]
        split
        · exact absurd ‹(false : Bool) = true› (by decide : ¬((false : Bool) = true))
        · exact ⟨div_nonneg ha hab.le, by rw [div_le_one hab]; linarith⟩
  · rw [Fintype.sum_bool]
    change (P false true).toReal / ((P false true).toReal + (P true false).toReal)
        + (P true false).toReal / ((P false true).toReal + (P true false).toReal) = 1
    have hne : (P false true).toReal + (P true false).toReal ≠ 0 := ne_of_gt hab
    field_simp

omit [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] in
/-- The stationary prior is a fixed point of the predict step: predicting a stationary
distribution through the switching law returns it unchanged, so the filter started there
opens without bias toward either regime. -/
theorem regimeStationaryPrior_isFixedPoint (P : Bool → PMF Bool)
    (hab : 0 < (P false true).toReal + (P true false).toReal) :
    filterPredict P (regimeStationaryPrior P) = regimeStationaryPrior P := by
  have h1 : (P false true).toReal + (P false false).toReal = 1 := by
    have h : ∑ a : Bool, (P false) a = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe (P false)
    rw [Fintype.sum_bool] at h
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h]
    norm_num
  have h2 : (P true true).toReal + (P true false).toReal = 1 := by
    have h : ∑ a : Bool, (P true) a = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe (P true)
    rw [Fintype.sum_bool] at h
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h]
    norm_num
  have hne : (P false true).toReal + (P true false).toReal ≠ 0 := ne_of_gt hab
  have hvT : regimeStationaryPrior P true
      = (P false true).toReal / ((P false true).toReal + (P true false).toReal) := by
    simp only [regimeStationaryPrior]
    split
    · rfl
    · exact (‹¬True› True.intro).elim
  have hvF : regimeStationaryPrior P false
      = (P true false).toReal / ((P false true).toReal + (P true false).toReal) := by
    simp only [regimeStationaryPrior]
    split
    · exact absurd ‹(false : Bool) = true› (by decide : ¬((false : Bool) = true))
    · rfl
  funext s
  cases s with
  | true =>
      simp only [filterPredict, Fintype.sum_bool, hvT, hvF]
      field_simp
      rw [h2, mul_one]
  | false =>
      simp only [filterPredict, Fintype.sum_bool, hvT, hvF]
      field_simp
      rw [h1, mul_one]

/-! ### Satisfiability -/

/-- Under full support the evidence is positive: if the prior charges both regimes, both
channels charge every observation, and the transition law charges every move, then the total
cylinder mass of any observation sequence is positive. Satisfiability of the hypotheses
themselves is witnessed by `regimeFilter_uniformInstance` below. -/
theorem regimePosterior_eq_cylinderMass_applies {init : PMF Bool} {P : Bool → PMF Bool}
    {L : Bool → PMF β} (hinit : ∀ s : Bool, init s ≠ 0) (hP : ∀ i j : Bool, P i j ≠ 0)
    (hL : ∀ s : Bool, ∀ b : β, (L s) b ≠ 0) (y : ℕ → β) (n : ℕ) :
    0 < ∑ h : Fin (n + 1) → Bool,
      (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal := by
  have hmass : ∀ h : Fin (n + 1) → Bool,
      (regimeObsPathMeasure init P L (pathCylinder (pairPath h y) n)).toReal
        = regimeObsWeight init P L h y := fun h ↦ regimeObs_cylinder_toReal init P L h y
  have hpos : ∀ h : Fin (n + 1) → Bool, 0 < regimeObsWeight init P L h y := by
    intro h
    rw [regimeObsWeight]
    exact mul_pos
      (mul_pos (ENNReal.toReal_pos_iff.mpr
          ⟨lt_of_le_of_ne zero_le (Ne.symm (hinit _)), Ne.lt_top (PMF.apply_ne_top _ _)⟩)
        (ENNReal.toReal_pos_iff.mpr
          ⟨lt_of_le_of_ne zero_le (Ne.symm (hL _ _)), Ne.lt_top (PMF.apply_ne_top _ _)⟩))
      (Finset.prod_pos fun k _ ↦ mul_pos
        (ENNReal.toReal_pos_iff.mpr
          ⟨lt_of_le_of_ne zero_le (Ne.symm (hP _ _)), Ne.lt_top (PMF.apply_ne_top _ _)⟩)
        (ENNReal.toReal_pos_iff.mpr
          ⟨lt_of_le_of_ne zero_le (Ne.symm (hL _ _)), Ne.lt_top (PMF.apply_ne_top _ _)⟩))
  rw [Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ) ↦ hmass h]
  exact Finset.sum_pos' (fun h (_ : h ∈ Finset.univ) ↦ le_of_lt (hpos h))
    ⟨fun _ ↦ true, by simp, hpos (fun _ ↦ true)⟩

/-- The half masses: the uniform point masses of a two-state law. -/
lemma sum_inv_two_bool : ∑ _b : Bool, ((2 : ℝ≥0∞))⁻¹ = 1 := by
  rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num)
    (by norm_num)]

/-- The equal masses: the uniform point masses of an `N`-state law. -/
lemma sum_card_inv {α : Type*} [Fintype α] [Nonempty α] :
    ∑ _a : α, ((Fintype.card α : ℝ≥0∞))⁻¹ = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.mul_inv_cancel
    (by exact_mod_cast (Fintype.card_pos (α := α)).ne') (ENNReal.natCast_ne_top _)]

/-- The uniform two-state law. -/
noncomputable def halfPMF : PMF Bool := PMF.ofFintype (fun _ ↦ ((2 : ℝ≥0∞))⁻¹) sum_inv_two_bool

/-- The uniform law on a nonempty finite observation space. -/
noncomputable def halfPMFβ (γ : Type*) [Fintype γ] [Nonempty γ] : PMF γ :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card γ : ℝ≥0∞))⁻¹) sum_card_inv

/-- The uniform instance: the uniform prior, the constant uniform transition
(`constTransition`), and the uniform observation channel satisfy every hypothesis on every
observation sequence, so the filter theorems apply to it. -/
theorem regimeFilter_uniformInstance {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Fintype γ] [Nonempty γ] (y : ℕ → γ) (n : ℕ) :
    0 < ∑ h : Fin (n + 1) → Bool,
      (regimeObsPathMeasure halfPMF (constTransition halfPMF)
        (fun _ ↦ halfPMFβ γ) (pathCylinder (pairPath h y) n)).toReal
      ∧ 0 < (constTransition halfPMF false true).toReal
          + (constTransition halfPMF true false).toReal := by
  refine ⟨regimePosterior_eq_cylinderMass_applies (init := halfPMF)
    (P := constTransition halfPMF) (L := fun _ ↦ halfPMFβ γ)
    (fun _ ↦ ENNReal.inv_ne_zero.mpr (by norm_num : ((2 : ℝ≥0∞)) ≠ ∞))
    (fun _ _ ↦ ENNReal.inv_ne_zero.mpr (by norm_num : ((2 : ℝ≥0∞)) ≠ ∞))
    (fun _ _ ↦ ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card γ))) y n, ?_⟩
  simp only [constTransition, halfPMF, PMF.ofFintype_apply, ENNReal.toReal_inv]
  norm_num

end MathFin
