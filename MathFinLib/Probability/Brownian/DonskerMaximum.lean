/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Donsker
public import MathFinLib.Probability.Brownian.ReflectionPrinciple
import BrownianMotion.Gaussian.BrownianMotion

/-!
# The limit law of the maximum of a random walk

Let `S k` be the partial sums of `n` independent steps with mean `0` and variance `1`. By Donsker's
invariance principle the walk divided by `√n` is close in law to a Brownian motion `B` on `[0, 1]`,
and by the reflection principle the maximum of `B` over `[0, 1]` is at least `a > 0` with
probability `2 P(B 1 ≥ a)`. So

  `P(S k ≥ a √n for some k ≤ n) → 2 P(N ≥ a)`

with a standard normal variable `N`. As in the invariance principle, the law of the steps may
change with `n` and from step to step, if their squares are uniformly integrable.

## Main results

* `tendsto_measure_exists_le_sum`: the limit law of the maximum of the walk.

## References

* [M. D. Donsker, *An invariance principle for certain probability limit theorems*][Donsker1951]
* [P. Billingsley, *Convergence of Probability Measures*][Billingsley1999]
* [R. Durrett, *Probability: Theory and Examples*][Durrett2019], Example 8.1.6

## Tags

random walk, maximum, reflection principle, Donsker's theorem, invariance principle, MSC 60F05,
MSC 60F17, MSC 60G50, MSC 60J65
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MathFinLib

/-- **The limit law of the maximum of a random walk.** For each `n` let `ξ n 0, …, ξ n (n - 1)` be
independent steps, measurable up to null sets, with mean `0` and variance `1`, on a probability
space which may change with `n`, and let their squares be uniformly integrable. Then for each level
`a > 0` the probability that one of the partial sums of at most `n` steps is at least `a √n`
converges to `2 P(N ≥ a)` with a standard normal variable `N`. -/
theorem tendsto_measure_exists_le_sum {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {ξ : ∀ n, ℕ → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (fun k : Fin n ↦ ξ n k) (P n))
    (hX : ∀ n, ∀ k < n, AEMeasurable (ξ n k) (P n)) (h0 : ∀ n, ∀ k < n, (P n)[ξ n k] = 0)
    (h1 : ∀ n, ∀ k < n, Var[ξ n k; P n] = 1)
    (hui : ∀ ε > 0, ∃ C : ℝ, ∀ n, ∀ k < n, ∫ ω in {ω | C < |ξ n k ω|}, ξ n k ω ^ 2 ∂P n ≤ ε)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ P n {ω | ∃ k ≤ n, a * √n ≤ ∑ j ∈ Finset.range k, ξ n j ω}) atTop
      (𝓝 (2 * gaussianReal 0 1 (Set.Ici a))) := by
  have hB := isBrownianReal_brownian
  let W : (ℝ≥0 → ℝ) → C(ℝ≥0, ℝ) := fun ω ↦ ⟨(brownian · ω), continuous_brownian ω⟩
  have h3 := tendstoInDistribution_interpolatedWalk_unitInterval (W := W) (P' := gaussianLimit)
    hB.toIsPreBrownianReal hindep hX h0 h1 hui
  -- times in `[0, 1]`
  have h4 (p : ℝ≥0 → Prop) : (∃ t ∈ (Set.univ : Set unitInterval), p (unitInterval.toNNReal t))
      ↔ ∃ s : ℝ≥0, s ≤ 1 ∧ p s :=
    ⟨fun ⟨t, _, h⟩ ↦ ⟨_, t.2.2, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨⟨s, s.2, hs⟩, Set.mem_univ _, h⟩⟩
  have h5 : gaussianLimit {ω | ∃ s : ℝ≥0, s ≤ 1 ∧ a ≤ brownian s ω}
      = 2 * gaussianReal 0 1 (Set.Ici a) := by
    rw [hB.reflection_principle ha, ← (hB.hasLaw_eval 1).map_eq,
      Measure.map_apply (measurable_brownian 1) measurableSet_Ici]
    rfl
  have h5' : gaussianLimit {ω | ∃ t ∈ (Set.univ : Set unitInterval),
      a ≤ brownian (unitInterval.toNNReal t) ω} = 2 * gaussianReal 0 1 (Set.Ici a) := by
    simp_rw [← h5, fun ω ↦ h4 fun s ↦ a ≤ brownian s ω]
  have h6 := tendsto_measure_exists_ge h3 isCompact_univ (a := a) (h5'.trans_le ?_)
  · refine (h5' ▸ h6).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
    congr 1
    ext ω
    refine (h4 fun s ↦ a ≤ interpolatedWalk n (fun k ↦ (√n)⁻¹ * ξ n k ω) s).trans ?_
    have h7 := exists_le_interpolatedWalk_iff hn' (fun k ↦ (√n)⁻¹ * ξ n k ω) n a
    rw [div_self hn'] at h7
    refine h7.trans (exists_congr fun k ↦ and_congr_right fun _ ↦ ?_)
    rw [← Finset.mul_sum, le_inv_mul_iff₀ hs, mul_comm]
  · rw [← h5, hB.reflection_principle ha, ← hB.reflection_principle_lt ha]
    exact measure_mono fun ω hω ↦ (h4 fun s ↦ a < brownian s ω).2 hω

end MathFinLib
