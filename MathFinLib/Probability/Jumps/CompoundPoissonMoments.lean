/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.CompoundPoissonLaw

/-!
# The mean and variance of a compound-Poisson sum, from `L¹` and `L²` claims

The classical collective-risk moments need only the first two moments of the claim size:
for a `Poisson(Λ)` count `N` independent of i.i.d. claims `Xᵢ`,

* `𝔼[∑_{i<N} Xᵢ] = Λ·𝔼[X₀]` when `𝔼|X₀| < ∞` (Wald's identity,
  `IsCompoundPoisson.integral_compoundSum`);
* `Var[∑_{i<N} Xᵢ] = Λ·𝔼[X₀²]` when `𝔼[X₀²] < ∞` (`IsCompoundPoisson.variance_compoundSum`).

Both integrate the count out of the fixed-size sums (the freezing lemma
`integral_comp_prodMk_of_indepFun`): `𝔼[∑_{i<n} Xᵢ] = n𝔼[X₀]` and, by independence of the summands,
`𝔼[(∑_{i<n} Xᵢ)²] = n·Var[X₀] + (n𝔼[X₀])²`, against the Poisson moments `𝔼[N] = Λ` and
`𝔼[N²] = Λ² + Λ`. No exponential moment is assumed: a moment-generating function finite near `0`
(the route through the cumulant generating function, `Insurance/AggregateClaims.lean`) is a special
case. The same moments of the law itself are `integral_id_compoundPoissonMeasure` and
`variance_id_compoundPoissonMeasure`.

## Main results

* `IsCompoundPoisson.integral_compoundSum`: Wald's identity, `𝔼[∑_{i<N} Xᵢ] = Λ𝔼[X₀]`.
* `IsCompoundPoisson.memLp_two_compoundSum`: the compound sum is square-integrable.
* `IsCompoundPoisson.variance_compoundSum`: `Var[∑_{i<N} Xᵢ] = Λ𝔼[X₀²]`.
* `integrable_id_compoundPoissonMeasure`, `memLp_two_id_compoundPoissonMeasure`: the law has a
  first (second) moment when the jump law does.
* `integral_id_compoundPoissonMeasure`, `variance_id_compoundPoissonMeasure`: the mean and variance
  of `compoundPoissonMeasure Λ ν`.

## References

* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], Ch. 9
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. I

## Tags

Wald identity, compound Poisson, aggregate claims, mean and variance, collective risk model,
MSC 60G50, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- `n ↦ n²` is integrable against `Poisson(r)`: it is dominated by `n ↦ 4ⁿ`
(`PoissonPgf.integrable_pow_poissonMeasure`). -/
lemma integrable_natCast_sq_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) :=
  (PoissonPgf.integrable_pow_poissonMeasure r 4).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun n ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
            gcongr
            exact_mod_cast Nat.lt_two_pow_self.le
        _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num)

namespace IsCompoundPoisson

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : Ω → ℕ} {X : ℕ → Ω → ℝ}
  {Λ : ℝ≥0}

/-- The sum of `n` i.i.d. integrable claims has mean `n𝔼[X₀]`. -/
lemma integral_sum_range (h : IsCompoundPoisson μ Λ N X) (hX : Integrable (X 0) μ) (n : ℕ) :
    ∫ ω, ∑ i ∈ Finset.range n, X i ω ∂μ = n * ∫ ω, X 0 ω ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ (h.identDistrib_X i).integrable_iff.2 hX]
  simp [(h.identDistrib_X _).integral_eq]

/-- **Wald's identity for a Poisson count**: for i.i.d. integrable claims independent of a
`Poisson(Λ)` count, `𝔼[∑_{i<N} Xᵢ] = Λ·𝔼[X₀]`. -/
theorem integral_compoundSum (h : IsCompoundPoisson μ Λ N X) (hX : Integrable (X 0) μ) :
    ∫ ω, compoundSum N X ω ∂μ = Λ * ∫ ω, X 0 ω ∂μ := by
  have := h.isProbabilityMeasure
  have hg : Integrable (fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i)
      ((μ.map N).prod (μ.map fun ω i ↦ X i ω)) :=
    (integrable_comp_prodMk_iff_of_indepFun h.indepFun_N_X h.hasLaw_N.aemeasurable
      h.aemeasurable_X measurable_sum_range_prod.aestronglyMeasurable).1
      (integrable_compoundPoisson h.identDistrib_X hX h.hasLaw_N h.indepFun_N_X)
  have hfreeze := integral_comp_prodMk_of_indepFun h.indepFun_N_X h.hasLaw_N.aemeasurable
    h.aemeasurable_X hg
  rw [h.hasLaw_N.map_eq] at hfreeze
  refine hfreeze.trans ?_
  calc _ = ∫ n : ℕ, (n : ℝ) * ∫ ω, X 0 ω ∂μ ∂(poissonMeasure Λ) :=
        integral_congr_ae (ae_of_all _ (h.integral_sum_range hX))
    _ = _ := by rw [integral_mul_const, poissonMeasure_integral_id]

/-- The second moment of the sum of `n` i.i.d. square-integrable claims is
`n·Var[X₀] + (n𝔼[X₀])²`: the variance of the sum is the sum of the variances (independence), and
the second moment is the variance plus the squared mean. -/
lemma integral_sq_sum_range (h : IsCompoundPoisson μ Λ N X) (hX : MemLp (X 0) 2 μ) (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 2 ∂μ
      = n * Var[X 0; μ] + (n * ∫ ω, X 0 ω ∂μ) ^ 2 := by
  have := h.isProbabilityMeasure
  have hL (i : ℕ) : MemLp (X i) 2 μ := (h.identDistrib_X i).memLp_iff.2 hX
  have hS : MemLp (∑ i ∈ Finset.range n, X i) 2 μ := memLp_finsetSum' _ fun i _ ↦ hL i
  have hvar : Var[∑ i ∈ Finset.range n, X i; μ] = n * Var[X 0; μ] := by
    rw [IndepFun.variance_sum (fun i _ ↦ hL i) fun i _ j _ hij ↦ h.iIndepFun_X.indepFun hij]
    simp [(h.identDistrib_X _).variance_eq]
  have h2 := variance_eq_sub hS
  rw [hvar] at h2
  simp only [Finset.sum_apply, Pi.pow_apply] at h2
  rw [h.integral_sum_range (hX.integrable one_le_two) n] at h2
  linarith

/-- The square of the compound sum is integrable when the claims are square-integrable: checked one
count at a time against the product of the laws, the `n`-claim second moment
`n·Var[X₀] + (n𝔼[X₀])²` being integrable under the Poisson law. -/
lemma integrable_sq_compoundSum (h : IsCompoundPoisson μ Λ N X) (hX : MemLp (X 0) 2 μ) :
    Integrable (fun ω ↦ compoundSum N X ω ^ 2) μ := by
  have := h.isProbabilityMeasure
  have hL (i : ℕ) : MemLp (X i) 2 μ := (h.identDistrib_X i).memLp_iff.2 hX
  have hgm (n : ℕ) : Measurable fun y : ℕ → ℝ ↦ (∑ i ∈ Finset.range n, y i) ^ 2 := by fun_prop
  have hint (n : ℕ) : Integrable (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) ^ 2) μ := by
    have := (memLp_finsetSum' (Finset.range n) fun i _ ↦ hL i).integrable_sq
    simpa only [Finset.sum_apply] using this
  have hint' : Integrable (fun n : ℕ ↦ ∫ ω, ‖(∑ i ∈ Finset.range n, X i ω) ^ 2‖ ∂μ)
      (μ.map N) := by
    rw [h.hasLaw_N.map_eq]
    have hnorm (n : ℕ) : ∫ ω, ‖(∑ i ∈ Finset.range n, X i ω) ^ 2‖ ∂μ
        = n * Var[X 0; μ] + (n : ℝ) ^ 2 * (∫ ω, X 0 ω ∂μ) ^ 2 := by
      simp_rw [norm_pow, Real.norm_eq_abs, sq_abs]
      rw [h.integral_sq_sum_range hX n, mul_pow]
    simp_rw [hnorm]
    exact ((PoissonPgf.integrable_natCast_poissonMeasure Λ).mul_const _).add
      ((integrable_natCast_sq_poissonMeasure Λ).mul_const _)
  exact (integrable_comp_prodMk_iff_of_indepFun (g := fun p : ℕ × (ℕ → ℝ) ↦
      (∑ i ∈ Finset.range p.1, p.2 i) ^ 2) h.indepFun_N_X h.hasLaw_N.aemeasurable
      h.aemeasurable_X (measurable_sum_range_prod.pow_const 2).aestronglyMeasurable).2
    (integrable_prod_map_of_countable h.aemeasurable_X hgm hint hint')

/-- **The compound sum is square-integrable** when the claims are. -/
theorem memLp_two_compoundSum (h : IsCompoundPoisson μ Λ N X) (hX : MemLp (X 0) 2 μ) :
    MemLp (compoundSum N X) 2 μ :=
  (memLp_two_iff_integrable_sq
    (measurable_sum_range_prod.comp_aemeasurable
      (h.hasLaw_N.aemeasurable.prodMk h.aemeasurable_X)).aestronglyMeasurable).2
    (h.integrable_sq_compoundSum hX)

/-- **The variance of a compound-Poisson sum**: for i.i.d. square-integrable claims independent of a
`Poisson(Λ)` count, `Var[∑_{i<N} Xᵢ] = Λ·𝔼[X₀²]`. The second moment integrates the count out of
`n·Var[X₀] + (n𝔼[X₀])²`: `Λ·Var[X₀] + (Λ² + Λ)𝔼[X₀]²`, and subtracting the squared mean
`(Λ𝔼[X₀])²` leaves `Λ(Var[X₀] + 𝔼[X₀]²) = Λ𝔼[X₀²]`. -/
theorem variance_compoundSum (h : IsCompoundPoisson μ Λ N X) (hX : MemLp (X 0) 2 μ) :
    Var[compoundSum N X; μ] = Λ * ∫ ω, X 0 ω ^ 2 ∂μ := by
  have := h.isProbabilityMeasure
  have hX1 := hX.integrable one_le_two
  have hg : Integrable (fun p : ℕ × (ℕ → ℝ) ↦ (∑ i ∈ Finset.range p.1, p.2 i) ^ 2)
      ((μ.map N).prod (μ.map fun ω i ↦ X i ω)) :=
    (integrable_comp_prodMk_iff_of_indepFun h.indepFun_N_X h.hasLaw_N.aemeasurable
      h.aemeasurable_X (measurable_sum_range_prod.pow_const 2).aestronglyMeasurable).1
      (h.integrable_sq_compoundSum hX)
  have hfreeze := integral_comp_prodMk_of_indepFun h.indepFun_N_X h.hasLaw_N.aemeasurable
    h.aemeasurable_X hg
  rw [h.hasLaw_N.map_eq] at hfreeze
  have h2 : ∫ ω, compoundSum N X ω ^ 2 ∂μ
      = Λ * Var[X 0; μ] + ((Λ : ℝ) ^ 2 + Λ) * (∫ ω, X 0 ω ∂μ) ^ 2 := by
    refine hfreeze.trans ?_
    calc _ = ∫ n : ℕ, ((n : ℝ) * Var[X 0; μ] + (n : ℝ) ^ 2 * (∫ ω, X 0 ω ∂μ) ^ 2)
          ∂(poissonMeasure Λ) := integral_congr_ae (ae_of_all _ fun n ↦ by
            rw [h.integral_sq_sum_range hX n, mul_pow])
      _ = _ := by
        rw [integral_add ((PoissonPgf.integrable_natCast_poissonMeasure Λ).mul_const _)
          ((integrable_natCast_sq_poissonMeasure Λ).mul_const _), integral_mul_const,
          integral_mul_const, poissonMeasure_integral_id, poissonMeasure_integral_sq]
  have h3 := variance_eq_sub (h.memLp_two_compoundSum hX)
  simp only [Pi.pow_apply] at h3
  rw [h.integral_compoundSum hX1, h2] at h3
  have h4 := variance_eq_sub hX
  simp only [Pi.pow_apply] at h4
  rw [h3]
  linear_combination (Λ : ℝ) * h4

end IsCompoundPoisson

/-- **The compound-Poisson law has a first moment** when the jump law does. -/
lemma integrable_id_compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) : Integrable id (compoundPoissonMeasure Λ ν) := by
  obtain ⟨h, hJ⟩ := isCompoundPoisson_canonical Λ ν
  rw [compoundPoissonMeasure, integrable_map_measure aestronglyMeasurable_id
    measurable_sum_range_prod.aemeasurable]
  exact integrable_compoundPoisson h.identDistrib_X ((hJ 0).integrable hν) h.hasLaw_N
    h.indepFun_N_X

/-- **The compound-Poisson law has a second moment** when the jump law does
(`IsCompoundPoisson.memLp_two_compoundSum`). -/
lemma memLp_two_id_compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) : MemLp id 2 (compoundPoissonMeasure Λ ν) := by
  obtain ⟨h, hJ⟩ := isCompoundPoisson_canonical Λ ν
  rw [compoundPoissonMeasure, memLp_map_measure_iff aestronglyMeasurable_id
    measurable_sum_range_prod.aemeasurable]
  exact h.memLp_two_compoundSum ((hJ 0).memLp hν)

/-- **The mean of the compound-Poisson law**: `∫ y d(compoundPoissonMeasure Λ ν) = Λ∫ x dν` for a
jump law with a first moment. -/
theorem integral_id_compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) :
    ∫ y, y ∂(compoundPoissonMeasure Λ ν) = Λ * ∫ x, x ∂ν := by
  obtain ⟨h, hJ⟩ := isCompoundPoisson_canonical Λ ν
  have hl := h.hasLaw_compoundSum
  rw [(hJ 0).map_eq] at hl
  rw [← hl.integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
  refine (h.integral_compoundSum ((hJ 0).integrable hν)).trans ?_
  exact congrArg _ ((hJ 0).integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id)

/-- **The variance of the compound-Poisson law**: `Var[id; compoundPoissonMeasure Λ ν] = Λ∫ x² dν`
for a square-integrable jump law. -/
theorem variance_id_compoundPoissonMeasure (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    Var[id; compoundPoissonMeasure Λ ν] = Λ * ∫ x, x ^ 2 ∂ν := by
  obtain ⟨h, hJ⟩ := isCompoundPoisson_canonical Λ ν
  have hl := h.hasLaw_compoundSum
  rw [(hJ 0).map_eq] at hl
  rw [← hl.variance_eq]
  refine (h.variance_compoundSum ((hJ 0).memLp hν)).trans ?_
  exact congrArg _ ((hJ 0).integral_comp (f := fun x : ℝ ↦ x ^ 2)
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable)

end MathFinLib
