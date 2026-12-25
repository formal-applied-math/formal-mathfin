/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.IdentDistribSum
public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Jumps.PoissonPgf

/-!
# The compound sum `∑_{i<N} Xᵢ`

The aggregate loss of a compound model is the sum of the first `N` summands, `N` a random count:
`compoundSum N X ω = ∑_{i<N ω} X i ω`. The collective risk model, the jump part of a
jump-diffusion and the aggregate claims of the Cramér–Lundberg process all read it as the same
object. This file holds the definition and the facts about it that need nothing but the sum
itself, or at most the law of the count:

* it is measurable as a function of the count and the summands (`measurable_sum_range_prod`, for
  functions of marks `measurable_sum_range_marks`, and `measurable_compoundSum`);
* lattice summands have a lattice sum (`ae_lattice_compoundSum`);
* for a Poisson count independent of identically distributed integrable summands the sum is
  integrable (`integrable_compoundPoisson`, Wald's bound: each `n`-term sum has
  `𝔼|∑_{i<n} Xᵢ| ≤ n𝔼|X₀|` by `integral_abs_sum_le_of_identDistrib`, the count is integrated out
  with the freezing lemma for a countable variable, and the domination `n𝔼|X₀|` is integrable
  under the Poisson law).

The model the sum is taken in, a `Poisson(Λ)` count independent of i.i.d. summands, is one
structure (`IsCompoundPoisson`) that the compound-Poisson laws, moments and moment-generating
functions read; `JumpDiffusionHyp` carries it as a part (`JumpDiffusionHyp.isCompoundPoisson`).

The moment generating function of the sum is in `Probability/Jumps/CompoundPoissonMGF.lean`,
its risk in `Risk/CompoundPoissonCVaR.lean`.

## Main definitions

* `compoundSum N X`: the compound sum `ω ↦ ∑_{i<N ω} X i ω`.
* `IsCompoundPoisson μ Λ N X`: the compound-Poisson random sum, a `Poisson(Λ)` count independent of
  i.i.d. summands.

## Main results

* `integrable_compoundPoisson`: the compound sum of a Poisson count is integrable.
* `ae_lattice_compoundSum`: lattice summands have a lattice compound sum.

## References

* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], Ch. 9

## Tags

compound sum, random sum, compound Poisson, aggregate loss, Wald bound, collective risk model,
MSC 60G50, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The **compound sum** `∑_{i < N ω} X i ω` of the claims `X i` up to the random count `N`: the
aggregate loss of a compound-Poisson (or any compound) model. -/
def compoundSum {Ω : Type*} (N : Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (N ω), X i ω

/-- The compound sum at `ω` is the sum of the first `N ω` summands. -/
theorem compoundSum_apply {Ω : Type*} (N : Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    compoundSum N X ω = ∑ i ∈ Finset.range (N ω), X i ω := rfl

/-- The sum of a function of the first `n` marks is measurable in the count `n` and the marks
together: the count takes countably many values. -/
lemma measurable_sum_range_marks {α E : Type*} [MeasurableSpace α] [AddCommMonoid E]
    [MeasurableSpace E] [MeasurableAdd₂ E] {g : α → E} (hg : Measurable g) :
    Measurable fun p : ℕ × (ℕ → α) ↦ ∑ i ∈ Finset.range p.1, g (p.2 i) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  change Measurable fun y : ℕ → α ↦ ∑ i ∈ Finset.range n, g (y i)
  exact Finset.measurable_fun_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)

/-- The sum of the first `n` summands is measurable as a function of the count `n` and the
summands. -/
lemma measurable_sum_range_prod :
    Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i :=
  measurable_sum_range_marks measurable_id

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : Ω → ℕ} {X : ℕ → Ω → ℝ}

/-- The compound sum of measurable summands up to a measurable count is measurable. -/
lemma measurable_compoundSum (hN : Measurable N) (hX : ∀ i, Measurable (X i)) :
    Measurable (compoundSum N X) :=
  measurable_sum_range_prod.comp (hN.prodMk (Measurable.of_eval hX))

/-- **The compound-Poisson random sum model**: a `Poisson(Λ)` count `N` independent of the whole
sequence of summands `Xᵢ`, which are independent and identically distributed. Then `∑_{i<N} Xᵢ` is a
compound-Poisson variable (`IsCompoundPoisson.hasLaw_compoundSum` in
`Probability/Jumps/CompoundPoissonLaw.lean`). -/
structure IsCompoundPoisson (μ : Measure Ω) (Λ : ℝ≥0) (N : Ω → ℕ) (X : ℕ → Ω → ℝ) : Prop where
  hasLaw_N : HasLaw N (poissonMeasure Λ) μ
  iIndepFun_X : iIndepFun X μ
  identDistrib_X : ∀ i, IdentDistrib (X i) (X 0) μ μ
  indepFun_N_X : IndepFun N (fun ω i ↦ X i ω) μ

namespace IsCompoundPoisson

variable {Λ : ℝ≥0}

/-- The summands are jointly a.e.-measurable. -/
lemma aemeasurable_X (h : IsCompoundPoisson μ Λ N X) : AEMeasurable (fun ω i ↦ X i ω) μ :=
  .of_eval fun i ↦ (h.identDistrib_X i).aemeasurable_fst

/-- The model lives on a probability space. -/
lemma isProbabilityMeasure (h : IsCompoundPoisson μ Λ N X) : IsProbabilityMeasure μ :=
  h.iIndepFun_X.isProbabilityMeasure

end IsCompoundPoisson

/-- **Lattice summands have a lattice compound sum**: if every summand `Xᵢ` lies in `hℤ` almost
surely, so does `∑_{i<N} Xᵢ`. -/
theorem ae_lattice_compoundSum {h : ℝ} (hlat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℤ, X i ω = k * h) :
    ∀ᵐ ω ∂μ, ∃ n : ℤ, compoundSum N X ω = n * h := by
  filter_upwards [ae_all_iff.2 hlat] with ω hω
  have (m : ℕ) : ∃ n : ℤ, ∑ i ∈ Finset.range m, X i ω = n * h := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := hω m
      exact ⟨n + k, by rw [Finset.sum_range_succ, hn, hk]; push_cast; ring⟩
  exact this (N ω)

/-- **The compound-Poisson aggregate loss is integrable** (Wald-type bound). For a claim count
`N ∼ Poisson(Λ)` independent of identically distributed integrable claims, `∑_{i<N} Xᵢ` is
integrable. No independence between the claims is assumed. -/
theorem integrable_compoundPoisson [IsProbabilityMeasure μ] {Λ : ℝ≥0}
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hX : Integrable (X 0) μ)
    (hN : HasLaw N (poissonMeasure Λ) μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ) :
    Integrable (compoundSum N X) μ := by
  have hgm (n : ℕ) : Measurable fun x : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, x i := by fun_prop
  have hY : AEMeasurable (fun ω i ↦ X i ω) μ := .of_eval fun i ↦ (hident i).aemeasurable_fst
  have hS (n : ℕ) : Integrable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ :=
    integrable_finsetSum _ fun i _ ↦ (hident i).integrable_iff.mpr hX
  refine (integrable_comp_prodMk_iff_of_indepFun (g := fun p ↦ ∑ i ∈ Finset.range p.1, p.2 i)
    hNX hN.aemeasurable hY
    (measurable_from_prod_countable_right hgm).aestronglyMeasurable).mpr
    (integrable_prod_map_of_countable hY hgm hS ?_)
  rw [hN.map_eq]
  refine ((PoissonPgf.integrable_natCast_poissonMeasure Λ).mul_const
    (∫ ω, |X 0 ω| ∂μ)).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun n ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]
  have hW := integral_abs_sum_le_of_identDistrib (s := Finset.range n) (fun i _ ↦ hident i) hX
  rwa [Finset.card_range] at hW

end MathFinLib
