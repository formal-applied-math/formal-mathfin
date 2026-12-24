/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Duality.ConvexSeparation
public import MathFinLib.Pricing.SuperhedgingDuality
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Pricing vectors and terminal wealth of a gains subspace

A finite-state trading model can be specified by its subspace of attainable zero-cost gains.
Pricing probabilities annihilate this subspace. At a fixed initial capital, attainable terminal
wealth is the translation of the gains subspace by the initial cash position.

## Main definitions

* `pricingProbVectorsForGains`: the probability vectors under which every gain has mean zero.
* `wealthsFromGains`: the attainable terminal wealths from a given initial capital.

## Main results

* `pricingProbVectorsForGains_span_range`: for a matrix of spanning gains, the pricing
  probabilities are its martingale probability vectors.
* `mem_sup_span_one_iff`: cash plus a gain is an element of `G ⊔ ℝ·1`.
* `isCompact_wealthsFromGains_inter_Ici`: with a strictly positive pricing probability, the
  attainable wealths above any payoff form a compact set.
* `exists_pos_mem_pricingProbVectorsForGains`: a gains subspace with no nonzero
  nonnegative payoff has a strictly positive pricing probability.
* `real_singleton_mem_pricingProbVectorsForGains_iff`: singleton masses and zero gain integrals.
* `sum_mul_eq_capital_of_mem_wealthsFromGains`: every pricing probability values an attainable
  wealth at its initial capital.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.1–§1.3.

## Tags

attainable gains, budget set, martingale probability vector, MSC 91G10, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped Matrix

variable {Ω ι : Type*}

/-- Nonnegative weights summing to one and pricing every gain in `G` at zero. -/
def pricingProbVectorsForGains [Fintype Ω] (G : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ) :=
  {q | (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧ ∀ g ∈ G, ∑ ω, q ω * g ω = 0}

/-- The terminal wealths attainable by adding a zero-cost gain to the initial capital. -/
def wealthsFromGains (G : Submodule ℝ (Ω → ℝ)) (w : ℝ) : Set (Ω → ℝ) :=
  {X | X - (fun _ ↦ w) ∈ G}

theorem mem_wealthsFromGains_iff {G : Submodule ℝ (Ω → ℝ)} {w : ℝ} {X : Ω → ℝ} :
    X ∈ wealthsFromGains G w ↔ ∃ g ∈ G, X = fun ω ↦ w + g ω := by
  change X - (fun _ ↦ w) ∈ G ↔ _
  constructor
  · intro h
    refine ⟨_, h, funext fun ω ↦ ?_⟩
    change X ω = w + (X ω - w)
    ring
  · rintro ⟨g, hg, rfl⟩
    convert hg using 1
    ext ω
    exact add_sub_cancel_left w (g ω)

/-- Holding only cash is feasible at any initial capital. -/
theorem const_mem_wealthsFromGains (G : Submodule ℝ (Ω → ℝ)) (w : ℝ) :
    (fun _ ↦ w) ∈ wealthsFromGains G w := by
  change (fun _ ↦ w) - (fun _ ↦ w) ∈ G
  rw [sub_self]
  exact G.zero_mem

/-- From zero capital the attainable wealths are the gains. -/
@[simp]
theorem mem_wealthsFromGains_zero {G : Submodule ℝ (Ω → ℝ)} {X : Ω → ℝ} :
    X ∈ wealthsFromGains G 0 ↔ X ∈ G := by
  change X - (0 : Ω → ℝ) ∈ G ↔ _
  rw [sub_zero]

/-- The difference of two wealths attainable from the same capital is a gain. -/
theorem sub_mem_of_mem_wealthsFromGains {G : Submodule ℝ (Ω → ℝ)} {w : ℝ} {X Y : Ω → ℝ}
    (hX : X ∈ wealthsFromGains G w) (hY : Y ∈ wealthsFromGains G w) : Y - X ∈ G := by
  simpa only [sub_sub_sub_cancel_right] using G.sub_mem hY hX

/-- Adding a multiple of a gain to an attainable wealth keeps its capital. -/
theorem add_smul_mem_wealthsFromGains {G : Submodule ℝ (Ω → ℝ)} {w : ℝ} {X g : Ω → ℝ}
    (hX : X ∈ wealthsFromGains G w) (hg : g ∈ G) (t : ℝ) :
    X + t • g ∈ wealthsFromGains G w := by
  change (X + t • g) - (fun _ ↦ w) ∈ G
  rw [add_sub_right_comm]
  exact G.add_mem hX (G.smul_mem t hg)

/-- The wealths attainable from a given capital form a convex set. -/
theorem convex_wealthsFromGains (G : Submodule ℝ (Ω → ℝ)) (w : ℝ) :
    Convex ℝ (wealthsFromGains G w) := by
  convert G.convex.translate_preimage_right (-fun _ : Ω ↦ w) using 1
  ext X
  rw [Set.mem_preimage, neg_add_eq_sub]
  rfl

/-- The terminal wealths of the strategies financed by a capital `c` and gains in `G` are the
elements of `G ⊔ ℝ·1`. -/
theorem mem_sup_span_one_iff (G : Submodule ℝ (Ω → ℝ)) (w : Ω → ℝ) :
    w ∈ G ⊔ ℝ ∙ (1 : Ω → ℝ) ↔ ∃ c : ℝ, ∃ h ∈ G, w = fun ω ↦ c + h ω := by
  constructor
  · intro hw
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨a, y, hy, by funext ω; simp [add_comm]⟩
  · rintro ⟨c, h, hh, rfl⟩
    refine Submodule.mem_sup.2 ⟨h, hh, c • 1, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), ?_⟩
    funext ω
    simp [add_comm]

variable [Fintype Ω]

/-- A gains subspace with no nonzero nonnegative payoff admits a strictly positive pricing
probability. The standard simplex separates from the subspace and the positive separator
is normalized to have total mass one. -/
theorem exists_pos_mem_pricingProbVectorsForGains [Nonempty Ω] {G : Submodule ℝ (Ω → ℝ)}
    (hNA : ∀ g ∈ G, 0 ≤ g → g = 0) :
    ∃ q ∈ pricingProbVectorsForGains G, ∀ ω, 0 < q ω := by
  have hdisj (g : Ω → ℝ) (hge : ∀ ω, 0 ≤ g ω) (hsum : ∑ ω, g ω = 1) : g ∉ G := by
    intro hg
    simp [hNA g hg hge] at hsum
  obtain ⟨a, ha, hzero⟩ := exists_pos_dual_of_disjoint_stdSimplex G hdisj
  have hnorm := Finset.sum_pos (s := Finset.univ) (fun ω _ ↦ ha ω) Finset.univ_nonempty
  have hpos (ω : Ω) : 0 < a ω / (∑ ν, a ν) := div_pos (ha ω) hnorm
  refine ⟨_, ⟨fun ω ↦ (hpos ω).le, by rw [← Finset.sum_div, div_self hnorm.ne'], ?_⟩, hpos⟩
  intro g hg
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, hzero g hg, zero_div]

/-- On a finite space, singleton masses price the gains exactly when their integrals vanish. -/
theorem real_singleton_mem_pricingProbVectorsForGains_iff {mΩ : MeasurableSpace Ω}
    [MeasurableSingletonClass Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : Submodule ℝ (Ω → ℝ)} :
    (fun ω ↦ Q.real {ω}) ∈ pricingProbVectorsForGains G ↔
      ∀ k ∈ G, (∫ ω, k ω ∂Q) = 0 := by
  constructor
  · intro h k hk
    simpa only [integral_fintype (μ := Q) (f := k) Integrable.of_finite, smul_eq_mul]
      using h.2.2 k hk
  · intro h
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, (sum_measureReal_singleton Finset.univ).trans (by simp),
      fun k hk ↦ ?_⟩
    simpa only [integral_fintype (μ := Q) (f := k) Integrable.of_finite, smul_eq_mul] using h k hk

/-- Zero price for each row is equivalent to zero price for every gain in the row span. -/
theorem pricingProbVectorsForGains_span_range (z : Matrix ι Ω ℝ) :
    pricingProbVectorsForGains (Submodule.span ℝ (Set.range z.row)) = martingaleProbVectors z := by
  ext q
  have hspan : Submodule.span ℝ (Set.range z.row) ≤ LinearMap.ker (dotProductBilin ℝ ℝ q) ↔
      ∀ i, q ⬝ᵥ z i = 0 := by
    rw [Submodule.span_le, Set.range_subset_iff]
    rfl
  change (_ ∧ _ ∧ Submodule.span ℝ (Set.range z.row) ≤ LinearMap.ker (dotProductBilin ℝ ℝ q)) ↔
    (_ ∧ _ ∧ ∀ i, q ⬝ᵥ z i = 0)
  rw [hspan]

/-- Every pricing probability values a wealth attainable at capital `w` at exactly `w`. -/
theorem sum_mul_eq_capital_of_mem_wealthsFromGains {G : Submodule ℝ (Ω → ℝ)}
    {q X : Ω → ℝ} {w : ℝ} (hq : q ∈ pricingProbVectorsForGains G)
    (hX : X ∈ wealthsFromGains G w) :
    ∑ ω, q ω * X ω = w := by
  have h := hq.2.2 _ hX
  simpa only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hq.2.1, one_mul, sub_eq_zero] using h

/-- A strictly positive pricing probability turns a lower bound on attainable wealth into a
compact set: the surplus over `L` in state `ω` is at most `(w - ∑ ν, q ν * L ν) / q ω`. -/
theorem isCompact_wealthsFromGains_inter_Ici {G : Submodule ℝ (Ω → ℝ)} {q : Ω → ℝ}
    (hq : q ∈ pricingProbVectorsForGains G) (hqpos : ∀ ω, 0 < q ω) (w : ℝ) (L : Ω → ℝ) :
    IsCompact (wealthsFromGains G w ∩ Set.Ici L) := by
  refine (isCompact_Icc (a := L)
      (b := fun ω ↦ L ω + (w - ∑ ν, q ν * L ν) / q ω)).of_isClosed_subset
    ((G.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)).inter
      isClosed_Ici) fun X hX ↦ ⟨hX.2, fun ω ↦ ?_⟩
  have hsum : ∑ ν, q ν * (X ν - L ν) = w - ∑ ν, q ν * L ν := by
    simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_eq_capital_of_mem_wealthsFromGains hq hX.1]
  rw [← sub_le_iff_le_add', le_div_iff₀ (hqpos ω), mul_comm, ← hsum]
  exact Finset.single_le_sum (f := fun ν ↦ q ν * (X ν - L ν))
    (fun ν _ ↦ mul_nonneg (hq.1 ν) (sub_nonneg.2 (hX.2 ν))) (Finset.mem_univ ω)

end MathFinLib
