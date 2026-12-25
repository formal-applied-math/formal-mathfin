/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.AlexandrovTheorem
public import MathFinLib.Risk.AcceptanceSet
public import MathFinLib.Risk.HedgedRisk
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The gradient of a coherent risk measure is its worst-case scenario

On a finite state space a coherent risk measure `ρ` of losses is the largest expected loss over its
representing set of probability vectors (`coherentRisk_isLUB`). A vector which attains `ρ L` is a
worst-case scenario of the loss `L`. The worst-case scenarios of `L` are exactly the subgradients
of `ρ` at `L`. Every loss has one, and `ρ` is differentiable at `L` if and only if there is only
one. The gradient is then this scenario.

A firm holds `w k` units of the line `k`, and `X k i` is the loss of one unit of the line `k` in
the state `i`. The loss of the firm is `w ᵥ* X`. If `q` is a worst-case scenario of it, the expected
loss `(X *ᵥ q) k` of one unit under `q` is the contribution of the line `k`. The contributions times
the sizes add up to the risk of the firm. Where the risk is differentiable in the sizes, the
contributions are its gradient, and this is the Euler allocation. Elsewhere they can depend on the
choice of `q`.

By Alexandrov's theorem this ambiguity is exceptional. At almost every vector of sizes, for Lebesgue
measure, all worst-case scenarios give the same contributions. They are the gradient of the risk in
the sizes, and however the scenarios are chosen at the other sizes, the contributions are
differentiable there. The derivative is the positive semidefinite symmetric operator in the
second-order expansion of the risk. For the sizes of the states themselves (`X = 1`) this says that
almost every loss in `ℝ^ι` has only one worst-case scenario.

Almost every loss is not every loss: where a loss has two worst-case scenarios, `ρ` has a kink. The
statement on the losses also says nothing about the losses which a firm with fewer lines than states
can reach, because these form a null set. The statement on the sizes covers them. Expected shortfall
on a finite state space is piecewise linear, so there the operator is `0` at almost every loss, and
the content is the uniqueness. That the operator is `0` is not proved here.

Losses and sizes are elements of a Euclidean space here, because the gradient and the second-order
expansion are defined through an inner product. Its Lebesgue measure is the one of the product
(`PiLp.volume_preserving_ofLp`).

## Main definitions

* `worstScenarios`: the representing probability vectors which attain `ρ L`.

## Main results

* `IsCoherentRiskMeasure.isSubgradientAt_iff`: the subgradients of `ρ` at `L` are the worst-case
  scenarios of `L`.
* `IsCoherentRiskMeasure.worstScenarios_nonempty`: every loss has a worst-case scenario.
* `IsCoherentRiskMeasure.hasGradientAt_iff`: `ρ` has the gradient `q` at `L` if and only if `q` is
  the only worst-case scenario of `L`.
* `dotProduct_mulVec_of_mem_worstScenarios`: the contributions times the sizes add up to the risk.
* `IsCoherentRiskMeasure.ae_exists_contribution_eq`: at almost every vector of sizes the
  contributions are unique and differentiable.
* `IsCoherentRiskMeasure.ae_exists_worstScenarios_eq`: almost every loss has only one worst-case
  scenario, and every choice of worst-case scenarios is differentiable there.

## References

* [P. Artzner et al., *Coherent measures of risk*][ArtznerDelbaenEberHeath1999]
* [D. Tasche, *Capital allocation to business units and sub-portfolios: the Euler
  principle*][Tasche2008]
* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970]
* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], theorem A.2 (Alexandrov's theorem)

## Tags

coherent risk measure, worst-case scenario, Euler allocation, risk contribution, subgradient,
Alexandrov's theorem, MSC 91G70, MSC 26B25, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set WithLp Matrix
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The **worst-case scenarios** of `ρ` at the loss `L`: the vectors `q` of the representing set of
`ρ` with the expected loss `∑ i, q i * L i = ρ L`. For a coherent `ρ` no vector of the representing
set gives more (`coherentRisk_isLUB`). -/
def worstScenarios (ρ : (ι → ℝ) → ℝ) (L : ι → ℝ) : Set (ι → ℝ) :=
  {q ∈ representingSet ρ | ∑ i, q i * L i = ρ L}

/-- **The contributions add up to the risk.** Let `X k i` be the loss of one unit of the line `k` in
the state `i`, and let `q` be a worst-case scenario of the loss `w ᵥ* X` of a firm with the sizes
`w`. Then the contributions `(X *ᵥ q) k` times the sizes `w k` add up to the risk of the firm. -/
theorem dotProduct_mulVec_of_mem_worstScenarios {ρ : (ι → ℝ) → ℝ} {X : Matrix κ ι ℝ} {w : κ → ℝ}
    {q : ι → ℝ} (hq : q ∈ worstScenarios ρ (w ᵥ* X)) : w ⬝ᵥ X *ᵥ q = ρ (w ᵥ* X) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  exact hq.2

namespace IsCoherentRiskMeasure

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure ι} [IsFiniteMeasure P]
  {ρ : (ι → ℝ) → ℝ}

/-- **The subgradients of a coherent risk measure are its worst-case scenarios**, on a finite state
space. A subgradient `q` at `L` satisfies `∑ i, q i * L i = ρ L` by positive homogeneity, so its
expected losses lie below `ρ`. By monotonicity it is nonnegative and by translation its entries add
up to one. -/
theorem isSubgradientAt_iff (hρ : IsCoherentRiskMeasure P ρ) {q L : EuclideanSpace ℝ ι} :
    IsSubgradientAt (fun K : EuclideanSpace ℝ ι ↦ ρ K) q L ↔ ⇑q ∈ worstScenarios ρ L := by
  have hin (K : EuclideanSpace ℝ ι) : ⟪q, K⟫ = ∑ i, q i * K i := by
    simp [PiLp.inner_apply, mul_comm]
  refine ⟨fun h ↦ ?_, fun ⟨hq, hqL⟩ K ↦ ?_⟩
  · have hL : ⟪q, L⟫ = ρ L := by
      have h0 := h 0
      have h2 := h ((2 : ℝ) • L)
      have h3 : ρ ⇑((2 : ℝ) • L) = 2 * ρ L := hρ.const_mul .of_finite zero_le_two
      have h4 : ρ ⇑(0 : EuclideanSpace ℝ ι) = 0 := hρ.rho_zero
      rw [zero_sub, inner_neg_right] at h0
      rw [inner_sub_right, inner_smul_right] at h2
      simp only [h3, h4] at h0 h2
      linarith
    have hle (K : ι → ℝ) : ∑ i, q i * K i ≤ ρ K := by
      have h1 := h (toLp 2 K)
      rw [inner_sub_right, hL, hin] at h1
      simpa using h1
    have hconst (c : ℝ) : ∑ i, q i * c ≤ c := by
      simpa [hρ.rho_zero] using
        (hle fun i ↦ (0 : ι → ℝ) i + c).trans_eq (hρ.add_const .of_finite c)
    refine ⟨⟨fun i ↦ ?_, le_antisymm ?_ ?_, fun Z hZ ↦ (hle Z).trans hZ⟩, (hin L).symm.trans hL⟩
    · classical
      have h1 := (hle (-Pi.single i 1)).trans (hρ.nonpos_mem (L := -Pi.single i 1) (by simp))
      simpa [Pi.single_apply] using h1
    · simpa using hconst 1
    · simpa using hconst (-1)
  · have h1 := (coherentRisk_isLUB hρ K).1 ⟨q, hq, rfl⟩
    rw [inner_sub_right, hin, hin, hqL]
    simp only at h1 ⊢
    linarith

omit [Fintype ι] in
private theorem convexOn_euclideanSpace [Finite ι] (hρ : IsCoherentRiskMeasure P ρ) :
    ConvexOn ℝ univ fun K : EuclideanSpace ℝ ι ↦ ρ K :=
  hρ.convexOn_univ.comp_linearMap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- **Every loss has a worst-case scenario**: on a finite state space the supremum in the
representation of a coherent risk measure is attained. -/
theorem worstScenarios_nonempty (hρ : IsCoherentRiskMeasure P ρ) (L : ι → ℝ) :
    (worstScenarios ρ L).Nonempty := by
  obtain ⟨q₀, hq₀⟩ := (coherentRisk_isLUB hρ L).nonempty.of_image
  obtain ⟨⟨q, hq, hqL⟩, -⟩ := isGreatest_hedgedRisk (G := ⊥) hρ
    ⟨q₀, hq₀, hq₀.1, hq₀.2.1, by simp⟩ L
  exact ⟨q, hq.1, by simpa using hqL⟩

/-- **A coherent risk measure on a finite state space is differentiable exactly where the worst-case
scenario is unique**, and its gradient is this scenario. -/
theorem hasGradientAt_iff (hρ : IsCoherentRiskMeasure P ρ) {q L : EuclideanSpace ℝ ι} :
    HasGradientAt (fun K : EuclideanSpace ℝ ι ↦ ρ K) q L ↔ worstScenarios ρ L = {⇑q} := by
  rw [hρ.convexOn_euclideanSpace.hasGradientAt_iff_forall_isSubgradientAt_iff, Set.ext_iff]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · simpa [hρ.isSubgradientAt_iff, ← (ofLp_injective 2).eq_iff] using h (toLp 2 r)
  · rw [hρ.isSubgradientAt_iff, h, mem_singleton_iff, (ofLp_injective 2).eq_iff]

/-- The contributions `X *ᵥ q` under a worst-case scenario `q` of the loss `w ᵥ* X` are a
subgradient at `w` of the risk as a function of the sizes. -/
theorem isSubgradientAt_mulVec (hρ : IsCoherentRiskMeasure P ρ) {X : Matrix κ ι ℝ}
    {w : EuclideanSpace ℝ κ} {q : ι → ℝ} (hq : q ∈ worstScenarios ρ (w ᵥ* X)) :
    IsSubgradientAt (fun v : EuclideanSpace ℝ κ ↦ ρ (v ᵥ* X)) (toLp 2 (X *ᵥ q)) w := fun v ↦ by
  have hin (v : EuclideanSpace ℝ κ) :
      ⟪(toLp 2 (X *ᵥ q) : EuclideanSpace ℝ κ), v⟫ = ∑ i, q i * (v ᵥ* X) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_mulVec, dotProduct_comm]
    rfl
  have h1 := (coherentRisk_isLUB hρ (v ᵥ* X)).1 ⟨q, hq.1, rfl⟩
  rw [inner_sub_right, hin, hin, hq.2]
  simp only at h1 ⊢
  linarith

/-- **At almost every vector of sizes the risk contributions are unique and differentiable.** Let
`ρ` be a coherent risk measure on a finite state space and `X k i` the loss of one unit of the line
`k` in the state `i`. For almost every vector `w` of sizes, for Lebesgue measure, there are
contributions `c` and a positive semidefinite symmetric operator `A` with these properties:
* the risk has at `w` the second-order expansion with the slope `c`, which is then its gradient, and
  the operator `A`;
* every worst-case scenario `q` of the loss `w ᵥ* X` gives the contributions `X *ᵥ q = c`;
* if `s v` is a worst-case scenario of `v ᵥ* X` for every `v`, then the contributions `X *ᵥ s v`
  have the derivative `A` at `v = w`. -/
theorem ae_exists_contribution_eq (hρ : IsCoherentRiskMeasure P ρ) (X : Matrix κ ι ℝ) :
    ∀ᵐ w : EuclideanSpace ℝ κ, ∃ (c : EuclideanSpace ℝ κ)
      (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ), A.IsPositive ∧
      HasSecondOrderExpansionAt (fun v : EuclideanSpace ℝ κ ↦ ρ (v ᵥ* X)) c A w ∧
      (∀ q ∈ worstScenarios ρ (w ᵥ* X), X *ᵥ q = c) ∧
      ∀ s : EuclideanSpace ℝ κ → ι → ℝ,
        (∀ v : EuclideanSpace ℝ κ, s v ∈ worstScenarios ρ (v ᵥ* X)) →
        HasFDerivAt (fun v ↦ (toLp 2 (X *ᵥ s v) : EuclideanSpace ℝ κ)) A w := by
  have hconv : ConvexOn ℝ univ fun v : EuclideanSpace ℝ κ ↦ ρ (v ᵥ* X) :=
    hρ.convexOn_univ.comp_linearMap
      (X.vecMulLinear ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap)
  filter_upwards [hconv.ae_exists_hasFDerivAt_subgradient (μ := volume) isOpen_univ] with w hw
  obtain ⟨c, A, hA, hexp, hder⟩ := hw (mem_univ w)
  exact ⟨c, A, hA, hexp, fun q hq ↦ congrArg ofLp
      ((hρ.isSubgradientAt_mulVec hq).eq_of_hasGradientAt hexp.hasGradientAt),
    fun s hs ↦ hder _ fun v _ z _ ↦ hρ.isSubgradientAt_mulVec (hs v) z⟩

/-- **Almost every loss has only one worst-case scenario.** Let `ρ` be a coherent risk measure on a
finite state space `ι`. For almost every loss `L`, for Lebesgue measure on `ℝ^ι`, there are `q` and
a positive semidefinite symmetric operator `A` such that `ρ` has at `L` the second-order expansion
with the slope `q` and the operator `A`, `q` is the only worst-case scenario of `L`, and every
choice of worst-case scenarios as a function of the loss has the derivative `A` at `L`. This is the
case `X = 1` of `ae_exists_contribution_eq`. -/
theorem ae_exists_worstScenarios_eq (hρ : IsCoherentRiskMeasure P ρ) :
    ∀ᵐ L : EuclideanSpace ℝ ι, ∃ (q : EuclideanSpace ℝ ι)
      (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), A.IsPositive ∧
      HasSecondOrderExpansionAt (fun K : EuclideanSpace ℝ ι ↦ ρ K) q A L ∧
      worstScenarios ρ L = {⇑q} ∧
      ∀ s : EuclideanSpace ℝ ι → ι → ℝ,
        (∀ K : EuclideanSpace ℝ ι, s K ∈ worstScenarios ρ K) →
        HasFDerivAt (fun K ↦ (toLp 2 (s K) : EuclideanSpace ℝ ι)) A L := by
  classical
  filter_upwards [hρ.ae_exists_contribution_eq (1 : Matrix ι ι ℝ)] with L ⟨q, A, hA, hexp, hq, hs⟩
  simp only [vecMul_one, one_mulVec] at hexp hq hs
  exact ⟨q, A, hA, hexp, (hρ.worstScenarios_nonempty L).subset_singleton_iff.1 hq, hs⟩

end IsCoherentRiskMeasure

end MathFinLib
