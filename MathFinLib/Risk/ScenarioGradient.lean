/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.AlexandrovTheorem
public import MathFinLib.Risk.AcceptanceSet
public import MathFinLib.Risk.ExpectedShortfall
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
on a finite state space is piecewise linear, so there the operator is `0` at almost every vector of
sizes (`ae_exists_contribution_eq_expectedShortfall`): the contributions are unique there and their
derivative in the sizes vanishes. The same holds for every coherent risk measure whose worst-case
scenarios can be chosen in a finite set.

Losses and sizes are elements of a Euclidean space here, because the gradient and the second-order
expansion are defined through an inner product. Its Lebesgue measure is the one of the product
(`PiLp.volume_preserving_ofLp`).

## Main definitions

* `worstScenarios`: the representing probability vectors which attain `ρ L`.

## Main results

* `eq_zero_of_hasFDerivAt_of_finite_range`: a function with finitely many values has derivative `0`
  wherever it is differentiable.
* `IsConvexRiskMeasure.isSubgradientAt_iff`: the subgradients of a convex risk measure are the
  maximisers in its penalty representation.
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
* `IsCoherentRiskMeasure.ae_exists_contribution_eq_of_finite`: with worst-case scenarios in a finite
  set, the derivative of the contributions is `0` at almost every vector of sizes.
* `ae_exists_contribution_eq_expectedShortfall`: so it is for expected shortfall.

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

namespace IsConvexRiskMeasure

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure ι} [IsFiniteMeasure P]
  {ρ : (ι → ℝ) → ℝ}

/-- **The subgradients of a convex risk measure are the maximisers in its penalty
representation**, on a finite state space. A vector `q` is a subgradient of `ρ` at `L` exactly when
it is a probability vector and `L` attains the penalty `sup_K (∑ i, q i * K i − ρ K)` of `q`. Then
`ρ L = ∑ i, q i * L i − α(q)` with `α(q)` this supremum: monotonicity makes a subgradient
nonnegative, and translation makes its entries add up to one. -/
theorem isSubgradientAt_iff (hρ : IsConvexRiskMeasure P ρ) {q L : EuclideanSpace ℝ ι} :
    IsSubgradientAt (fun K : EuclideanSpace ℝ ι ↦ ρ K) q L ↔
      ⇑q ∈ stdSimplex ℝ ι ∧ ∀ K : ι → ℝ, ∑ i, q i * K i - ρ K ≤ ∑ i, q i * L i - ρ L := by
  have hin (K : EuclideanSpace ℝ ι) : ⟪q, K⟫ = ∑ i, q i * K i := by
    simp [PiLp.inner_apply, mul_comm]
  refine ⟨fun h ↦ ?_, fun h K ↦ ?_⟩
  · have hmax (K : ι → ℝ) : ∑ i, q i * K i - ρ K ≤ ∑ i, q i * L i - ρ L := by
      have h1 := h (toLp 2 K)
      rw [inner_sub_right, hin, hin] at h1
      simp only at h1
      linarith
    refine ⟨⟨fun i ↦ ?_, ?_⟩, hmax⟩
    · classical
      have hle : ρ (fun j ↦ L j - Pi.single (M := fun _ ↦ ℝ) i 1 j) ≤ ρ L :=
        hρ.mono .of_finite .of_finite <| ae_of_all _ fun j ↦ by
          simp only [Pi.single_apply]
          split <;> linarith
      have h1 := hmax fun j ↦ L j - Pi.single (M := fun _ ↦ ℝ) i 1 j
      have h2 : ∑ j, q j * (L j - Pi.single (M := fun _ ↦ ℝ) i 1 j)
          = (∑ j, q j * L j) - q i := by
        simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
      rw [h2] at h1
      linarith
    · have hconst (c : ℝ) : (∑ i, q i) * c ≤ c := by
        have h1 := hmax fun i ↦ L i + c
        have h2 : ρ (fun i ↦ L i + c) = ρ L + c := hρ.add_const .of_finite c
        simp only [h2, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h1
        linarith
      exact le_antisymm (by simpa using hconst 1) (by simpa using hconst (-1))
  · rw [inner_sub_right, hin, hin]
    have h1 := h.2 K
    simp only
    linarith

end IsConvexRiskMeasure

/-- A function with finitely many values has derivative `0` wherever it is differentiable. -/
theorem eq_zero_of_hasFDerivAt_of_finite_range {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {A : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f A x) (hfin : (range f).Finite) : A = 0 := by
  have hcl : IsClosed (range f \ {f x}) := (hfin.sdiff).isClosed
  have hev : f =ᶠ[nhds x] fun _ ↦ f x :=
    (hf.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)).mono
      fun y hy ↦ by_contra fun h ↦ hy ⟨mem_range_self y, h⟩
  exact hf.unique ((hasFDerivAt_const (f x) x).congr_of_eventuallyEq hev)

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
    obtain ⟨hs, hmax⟩ := hρ.toIsConvexRiskMeasure.isSubgradientAt_iff.1 h
    refine ⟨⟨hs.1, hs.2, fun Z hZ ↦ ?_⟩, (hin L).symm.trans hL⟩
    have h1 := hmax Z
    rw [← hin L, hL] at h1
    have h2 : ρ Z ≤ 0 := hZ
    linarith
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

/-- **With finitely many worst-case scenarios to choose from, the contributions are locally
constant.** Let the worst-case scenarios of every loss meet one finite set `S`. Then at almost every
vector of sizes the contributions are unique and their derivative in the sizes is `0`, however the
scenarios are chosen at the other sizes: the second-order operator of the risk vanishes. -/
theorem ae_exists_contribution_eq_of_finite (hρ : IsCoherentRiskMeasure P ρ) {S : Set (ι → ℝ)}
    (hS : S.Finite) (hmax : ∀ L, (S ∩ worstScenarios ρ L).Nonempty) (X : Matrix κ ι ℝ) :
    ∀ᵐ w : EuclideanSpace ℝ κ, ∃ c : EuclideanSpace ℝ κ,
      HasSecondOrderExpansionAt (fun v : EuclideanSpace ℝ κ ↦ ρ (v ᵥ* X)) c 0 w ∧
      (∀ q ∈ worstScenarios ρ (w ᵥ* X), X *ᵥ q = c) ∧
      ∀ s : EuclideanSpace ℝ κ → ι → ℝ,
        (∀ v : EuclideanSpace ℝ κ, s v ∈ worstScenarios ρ (v ᵥ* X)) →
        HasFDerivAt
          (fun v : EuclideanSpace ℝ κ ↦ (toLp 2 (X *ᵥ s v) : EuclideanSpace ℝ κ))
          (0 : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) w := by
  filter_upwards [hρ.ae_exists_contribution_eq X] with w hw
  obtain ⟨c, A, -, hexp, hq, hs⟩ := hw
  choose s₀ hs₀ using fun v : EuclideanSpace ℝ κ ↦ hmax (v ᵥ* X)
  have hA : A = 0 := eq_zero_of_hasFDerivAt_of_finite_range (hs s₀ fun v ↦ (hs₀ v).2)
    ((hS.image fun q ↦ (toLp 2 (X *ᵥ q) : EuclideanSpace ℝ κ)).subset
      (range_subset_iff.2 fun v ↦ mem_image_of_mem _ (hs₀ v).1))
  subst hA
  exact ⟨c, hexp, hq, hs⟩

end IsCoherentRiskMeasure

section ExpectedShortfall

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P]
  {α : ℝ}

/-- Every loss has a worst-case scenario of expected shortfall with at most one weight strictly
between `0` and the cap `(1 - α)⁻¹ P{i}`, so the scenarios can be chosen in a finite set. -/
private lemma exists_finite_worstScenarios_expectedShortfall (hα : α ∈ Ioo 0 1) :
    ∃ S : Set (ι → ℝ), S.Finite ∧ ∀ L : ι → ℝ,
      (S ∩ worstScenarios (fun L ↦ expectedShortfall L P α) L).Nonempty := by
  classical
  have : Nonempty ι := nonempty_of_isProbabilityMeasure P
  have hρ : IsCoherentRiskMeasure P (fun L ↦ expectedShortfall L P α) :=
    expectedShortfall_isCoherentRiskMeasure hα
  set cap : ι → ℝ := fun i ↦ (1 - α)⁻¹ * P.real {i}
  refine ⟨{q | ∑ i, q i = 1 ∧ ∃ i₀, ∀ i ≠ i₀, q i = 0 ∨ q i = cap i}, ?_, fun L ↦ ?_⟩
  · refine (finite_iUnion fun i₀ : ι ↦ (Set.Finite.pi fun i ↦ toFinite {0, cap i}).image
      fun g ↦ Function.update g i₀ (1 - ∑ i ∈ Finset.univ.erase i₀, g i)).subset ?_
    rintro q ⟨hq1, i₀, hq⟩
    refine mem_iUnion.2 ⟨i₀, Function.update q i₀ 0, fun i _ ↦ ?_, ?_⟩
    · rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simpa [Function.update_of_ne hi] using hq i hi
    · have hsum : ∑ i ∈ Finset.univ.erase i₀, Function.update q i₀ 0 i = 1 - q i₀ := by
        rw [Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
          Finset.sum_erase_eq_sub (Finset.mem_univ i₀), hq1]
      simp only [hsum, sub_sub_cancel, Function.update_idem, Function.update_eq_self]
  · set F : (ι → ℝ) → Finset ι := fun q ↦ {i | q i ≠ 0 ∧ q i ≠ cap i}
    obtain ⟨q, hq, hmin⟩ := (InvImage.wf (fun q ↦ (F q).card) Nat.lt_wfRel.wf).has_min
      (worstScenarios (fun L ↦ expectedShortfall L P α) L) (hρ.worstScenarios_nonempty L)
    have hmem := hq.1
    rw [representingSet_expectedShortfall P hα] at hmem
    obtain ⟨h0, h1, hcap⟩ := hmem
    -- two interior weights: move mass to the larger loss until one of them reaches a bound
    have key (a b : ι) (ha : a ∈ F q) (hb : b ∈ F q) (hab : a ≠ b) (hL : L a ≤ L b) :
        False := by
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      set t := min (q a) (cap b - q b) with ht
      have ht0 : 0 < t := lt_min ((h0 a).lt_of_ne' ha'.1) (sub_pos.2 ((hcap b).lt_of_ne hb'.2))
      have hta : t ≤ q a := min_le_left _ _
      have htb : t ≤ cap b - q b := min_le_right _ _
      set q' : ι → ℝ := fun i ↦ q i - (if i = a then t else 0) + (if i = b then t else 0)
        with hq'
      have hq'a : q' a = q a - t := by simp [hq', hab]
      have hq'b : q' b = q b + t := by simp [hq', hab.symm]
      have hq'i (i : ι) (hia : i ≠ a) (hib : i ≠ b) : q' i = q i := by simp [hq', hia, hib]
      have hrep : q' ∈ representingSet (fun L : ι → ℝ ↦ expectedShortfall L P α) := by
        rw [representingSet_expectedShortfall P hα]
        refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
        · rcases eq_or_ne i a with hia | hia
          · rw [hia, hq'a]; linarith
          rcases eq_or_ne i b with hib | hib
          · rw [hib, hq'b]; linarith [h0 b]
          rw [hq'i i hia hib]; exact h0 i
        · simp [hq', Finset.sum_add_distrib, Finset.sum_sub_distrib, h1]
        · change q' i ≤ cap i
          rcases eq_or_ne i a with hia | hia
          · have : q a ≤ cap a := hcap a
            rw [hia, hq'a]
            linarith
          rcases eq_or_ne i b with hib | hib
          · rw [hib, hq'b]; linarith
          rw [hq'i i hia hib]; exact hcap i
      have hval : ∑ i, q' i * L i = ∑ i, q i * L i + t * (L b - L a) := by
        simp [hq', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul]
        ring
      have hworst : q' ∈ worstScenarios (fun L ↦ expectedShortfall L P α) L := by
        refine ⟨hrep, le_antisymm ((coherentRisk_isLUB hρ L).1 ⟨q', hrep, rfl⟩) ?_⟩
        rw [hval]
        exact hq.2.symm.le.trans (le_add_of_nonneg_right (mul_nonneg ht0.le (sub_nonneg.2 hL)))
      have hsub : F q' ⊆ F q := fun i hi ↦ by
        rcases eq_or_ne i a with hia | hia
        · rw [hia]; exact ha
        rcases eq_or_ne i b with hib | hib
        · rw [hib]; exact hb
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [← hq'i i hia hib]
        exact (Finset.mem_filter.1 hi).2
      refine hmin q' hworst (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ?_))
      rcases min_choice (q a) (cap b - q b) with h | h
      · refine ⟨a, ha, fun hmem ↦ (Finset.mem_filter.1 hmem).2.1 ?_⟩
        rw [hq'a, ht, h, sub_self]
      · refine ⟨b, hb, fun hmem ↦ (Finset.mem_filter.1 hmem).2.2 ?_⟩
        rw [hq'b, ht, h, add_sub_cancel]
    have hcard : (F q).card ≤ 1 := by
      refine not_lt.1 fun h ↦ ?_
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
      rcases le_total (L a) (L b) with hL | hL
      exacts [key a b ha hb hab hL, key b a hb ha hab.symm hL]
    obtain ⟨i₀, hi₀⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
    refine ⟨q, ⟨h1, i₀, fun i hi ↦ ?_⟩, hq⟩
    by_contra h
    rw [not_or] at h
    exact hi (Finset.mem_singleton.1 (hi₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))

/-- **The derivative of the risk contributions of expected shortfall is zero almost everywhere.**
On a finite state space, with `X k i` the loss of one unit of the line `k` in the state `i`: for
almost every vector `w` of sizes there is a vector `c` of contributions such that the expected
shortfall of `w ᵥ* X` has at `w` the second-order expansion with slope `c` and operator `0`, every
worst-case scenario gives the contributions `c`, and the contributions under any choice of
worst-case scenarios have derivative `0` at `w`. -/
theorem ae_exists_contribution_eq_expectedShortfall (hα : α ∈ Ioo 0 1) (X : Matrix κ ι ℝ) :
    ∀ᵐ w : EuclideanSpace ℝ κ, ∃ c : EuclideanSpace ℝ κ,
      HasSecondOrderExpansionAt
        (fun v : EuclideanSpace ℝ κ ↦ expectedShortfall (v ᵥ* X) P α) c 0 w ∧
      (∀ q ∈ worstScenarios (fun L ↦ expectedShortfall L P α) (w ᵥ* X), X *ᵥ q = c) ∧
      ∀ s : EuclideanSpace ℝ κ → ι → ℝ,
        (∀ v : EuclideanSpace ℝ κ,
          s v ∈ worstScenarios (fun L ↦ expectedShortfall L P α) (v ᵥ* X)) →
        HasFDerivAt
          (fun v : EuclideanSpace ℝ κ ↦ (toLp 2 (X *ᵥ s v) : EuclideanSpace ℝ κ))
          (0 : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) w := by
  obtain ⟨S, hS, hmax⟩ := exists_finite_worstScenarios_expectedShortfall P hα
  have hρ : IsCoherentRiskMeasure P (fun L ↦ expectedShortfall L P α) :=
    expectedShortfall_isCoherentRiskMeasure hα
  exact hρ.ae_exists_contribution_eq_of_finite hS hmax X

end ExpectedShortfall

end MathFinLib
