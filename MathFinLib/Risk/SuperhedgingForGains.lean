/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.Superhedging
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite-state superhedging from a subspace of gains

A finite-state trading model specifies a subspace of attainable zero-cost gains. A finite
basis of this subspace can be read as the rows of an excess-return matrix. Both the
superhedging capitals and the pricing probability vectors depend only on the span of
those rows. This applies one-period superhedging duality to gains from any trading horizon.

## Main definitions

* `superhedgingPriceForGains`: the infimum of capitals that dominate the claim after trading.
* `pricingProbVectorsForGains`: probability vectors under which every gain has mean zero.

## Main results

* `superhedgingPriceForGains_eq_superhedgingPrice`: the price computed from a matrix of
  spanning gains equals the subspace price.
* `superhedgingPriceForGains_isLUB`: finite-state duality for the subspace price.
* `superhedgingPriceForGains_isLUB_positive`: with a strictly positive pricing vector,
  the supremum over strictly positive vectors gives the same price.
* `exists_gain_at_superhedgingPriceForGains`: a strictly positive pricing vector gives
  a superhedge at the infimum capital.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.3 and §7.3.

## Tags

superhedging, attainable gains, pricing probability vector, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter
open scoped Matrix Topology

variable {Ω ι : Type*} [Fintype Ω]

omit [Fintype Ω] in
/-- Cash plus a gain in `G` superhedges the claim if their sum dominates it in every state. -/
noncomputable def superhedgingPriceForGains (G : Submodule ℝ (Ω → ℝ)) (Y : Ω → ℝ) : ℝ :=
  sInf {x | ∃ g ∈ G, ∀ ω, Y ω ≤ x + g ω}

/-- Nonnegative weights summing to one and pricing every gain in `G` at zero. -/
def pricingProbVectorsForGains (G : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ) :=
  {q | (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧ ∀ g ∈ G, ∑ ω, q ω * g ω = 0}

section Matrix

omit [Fintype Ω] in
/-- Representing the gains by a matrix with the same row span preserves the superhedging price. -/
theorem superhedgingPriceForGains_eq_superhedgingPrice [Fintype ι]
    (z : Matrix ι Ω ℝ) (Y : Ω → ℝ) :
    superhedgingPriceForGains (Submodule.span ℝ (Set.range z.row)) Y = superhedgingPrice z Y := by
  unfold superhedgingPriceForGains superhedgingPrice
  rw [← range_vecMulLinear z]
  congr 1
  ext x
  constructor
  · rintro ⟨g, ⟨θ, rfl⟩, h⟩
    exact ⟨θ, h⟩
  · rintro ⟨θ, hθ⟩
    exact ⟨θ ᵥ* z, ⟨θ, rfl⟩, hθ⟩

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

end Matrix

/-- The least superhedging capital is the supremum of the values under the probability
vectors that price the gains at zero. -/
theorem superhedgingPriceForGains_isLUB {G : Submodule ℝ (Ω → ℝ)}
    (hG : (pricingProbVectorsForGains G).Nonempty) (Y : Ω → ℝ) :
    IsLUB ((fun q ↦ ∑ ω, q ω * Y ω) '' pricingProbVectorsForGains G)
      (superhedgingPriceForGains G Y) := by
  let b := Module.finBasis ℝ G
  let z : Matrix (Fin (Module.finrank ℝ G)) Ω ℝ := fun i ↦ b i
  have hz : Submodule.span ℝ (Set.range z.row) = G := by
    change Submodule.span ℝ (Set.range (G.subtype ∘ b)) = G
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  rw [← hz, pricingProbVectorsForGains_span_range] at hG
  rw [← hz, pricingProbVectorsForGains_span_range, superhedgingPriceForGains_eq_superhedgingPrice]
  exact superhedgingPrice_isLUB hG Y

/-- Mixing a pricing vector with a strictly positive one gives strictly positive pricing
vectors whose claim values tend to that of the first vector. -/
theorem superhedgingPriceForGains_isLUB_positive {G : Submodule ℝ (Ω → ℝ)}
    {p : Ω → ℝ} (hp : p ∈ pricingProbVectorsForGains G) (hp_pos : ∀ ω, 0 < p ω) (Y : Ω → ℝ) :
    IsLUB ((fun q ↦ ∑ ω, q ω * Y ω) '' {q ∈ pricingProbVectorsForGains G | ∀ ω, 0 < q ω})
      (superhedgingPriceForGains G Y) := by
  have hLUB := superhedgingPriceForGains_isLUB ⟨p, hp⟩ Y
  refine ⟨fun _ ⟨q, hq, hv⟩ ↦ hLUB.1 ⟨q, hq.1, hv⟩, fun _ hu ↦ hLUB.2 ?_⟩
  rintro v ⟨q, hq, hv⟩
  rw [← hv]
  let mix (a : ℝ) (ω : Ω) := a * p ω + (1 - a) * q ω
  have hmix (a : ℝ) (f : Ω → ℝ) :
      ∑ ω, mix a ω * f ω = a * (∑ ω, p ω * f ω) + (1 - a) * (∑ ω, q ω * f ω) := by
    simp only [mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have hlim : Tendsto (fun a ↦ ∑ ω, mix a ω * Y ω) (𝓝[Set.Ioc (0 : ℝ) 1] 0)
      (𝓝 (∑ ω, q ω * Y ω)) := by
    have hc : Continuous fun a ↦ ∑ ω, mix a ω * Y ω := by unfold mix; fun_prop
    have h0 : Tendsto (fun a ↦ ∑ ω, mix a ω * Y ω) (𝓝 (0 : ℝ))
        (𝓝 (∑ ω, mix 0 ω * Y ω)) := hc.continuousAt
    simpa only [mix, zero_mul, sub_zero, one_mul, zero_add] using
      h0.mono_left nhdsWithin_le_nhds
  have : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)])
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hpos (ω : Ω) : 0 < mix a ω :=
    add_pos_of_pos_of_nonneg (mul_pos ha.1 (hp_pos ω)) (mul_nonneg (sub_nonneg.2 ha.2) (hq.1 ω))
  have hm : mix a ∈ pricingProbVectorsForGains G := by
    refine ⟨fun ω ↦ (hpos ω).le, ?_, fun f hf ↦ ?_⟩
    · simpa only [mul_one, hp.2.1, hq.2.1, add_sub_cancel] using hmix a (fun _ ↦ 1)
    · rw [hmix, hp.2.2 f hf, hq.2.2 f hf, mul_zero, mul_zero, add_zero]
  exact hu ⟨mix a, ⟨hm, hpos⟩, rfl⟩

/-- The expectation under any pricing vector bounds the capital of every superhedge. -/
theorem gainPricing_le_capital {G : Submodule ℝ (Ω → ℝ)} {q : Ω → ℝ}
    (hq : q ∈ pricingProbVectorsForGains G) {Y g : Ω → ℝ} {x : ℝ}
    (hg : g ∈ G) (h : ∀ ω, Y ω ≤ x + g ω) : ∑ ω, q ω * Y ω ≤ x := calc
  ∑ ω, q ω * Y ω ≤ ∑ ω, q ω * (x + g ω) :=
    Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (hq.1 ω)
  _ = x := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.2.1,
      hq.2.2 g hg, one_mul, add_zero]

/-- Attainment of the infimum with a strictly positive pricing vector. On a bounded
sublevel of capital, the expectation of the nonnegative hedge surplus is bounded. The
positive weight at each state then bounds the surplus at that state, giving a compact
set on which to minimize capital. -/
theorem exists_gain_at_superhedgingPriceForGains {G : Submodule ℝ (Ω → ℝ)} {q : Ω → ℝ}
    (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) (Y : Ω → ℝ) :
    ∃ g ∈ G, ∀ ω, Y ω ≤ superhedgingPriceForGains G Y + g ω := by
  classical
  let y := ∑ ω, q ω * Y ω
  let c := ∑ ω, |Y ω|
  let K : Set (ℝ × (Ω → ℝ)) :=
    {w | w.2 ∈ G ∧ w.1 ≤ c ∧ ∀ ω, Y ω ≤ w.1 + w.2 ω}
  have hc (ω : Ω) : Y ω ≤ c :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (Y i)) (Finset.mem_univ ω))
  have hne : K.Nonempty := ⟨(c, 0), G.zero_mem, le_rfl, by simpa using hc⟩
  have hclosed : IsClosed K := by
    have hK : K = Prod.snd ⁻¹' G ∩ (Prod.fst ⁻¹' Set.Iic c ∩
        ⋂ ω, {w : ℝ × (Ω → ℝ) | Y ω ≤ w.1 + w.2 ω}) := by ext; simp [K]
    rw [hK]
    exact (G.isClosed_of_finiteDimensional.preimage continuous_snd).inter
      ((isClosed_Iic.preimage continuous_fst).inter
        (isClosed_iInter fun ω ↦ isClosed_le continuous_const
          (continuous_fst.add ((continuous_apply ω).comp continuous_snd))))
  have hbounded : K ⊆ Set.Icc (y, fun ω ↦ Y ω - c)
      (c, fun ω ↦ Y ω + (c - y) / q ω - y) := by
    intro w hw
    obtain ⟨hg, hwc, hwY⟩ := hw
    have hlow : y ≤ w.1 := gainPricing_le_capital hq hg hwY
    refine ⟨⟨hlow, fun ω ↦ ?_⟩, ⟨hwc, fun ω ↦ ?_⟩⟩
    · linarith [hwY ω]
    · have hsum : ∑ ν, q ν * (w.1 + w.2 ν - Y ν) = w.1 - y := by
        simp only [y, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hq.2.1, hq.2.2 w.2 hg, one_mul, add_zero]
      have hsurplus : q ω * (w.1 + w.2 ω - Y ω) ≤ c - y := calc
        _ ≤ ∑ ν, q ν * (w.1 + w.2 ν - Y ν) :=
          Finset.single_le_sum (fun ν _ ↦ mul_nonneg (hq.1 ν) (sub_nonneg.2 (hwY ν)))
            (Finset.mem_univ ω)
        _ = w.1 - y := hsum
        _ ≤ c - y := sub_le_sub_right hwc y
      have hd : w.1 + w.2 ω - Y ω ≤ (c - y) / q ω :=
        (le_div_iff₀ (hpos ω)).2 (by rw [mul_comm]; exact hsurplus)
      linarith
  obtain ⟨w, hw, hwmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed hbounded).exists_isMinOn
    hne continuous_fst.continuousOn
  have hprice : superhedgingPriceForGains G Y = w.1 := by
    apply le_antisymm
    · exact csInf_le ⟨y, fun _ ⟨g, hg, h⟩ ↦ gainPricing_le_capital hq hg h⟩ ⟨w.2, hw.1, hw.2.2⟩
    · refine le_csInf ⟨c, 0, G.zero_mem, by simpa using hc⟩ fun x ⟨g, hg, h⟩ ↦ ?_
      rcases le_or_gt x c with hx | hx
      · exact hwmin (show (x, g) ∈ K from ⟨hg, hx, h⟩)
      · exact hw.2.1.trans hx.le
  exact ⟨w.2, hw.1, hprice ▸ hw.2.2⟩

end MathFinLib
