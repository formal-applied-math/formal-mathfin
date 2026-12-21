/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.StatePriceDensity
public import MathFinLib.Pricing.FTAP.PricingProbVectorsForGains
public import Mathlib.Analysis.Convex.Deriv

/-!
# Utility optimality in a finite gains market

An investor who starts with cash `w` can choose any terminal wealth in `wealthsFromGains G w`
that belongs statewise to the domain of the utility. For an open domain, every gain in `G`
is a two-sided local perturbation of any feasible wealth. At an optimum, its utility derivative
therefore has zero expectation when weighted by the marginal utility of wealth. Concavity gives
the converse, and strict concavity yields uniqueness in terminal wealth even with redundant
securities.

## Main definitions

* `marginalUtilityPricingVector`: the probability vector obtained by normalizing the physical
  weights times the statewise marginal utility, when the weights and marginals are positive.

## Main results

* `sum_marginalUtility_mul_gain_eq_zero_of_isLocalMaxOn`: every available gain is stationary at
  a local optimum.
* `isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains`: for a concave increasing
  utility, optimality is equivalent to pricing the gains by normalized marginal utility.
* `eq_of_isMaxOn_expectedUtility`: strict concavity gives uniqueness of optimal wealth.
* `isLeast_expectedUtility_affine_bounds`: the optimal value is the minimum of the
  affine-majorant dual over positive multipliers and pricing probabilities.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.1 and §3.3.

## Tags

utility maximization, incomplete markets, marginal utility, duality, MSC 91B16, MSC 91G10,
JEL D81, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Filter Set
open scoped Topology

variable {Ω : Type*} {G : Submodule ℝ (Ω → ℝ)} {w : ℝ} {D : Set ℝ} {X Y : Ω → ℝ}
  {p : Ω → ℝ} {u : ℝ → ℝ}

private theorem sub_mem_of_mem_wealthsFromGains
    (hX : X ∈ wealthsFromGains G w) (hY : Y ∈ wealthsFromGains G w) : Y - X ∈ G := by
  convert G.sub_mem (show Y - (fun _ ↦ w) ∈ G from hY)
    (show X - (fun _ ↦ w) ∈ G from hX) using 1
  abel

private theorem add_smul_mem_wealthsFromGains (hX : X ∈ wealthsFromGains G w)
    {g : Ω → ℝ} (hg : g ∈ G) (t : ℝ) : X + t • g ∈ wealthsFromGains G w := by
  change (X + t • g) - (fun _ ↦ w) ∈ G
  convert G.add_mem (show X - (fun _ ↦ w) ∈ G from hX) (G.smul_mem t hg) using 1
  abel

variable [Fintype Ω]

/-- The weights of the marginal-utility pricing probability. Positivity and total mass
one follow when all physical probabilities and marginal utilities are positive. -/
noncomputable def marginalUtilityPricingVector (p : Ω → ℝ) (u : ℝ → ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  (p ω * deriv u (X ω)) / ∑ ν, p ν * deriv u (X ν)

private theorem sum_marginalUtility_pos [Nonempty Ω]
    (hp : ∀ ω, 0 < p ω) (hu : ∀ ω, 0 < deriv u (X ω)) :
    0 < ∑ ω, p ω * deriv u (X ω) :=
  Finset.sum_pos (fun ω _ ↦ mul_pos (hp ω) (hu ω)) Finset.univ_nonempty

/-- Positive physical weights and positive marginal utility give positive pricing weights. -/
theorem marginalUtilityPricingVector_pos [Nonempty Ω]
    (hp : ∀ ω, 0 < p ω) (hu : ∀ ω, 0 < deriv u (X ω)) (ω : Ω) :
    0 < marginalUtilityPricingVector p u X ω :=
  div_pos (mul_pos (hp ω) (hu ω)) (sum_marginalUtility_pos hp hu)

private theorem marginalUtilityPricingVector_mem_iff [Nonempty Ω]
    (hp : ∀ ω, 0 < p ω) (hu : ∀ ω, 0 < deriv u (X ω)) :
    marginalUtilityPricingVector p u X ∈ pricingProbVectorsForGains G ↔
      ∀ g ∈ G, ∑ ω, p ω * deriv u (X ω) * g ω = 0 := by
  have hsum := sum_marginalUtility_pos hp hu
  have hqsum : ∑ ω, marginalUtilityPricingVector p u X ω = 1 := by
    simp only [marginalUtilityPricingVector, ← Finset.sum_div, div_self hsum.ne']
  change ((∀ ω, 0 ≤ marginalUtilityPricingVector p u X ω) ∧
    (∑ ω, marginalUtilityPricingVector p u X ω = 1) ∧ _) ↔ _
  rw [and_iff_right (fun ω ↦ (marginalUtilityPricingVector_pos hp hu ω).le), and_iff_right hqsum]
  simp only [marginalUtilityPricingVector, div_mul_eq_mul_div, ← Finset.sum_div, div_eq_zero_iff,
    hsum.ne', or_false]

/-- At a local optimum on the wealths with statewise values in an open utility domain,
the marginal-utility-weighted value of each zero-cost gain vanishes. -/
theorem sum_marginalUtility_mul_gain_eq_zero_of_isLocalMaxOn
    (hD : IsOpen D) (hX : X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D})
    (hu : ∀ ω, DifferentiableAt ℝ u (X ω))
    (hmax : IsLocalMaxOn (fun Y ↦ expectedUtility Finset.univ (u ∘ Y) p)
      (wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D}) X)
    {g : Ω → ℝ} (hg : g ∈ G) :
    ∑ ω, p ω * deriv u (X ω) * g ω = 0 := by
  have hline : Continuous fun t : ℝ ↦ X + t • g := by fun_prop
  have hto : Tendsto (fun t : ℝ ↦ X + t • g) (𝓝 0) (𝓝 X) := by
    simpa using hline.tendsto 0
  have hopen : IsOpen {Y : Ω → ℝ | ∀ ω, Y ω ∈ D} := by
    rw [show {Y : Ω → ℝ | ∀ ω, Y ω ∈ D} = ⋂ ω, (fun Y : Ω → ℝ ↦ Y ω) ⁻¹' D by
      ext Y
      simp]
    exact isOpen_iInter_of_finite (fun ω ↦ hD.preimage (continuous_apply ω))
  have hmem := hto.eventually (hopen.mem_nhds hX.2)
  have hloc := hto.eventually (eventually_nhdsWithin_iff.mp hmax)
  have hmaxLine : IsLocalMax
      (fun t : ℝ ↦ expectedUtility Finset.univ (fun ω ↦ u (X ω + t * g ω)) p) 0 := by
    filter_upwards [hmem, hloc] with t ht hbound
    simpa only [expectedUtility, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      zero_mul, add_zero] using hbound ⟨add_smul_mem_wealthsFromGains hX.1 hg t, ht⟩
  exact hmaxLine.hasDerivAt_eq_zero (hasDerivAt_expectedUtility_line p u X g hu)

private theorem utility_le_tangent (hu : ConcaveOn ℝ D u) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (hd : DifferentiableAt ℝ u x) : u y ≤ u x + deriv u x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hu.slope_le_of_hasDerivAt hx hy hxy hd.hasDerivAt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at h
    linarith
  · simp
  · have h := hu.le_slope_of_hasDerivAt hy hx hyx hd.hasDerivAt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hyx)] at h
    linarith

/-- On an open wealth domain, concave utility with positive marginal utilities at a
feasible wealth is maximized there exactly when normalized marginal utility prices every gain. -/
theorem isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains [Nonempty Ω]
    (hD : IsOpen D) (hc : ConcaveOn ℝ D u) (hp : ∀ ω, 0 < p ω)
    (hu : ∀ ω, 0 < deriv u (X ω))
    (hX : X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D}) :
    IsMaxOn (fun Y ↦ expectedUtility Finset.univ (u ∘ Y) p)
      (wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D}) X ↔
      marginalUtilityPricingVector p u X ∈ pricingProbVectorsForGains G := by
  have hd (ω : Ω) := differentiableAt_of_deriv_ne_zero (hu ω).ne'
  rw [marginalUtilityPricingVector_mem_iff hp hu]
  refine ⟨fun h g hg ↦
    sum_marginalUtility_mul_gain_eq_zero_of_isLocalMaxOn hD hX hd h.isLocalMaxOn hg, ?_⟩
  intro h Y hY
  have hzero := h (Y - X) (sub_mem_of_mem_wealthsFromGains hX.1 hY.1)
  calc
    ∑ ω, p ω * u (Y ω) ≤ ∑ ω, p ω * (u (X ω) + deriv u (X ω) * (Y ω - X ω)) :=
      Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
        (utility_le_tangent hc (hX.2 ω) (hY.2 ω) (hd ω)) (hp ω).le
    _ = ∑ ω, p ω * u (X ω) := by
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Pi.sub_apply, hzero, add_zero]

/-- Two optima under strictly concave utility and positive physical weights have identical
terminal wealth, even if they arise from different portfolios. -/
theorem eq_of_isMaxOn_expectedUtility (hc : StrictConcaveOn ℝ D u)
    (hp : ∀ ω, 0 < p ω)
    (hX : X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D})
    (hY : Y ∈ wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D})
    (hXmax : IsMaxOn (fun Z ↦ expectedUtility Finset.univ (u ∘ Z) p)
      (wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D}) X)
    (hYmax : IsMaxOn (fun Z ↦ expectedUtility Finset.univ (u ∘ Z) p)
      (wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D}) Y) :
    X = Y := by
  classical
  by_contra hne
  obtain ⟨ω₀, hω₀⟩ := Function.ne_iff.mp hne
  let Z := X + (1 / 2 : ℝ) • (Y - X)
  have hz (ω : Ω) : Z ω = (1 / 2 : ℝ) • X ω + (1 / 2 : ℝ) • Y ω := by
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hZ : Z ∈ wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D} :=
    ⟨add_smul_mem_wealthsFromGains hX.1 (sub_mem_of_mem_wealthsFromGains hX.1 hY.1) _,
      fun ω ↦ hz ω ▸ hc.1 (hX.2 ω) (hY.2 ω) hhalf.le hhalf.le hadd⟩
  have hle (ω : Ω) :
      p ω * ((1 / 2 : ℝ) • u (X ω) + (1 / 2 : ℝ) • u (Y ω)) ≤ p ω * u (Z ω) := by
    rw [hz]
    exact mul_le_mul_of_nonneg_left (hc.concaveOn.2 (hX.2 ω) (hY.2 ω)
      hhalf.le hhalf.le hadd) (hp ω).le
  have hlt :
      p ω₀ * ((1 / 2 : ℝ) • u (X ω₀) + (1 / 2 : ℝ) • u (Y ω₀)) < p ω₀ * u (Z ω₀) := by
    rw [hz]
    exact mul_lt_mul_of_pos_left (hc.2 (hX.2 ω₀) (hY.2 ω₀) hω₀ hhalf hhalf hadd) (hp ω₀)
  have hsum := Finset.sum_lt_sum (fun ω _ ↦ hle ω) ⟨ω₀, Finset.mem_univ _, hlt⟩
  have hxy : ∑ ω, p ω * u (X ω) = ∑ ω, p ω * u (Y ω) :=
    le_antisymm (hYmax hX) (hXmax hY)
  have hmix : (∑ ω, p ω * ((1 / 2 : ℝ) • u (X ω) + (1 / 2 : ℝ) • u (Y ω))) =
      ∑ ω, p ω * u (X ω) := by
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_left_comm (p _) (1 / 2),
      ← Finset.mul_sum, ← hxy, ← add_mul, hadd, one_mul]
  rw [hmix] at hsum
  exact (not_lt_of_ge (hXmax hZ)) hsum

/-- At an interior optimum, the affine-majorant dual attains the utility value. The
intercept `a ω` and slope `λ * q ω / p ω` majorize the utility on its domain. The
majorant cost `λ * w + ∑ ω, p ω * a ω` bounds every feasible utility value, and the
tangent at the optimum attains equality. Dual feasibility requires a finite affine
upper bound in every state. -/
theorem isLeast_expectedUtility_affine_bounds [Nonempty Ω]
    (hD : IsOpen D) (hc : ConcaveOn ℝ D u) (hp : ∀ ω, 0 < p ω)
    (hu : ∀ ω, 0 < deriv u (X ω))
    (hX : X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D})
    (hmax : IsMaxOn (fun Y ↦ expectedUtility Finset.univ (u ∘ Y) p)
      (wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ D}) X) :
    IsLeast {v | ∃ (q : Ω → ℝ) (l : ℝ) (a : Ω → ℝ),
      q ∈ pricingProbVectorsForGains G ∧ 0 < l ∧
        (∀ ω x, x ∈ D → u x ≤ a ω + (l * q ω / p ω) * x) ∧
        v = l * w + ∑ ω, p ω * a ω}
      (expectedUtility Finset.univ (u ∘ X) p) := by
  let q := marginalUtilityPricingVector p u X
  let l := ∑ ω, p ω * deriv u (X ω)
  let a (ω : Ω) := u (X ω) - deriv u (X ω) * X ω
  have hq := (isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains hD hc hp hu hX).1 hmax
  have hl : 0 < l := sum_marginalUtility_pos hp hu
  have hslope (ω : Ω) : l * q ω / p ω = deriv u (X ω) := by
    dsimp only [q, marginalUtilityPricingVector]
    change l * ((p ω * deriv u (X ω)) / l) / p ω = _
    field_simp [hl.ne', (hp ω).ne']
  have hcost (r : Ω → ℝ) (μ : ℝ) (b : Ω → ℝ)
      (hr : r ∈ pricingProbVectorsForGains G) :
      (∑ ω, p ω * (b ω + (μ * r ω / p ω) * X ω)) = μ * w + ∑ ω, p ω * b ω := by
    simp only [mul_add, Finset.sum_add_distrib, add_comm (μ * w)]
    congr 1
    rw [← sum_mul_eq_capital_of_mem_wealthsFromGains hr hX.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by field_simp [(hp ω).ne']
  refine ⟨⟨q, l, a, hq, hl, ?_, ?_⟩, ?_⟩
  · intro ω x hx
    rw [hslope]
    have h := utility_le_tangent hc (hX.2 ω) hx (differentiableAt_of_deriv_ne_zero (hu ω).ne')
    dsimp [a]
    linarith
  · rw [← hcost q l a hq]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [hslope]
      simp [a]
  · rintro v ⟨r, μ, b, hr, _, hmajor, rfl⟩
    rw [← hcost r μ b hr]
    exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hmajor ω _ (hX.2 ω)) (hp ω).le

end MathFinLib
