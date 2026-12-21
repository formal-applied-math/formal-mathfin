/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.FiniteGainUtilityExistence
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Log-optimal wealth in a finite incomplete market

Positive initial capital and a strictly positive pricing probability give a unique
positive log-optimal wealth. Its marginal-utility pricing probability has state
weights `p ω * w / X ω`, so every traded payoff divided by the optimal wealth has
physical expectation equal to its cost divided by initial wealth. This holds whether
or not the market has a unique pricing law.

## Main results

* `existsUnique_isMaxOn_logUtility`: existence and uniqueness of positive log-optimal wealth.
* `isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains`: the budget-normalized
  reciprocals of candidate wealth give a pricing probability exactly at the log optimum.
* `sum_div_logOptimal_eq_capital_div`: the terminal numéraire-portfolio identity for
  attainable payoffs.
* `mem_wealthsFromGains_iff_sum_mul_eq_of_complete`: when cash and gains span the states,
  the single pricing budget characterizes attainable wealth.
* `isMaxOn_logUtility_of_complete`: in that case the optimum is `w * p / q`.

## References

* [J. B. Long, *The numeraire portfolio*][Long1990].
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.1.

## Tags

log-optimal wealth, numéraire portfolio, incomplete markets, portfolio optimization,
MSC 91B16, MSC 91G10, JEL G11, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Set

variable {Ω : Type*} [Fintype Ω] {G : Submodule ℝ (Ω → ℝ)} {w v : ℝ}
  {p q X Y : Ω → ℝ}

/-- A positive log-optimal terminal wealth exists and is unique from positive capital
in a finite market with full-support physical weights and a strictly positive pricing vector. -/
theorem existsUnique_isMaxOn_logUtility (hp : ∀ ω, 0 < p ω)
    (hq : q ∈ pricingProbVectorsForGains G) (hqpos : ∀ ω, 0 < q ω) (hw : 0 < w) :
    ∃! X : Ω → ℝ, X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω} ∧
      IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.log ∘ Y) p)
        (wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω}) X := by
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun x hx ↦ by simpa using (show 0 < x from hx).ne'
  obtain ⟨X, hX, hmax⟩ := exists_isMaxOn_expectedUtility_of_tendsto_atBot hp hlog
    Real.tendsto_log_nhdsGT_zero hq hqpos hw
  exact ⟨X, ⟨hX, hmax⟩, fun _ ⟨hY, hYmax⟩ ↦
    eq_of_isMaxOn_expectedUtility strictConcaveOn_log_Ioi hp hY hX hYmax hmax⟩

private theorem marginalUtilityPricingVector_log_eq
    (hnorm : (∑ ω, p ω * (X ω)⁻¹) * w = 1) :
    marginalUtilityPricingVector p Real.log X = fun ω ↦ p ω * w / X ω := by
  let m := ∑ ω, p ω * (X ω)⁻¹
  have hm : m ≠ 0 := fun h ↦ by
    change m * w = 1 at hnorm
    simp [h] at hnorm
  ext ω
  unfold marginalUtilityPricingVector
  simp only [Real.deriv_log]
  refine (div_eq_iff hm).2 ?_
  change p ω * (X ω)⁻¹ = (p ω * w / X ω) * m
  rw [div_eq_mul_inv, show (p ω * w * (X ω)⁻¹) * m = p ω * (X ω)⁻¹ * (m * w) by ring,
    hnorm, mul_one]

/-- A feasible positive wealth maximizes log utility if and only if the physical state
weights multiplied by the reciprocal wealth, scaled by the capital, price the gains. -/
theorem isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains [Nonempty Ω]
    (hp : ∀ ω, 0 < p ω) (hsum : ∑ ω, p ω = 1)
    (hX : X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω}) :
    IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.log ∘ Y) p)
      (wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω}) X ↔
      (fun ω ↦ p ω * w / X ω) ∈ pricingProbVectorsForGains G := by
  let m := ∑ ω, p ω * (X ω)⁻¹
  have hm : 0 < m := Finset.sum_pos (fun ω _ ↦ mul_pos (hp ω) (inv_pos.2 (hX.2 ω)))
    Finset.univ_nonempty
  have hder (ω : Ω) : 0 < deriv Real.log (X ω) := by
    rw [Real.deriv_log]
    exact inv_pos.2 (hX.2 ω)
  change IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.log ∘ Y) p)
    (wealthsFromGains G w ∩ {Y | ∀ ω, Y ω ∈ Ioi 0}) X ↔ _
  rw [isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains (D := Ioi 0)
    isOpen_Ioi (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi) hp hder hX]
  constructor
  · intro hq
    have hnorm : m * w = 1 := calc
      m * w = m * (∑ ω, marginalUtilityPricingVector p Real.log X ω * X ω) := by
        rw [sum_mul_eq_capital_of_mem_wealthsFromGains hq hX.1]
      _ = ∑ ω, p ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by
          simp only [marginalUtilityPricingVector, Real.deriv_log]
          change m * ((p ω * (X ω)⁻¹ / m) * X ω) = p ω
          field_simp [hm.ne', (hX.2 ω).ne']
      _ = 1 := hsum
    rwa [marginalUtilityPricingVector_log_eq hnorm] at hq
  · intro hq
    have hnorm : m * w = 1 := calc
      m * w = ∑ ω, p ω * w / X ω := by
        dsimp only [m]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω _ ↦ by rw [div_eq_mul_inv]; ring
      _ = 1 := hq.2.1
    rwa [marginalUtilityPricingVector_log_eq hnorm]

/-- Any payoff attainable at capital `v` has physical expected value `v / w` in units
of the positive log-optimal terminal wealth from capital `w`. The payoff may be signed. -/
theorem sum_div_logOptimal_eq_capital_div [Nonempty Ω]
    (hp : ∀ ω, 0 < p ω) (hsum : ∑ ω, p ω = 1) (hw : 0 < w)
    (hX : X ∈ wealthsFromGains G w ∩ {Z | ∀ ω, 0 < Z ω})
    (hmax : IsMaxOn (fun Z ↦ expectedUtility Finset.univ (Real.log ∘ Z) p)
      (wealthsFromGains G w ∩ {Z | ∀ ω, 0 < Z ω}) X)
    (hY : Y ∈ wealthsFromGains G v) :
    ∑ ω, p ω * (Y ω / X ω) = v / w := by
  have hq := (isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains hp hsum hX).1 hmax
  rw [eq_div_iff hw.ne', Finset.sum_mul, ← sum_mul_eq_capital_of_mem_wealthsFromGains hq hY]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- When cash and zero-cost gains span the state space, the budget equality under a
pricing vector is sufficient as well as necessary for attainability at that capital. -/
theorem mem_wealthsFromGains_iff_sum_mul_eq_of_complete
    (hspan : G ⊔ ℝ ∙ (1 : Ω → ℝ) = ⊤) (hq : q ∈ pricingProbVectorsForGains G) :
    X ∈ wealthsFromGains G w ↔ ∑ ω, q ω * X ω = w := by
  refine ⟨sum_mul_eq_capital_of_mem_wealthsFromGains hq, fun hprice ↦ ?_⟩
  obtain ⟨g, hg, a, ha, heq⟩ := Submodule.mem_sup.mp
    (show X ∈ G ⊔ ℝ ∙ (1 : Ω → ℝ) by rw [hspan]; exact Submodule.mem_top)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  have hX : X ∈ wealthsFromGains G c := by
    refine mem_wealthsFromGains_iff.2 ⟨g, hg, funext fun ω ↦ ?_⟩
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, add_comm] using
      (congrFun heq ω).symm
  rwa [← hprice, sum_mul_eq_capital_of_mem_wealthsFromGains hq hX]

/-- In a complete gains market, the log-optimal terminal wealth spends capital `w`
in proportion to the statewise physical to pricing likelihood ratio. -/
theorem isMaxOn_logUtility_of_complete [Nonempty Ω]
    (hp : ∀ ω, 0 < p ω) (hsum : ∑ ω, p ω = 1) (hw : 0 < w)
    (hspan : G ⊔ ℝ ∙ (1 : Ω → ℝ) = ⊤) (hq : q ∈ pricingProbVectorsForGains G)
    (hqpos : ∀ ω, 0 < q ω) :
    let X := fun ω ↦ w * p ω / q ω
    X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω} ∧
      IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.log ∘ Y) p)
        (wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω}) X := by
  intro X
  have hX : X ∈ wealthsFromGains G w ∩ {Y | ∀ ω, 0 < Y ω} := by
    refine ⟨(mem_wealthsFromGains_iff_sum_mul_eq_of_complete hspan hq).2 ?_,
      fun ω ↦ div_pos (mul_pos hw (hp ω)) (hqpos ω)⟩
    calc
      ∑ ω, q ω * X ω = ∑ ω, w * p ω := Finset.sum_congr rfl fun ω _ ↦ by
        dsimp only [X]
        field_simp [(hqpos ω).ne']
      _ = w := by rw [← Finset.mul_sum, hsum, mul_one]
  refine ⟨hX, (isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains hp hsum hX).2 ?_⟩
  convert hq using 1
  ext ω
  dsimp only [X]
  field_simp [(hp ω).ne', (hqpos ω).ne', hw.ne']

end MathFinLib
