/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What an informed trader earns, and how noise trading changes it

The question: a stock is worth `V ~ N(100, 4²)`. One trader knows `V`. Noise traders submit an
independent order `U ~ N(0, σ²)` shares, and a market maker who sees only the total order sets the
price at the conditional expectation of `V`. How large are the insider's trade, the price impact
and the insider's expected profit, and how do they move with the noise volume `σ`?

The figures are illustrative. Neither the insider's strategy nor the pricing rule is assumed to
be linear: both are arbitrary Borel functions. The library's `kyleEquilibrium_iff` pins down
every equilibrium, so the answers are properties of the model and not of one chosen solution.
In every equilibrium the insider trades `σ (V - 100) / 4` shares, each net share moves the price
by `2 / σ`, and the insider's expected profit is `2σ`. Doubling the noise volume halves the price
impact and doubles both the insider's trade and the expected profit.

This is Kyle's one-period model with a risk-neutral insider and competitive market maker. It has
no inventory, fees or repeated trading.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985]

## Tags

Kyle model, price impact, market depth, informed trading, JEL G14, JEL D82
-/

@[expose] public section

namespace MathFinLib.Examples.InsiderLiquidity

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The joint law of the value (first coordinate) and the noise order (second coordinate). -/
noncomputable def law (σ : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 100 (4 ^ 2)).prod (gaussianReal 0 (σ ^ 2))

instance (σ : ℝ≥0) : IsProbabilityMeasure (law σ) := by unfold law; infer_instance

/-- The strategy `φ` maximises expected profit at every value, and the price `p` is the
conditional expectation of the value given the total order. -/
def IsEquilibrium (σ : ℝ≥0) (φ p : ℝ → ℝ) : Prop :=
  (∀ v x : ℝ, ∫ ω, (v - p (x + ω.2)) * x ∂law σ ≤ ∫ ω, (v - p (φ v + ω.2)) * φ v ∂law σ) ∧
    (fun ω ↦ p (φ ω.1 + ω.2)) =ᵐ[law σ]
      (law σ)[Prod.fst | MeasurableSpace.comap (fun ω ↦ φ ω.1 + ω.2) inferInstance]

/-- The insider's expected profit. -/
noncomputable def expectedProfit (σ : ℝ≥0) (φ p : ℝ → ℝ) : ℝ :=
  ∫ ω, (ω.1 - p (φ ω.1 + ω.2)) * φ ω.1 ∂law σ

/-- **Every equilibrium** has the same strategy, the same price of the realised order, and
therefore expected profit `2σ`. -/
theorem of_isEquilibrium {σ : ℝ≥0} (hσ : 0 < σ) {φ p : ℝ → ℝ} (hφ : Measurable φ)
    (hp : Measurable p) (h : IsEquilibrium σ φ p) :
    (∀ v, φ v = σ / 4 * (v - 100)) ∧
      (fun ω ↦ p (φ ω.1 + ω.2)) =ᵐ[law σ] (fun ω ↦ 100 + 2 / σ * (φ ω.1 + ω.2)) ∧
      expectedProfit σ φ p = 2 * σ := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  obtain ⟨hφv, hprice⟩ := (kyleEquilibrium_iff (law σ) 100 four_pos hσ measurable_fst
    measurable_snd measurePreserving_fst.map_eq measurePreserving_snd.map_eq
    (indepFun_prod measurable_id measurable_id) hφ hp).1 h
  push_cast at hφv hprice
  have hprice' : (fun ω ↦ p (φ ω.1 + ω.2)) =ᵐ[law σ]
      fun ω ↦ 100 + 2 / σ * (φ ω.1 + ω.2) :=
    hprice.trans (.of_eq (funext fun ω ↦ by ring))
  refine ⟨hφv, hprice', ?_⟩
  have hX : MemLp (fun x : ℝ ↦ x - 100) 2 (gaussianReal 100 (4 ^ 2)) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const 100)
  have hU : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 (σ ^ 2)) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hsquare : ∫ x, (x - 100) ^ 2 ∂gaussianReal 100 (4 ^ 2) = 16 := by
    have := variance_id_gaussianReal (μ := 100) (v := 4 ^ 2)
    rw [variance_eq_integral measurable_id.aemeasurable] at this
    simp only [id_eq, integral_id_gaussianReal] at this
    norm_num at this ⊢
    exact this
  unfold expectedProfit
  have heq : (fun ω : ℝ × ℝ ↦ (ω.1 - p (φ ω.1 + ω.2)) * φ ω.1) =ᵐ[law σ]
      fun ω ↦ σ / 8 * (ω.1 - 100) ^ 2 - 1 / 2 * ((ω.1 - 100) * ω.2) := by
    filter_upwards [hprice'] with ω hω
    rw [hω, hφv]
    field_simp
    ring
  have h1 : Integrable (fun ω : ℝ × ℝ ↦ σ / 8 * (ω.1 - 100) ^ 2) (law σ) :=
    (hX.integrable_sq.comp_fst _).const_mul _
  have h2 : Integrable (fun ω : ℝ × ℝ ↦ 1 / 2 * ((ω.1 - 100) * ω.2)) (law σ) :=
    ((hX.integrable one_le_two).mul_prod (hU.integrable one_le_two)).const_mul _
  rw [integral_congr_ae heq, integral_sub h1 h2, integral_const_mul, integral_const_mul]
  unfold law
  rw [integral_fun_fst (fun x : ℝ ↦ (x - 100) ^ 2),
    integral_prod_mul (fun x : ℝ ↦ x - 100) (fun x : ℝ ↦ x), integral_id_gaussianReal, hsquare]
  simp only [probReal_univ, one_smul, mul_zero, sub_zero]
  ring

/-- There is an equilibrium at every positive noise volume, so the statements above are not
empty. -/
theorem exists_isEquilibrium {σ : ℝ≥0} (hσ : 0 < σ) :
    ∃ φ p : ℝ → ℝ, Measurable φ ∧ Measurable p ∧ IsEquilibrium σ φ p := by
  obtain ⟨φ, p, hφ, hp, -, -, hprofit, heff, -⟩ := kyleEquilibrium_exists (μ := law σ) 100
    four_pos hσ measurable_fst measurable_snd measurePreserving_fst.map_eq
    measurePreserving_snd.map_eq (indepFun_prod measurable_id measurable_id)
  exact ⟨φ, p, hφ, hp, hprofit, heff⟩

/-- With noise of 2,000 shares the insider's expected profit is 4,000. Doubling the noise to
4,000 shares doubles it, whichever equilibria are played. -/
theorem sample_profit {φ p φ' p' : ℝ → ℝ} (hφ : Measurable φ) (hp : Measurable p)
    (hφ' : Measurable φ') (hp' : Measurable p') (h : IsEquilibrium 2000 φ p)
    (h' : IsEquilibrium 4000 φ' p') :
    expectedProfit 2000 φ p = 4000 ∧ expectedProfit 4000 φ' p' = 8000 := by
  rw [(of_isEquilibrium (by norm_num) hφ hp h).2.2, (of_isEquilibrium (by norm_num) hφ' hp' h').2.2]
  norm_num

end MathFinLib.Examples.InsiderLiquidity
