/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# An incomplete stock market with a middle-state digital

The discounted stock trades at 2 today and ends at 1, 2, or 3. The physical
probabilities are 1/4, 1/2, and 1/4. A one-period digital pays 1 only when the
stock stays at 2. Both extreme states have the same digital payoff and the
same physical mass, so the residual tilt prices the stock without a stock hedge.
The seller's price is `log ((1 + exp γ) / 2) / γ`, whereas both prices for a
claim delivering one share at maturity equal 2.

The initial information is trivial. Trades use the library's bounded predictable
gain submodule. All values are in discounted units.
-/

@[expose] public section

namespace MathFinLib.Examples.ExponentialIndifference

open MeasureTheory Real InformationTheory Filter
open scoped Topology

/-- One share costs 2 and has the terminal values 1, 2 and 3. -/
noncomputable def stock (t : ℕ) (ω : Fin 3) : ℝ :=
  if t = 0 then 2 else ![1, 2, 3] ω

/-- The three-state digital, paying only when the stock is unchanged. -/
noncomputable def digital (ω : Fin 3) : ℝ := ![0, 1, 0] ω

/-- The physical mass of each outcome. -/
noncomputable def weights (ω : Fin 3) : ℝ := ![1 / 4, 1 / 2, 1 / 4] ω

/-- The physical law gives the unchanged stock outcome probability one half. -/
noncomputable def physical : Measure (Fin 3) := Measure.ofWeights Finset.univ weights

private theorem weights_pos (ω : Fin 3) : 0 < weights ω := by
  fin_cases ω <;> norm_num [weights]

instance : IsProbabilityMeasure physical :=
  Measure.isProbabilityMeasure_ofWeights (fun i _ ↦ (weights_pos i).le)
    (by norm_num [Fin.sum_univ_three, weights])

local notation "𝒢" => tradedGainsSubmodule (Filtration.twoStep (Fin 3)) stock 1

private theorem physical_fullSupport (ω : Fin 3) : 0 < physical {ω} := by
  rw [physical, Measure.ofWeights_singleton]
  exact ENNReal.ofReal_pos.2 (weights_pos ω)

private theorem physical_real_singleton (ω : Fin 3) : physical.real {ω} = weights ω := by
  rw [measureReal_def, physical, Measure.ofWeights_singleton,
    ENNReal.toReal_ofReal (weights_pos ω).le]

private theorem stock_adapted : StronglyAdapted (Filtration.twoStep (Fin 3)) stock := by
  intro t
  by_cases ht : t = 0
  · subst t
    change StronglyMeasurable[Filtration.twoStep (Fin 3) 0] (fun _ : Fin 3 ↦ (2 : ℝ))
    exact stronglyMeasurable_const
  · rw [Filtration.twoStep_of_ne_zero ht]
    exact (measurable_of_finite _).stronglyMeasurable

private theorem gain_coordinates (k : Fin 3 → ℝ) (hk : k ∈ 𝒢) :
    ∃ a : ℝ, k 0 = -a ∧ k 1 = 0 ∧ k 2 = a := by
  obtain ⟨φ, hφ, _, rfl⟩ := mem_tradedGainsSubmodule.mp hk
  have hφ₁ := hφ 0 zero_lt_one
  rw [Filtration.twoStep_zero] at hφ₁
  obtain ⟨a, ha⟩ := stronglyMeasurable_bot_iff.mp hφ₁
  refine ⟨a, ?_⟩
  norm_num [martingaleTransform_real, stock, ha]

private theorem mean_gain_of_symmetric {Q : Measure (Fin 3)} [IsProbabilityMeasure Q]
    (hs : Q.real {0} = Q.real {2}) (k : Fin 3 → ℝ) (hk : k ∈ 𝒢) :
    (∫ ω, k ω ∂Q) = 0 := by
  obtain ⟨a, ha, hb, hc⟩ := gain_coordinates k hk
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [smul_eq_mul, ha, hb, hc, hs]
  ring

private theorem physical_prices_gains :
    (fun ω ↦ physical.real {ω}) ∈ pricingProbVectorsForGains 𝒢 :=
  real_singleton_mem_pricingProbVectorsForGains_iff.2
    (mean_gain_of_symmetric (by simp only [physical_real_singleton]; norm_num [weights]))

private theorem physical_weights_pos (ω : Fin 3) : 0 < physical.real {ω} := by
  rw [physical_real_singleton]
  exact weights_pos ω

private theorem physical_isEMM :
    IsEMM (Filtration.twoStep (Fin 3)) physical stock 1 physical :=
  (isEMM_iff_integral_tradedGainsSubmodule_eq_zero (fun t _ ↦ stock_adapted t)
    ⟨inferInstance, .rfl, .rfl⟩).2
    (real_singleton_mem_pricingProbVectorsForGains_iff.1 physical_prices_gains)

private theorem hopt (γ : ℝ) (hγ : 0 < γ) (H : Fin 3 → ℝ) (hH : H 0 = H 2) :
    IsLeast ((fun g ↦ entropicRisk (H - g) physical γ) '' entropicHedgeDomain physical 𝒢 H γ)
      (entropicRisk H physical γ) := by
  let R := physical.tilted fun ω ↦ γ * (H - (0 : Fin 3 → ℝ)) ω
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_tilted (by exact Integrable.of_finite)
  have hs : R.real {0} = R.real {2} := by
    change (physical.tilted fun ω ↦ γ * (H - (0 : Fin 3 → ℝ)) ω).real {0} =
      (physical.tilted fun ω ↦ γ * (H - (0 : Fin 3 → ℝ)) ω).real {2}
    rw [real_singleton_tilted, real_singleton_tilted]
    simp only [sub_zero, physical_real_singleton, hH]
    norm_num [weights]
  obtain ⟨_, _, hmin, _⟩ := exponentialHedge_duality_of_tilt (P := physical) (G := 𝒢)
    (g := 0) hγ ⟨Submodule.zero_mem 𝒢, Integrable.of_finite⟩ Integrable.of_finite
    (fun k hk ↦ ⟨Integrable.of_finite, mean_gain_of_symmetric hs k hk⟩)
  simpa only [sub_zero] using hmin

private theorem isLeast_optimizedRisk {γ : ℝ} (hγ : 0 < γ) (H : Fin 3 → ℝ) (hH : H 0 = H 2) :
    IsLeast ((fun g ↦ entropicRisk (H - g) physical γ) '' entropicHedgeDomain physical 𝒢 H γ)
      (hedgedEntropicRisk physical 𝒢 H γ) := by
  rw [hedgedEntropicRisk, (hopt γ hγ H hH).csInf_eq]
  exact hopt γ hγ H hH

private theorem digital_exp_moment (γ : ℝ) :
    ∫ ω, exp (γ * digital ω) ∂physical = (1 + exp γ) / 2 := by
  rw [physical, Measure.integral_ofWeights (hp := fun i _ ↦ (weights_pos i).le),
    Fin.sum_univ_three]
  norm_num [digital, weights]
  ring

private theorem digital_optimized_risk {γ : ℝ} (hγ : 0 < γ) :
    hedgedEntropicRisk physical 𝒢 digital γ = γ⁻¹ * log ((1 + exp γ) / 2) := by
  rw [hedgedEntropicRisk, (hopt γ hγ digital (by simp [digital])).csInf_eq,
    entropicRisk, digital_exp_moment]

/-- The ask for the unspanned digital is the stated logarithmic function of risk aversion. -/
theorem middle_digital_ask {γ : ℝ} (hγ : 0 < γ) :
    exponentialSellerPrice physical 𝒢 digital γ = γ⁻¹ * log ((1 + exp γ) / 2) := by
  have hzero : hedgedEntropicRisk physical 𝒢 0 γ = 0 := by
    rw [hedgedEntropicRisk, (hopt γ hγ 0 rfl).csInf_eq]
    simp [entropicRisk]
  rw [exponentialSellerPrice, hzero, sub_zero, digital_optimized_risk hγ]

/-- At risk aversion `log 4`, the exponential tilt of the physical law by the unhedged digital
is an equivalent martingale law. It gives the unchanged stock probability `4/5`, against the
physical `1/2`, and the digital's expectation under it, less the entropy penalty, equals the
digital's optimized entropic risk. -/
theorem middle_digital_dual_raises_probability :
    let R := physical.tilted fun ω ↦ log 4 * digital ω
    IsEMM (Filtration.twoStep (Fin 3)) physical stock 1 R ∧ R.real {1} = 4 / 5 ∧
      (∫ ω, digital ω ∂R) - (log 4)⁻¹ * (klDiv R physical).toReal =
        hedgedEntropicRisk physical 𝒢 digital (log 4) := by
  intro R
  have hγ : 0 < log 4 := log_pos (by norm_num)
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_tilted Integrable.of_finite
  have htilt : (physical.tilted fun ω ↦ log 4 * (digital - (0 : Fin 3 → ℝ)) ω) = R := by
    simp only [sub_zero, R]
  have hs : R.real {0} = R.real {2} := by
    simp only [R, real_singleton_tilted, physical_real_singleton]
    norm_num [weights, digital]
  have hFair : ∀ k ∈ 𝒢, Integrable k R ∧ (∫ ω, k ω ∂R) = 0 :=
    fun k hk ↦ ⟨Integrable.of_finite, mean_gain_of_symmetric hs k hk⟩
  rw [← htilt] at hFair
  have h := (exponentialHedge_duality_of_tilt (P := physical) (G := 𝒢) (H := digital) (g := 0)
    hγ ⟨Submodule.zero_mem 𝒢, Integrable.of_finite⟩ Integrable.of_finite hFair).2.1
  rw [htilt] at h hFair
  refine ⟨?_, ?_, h⟩
  · exact (isEMM_iff_integral_tradedGainsSubmodule_eq_zero (fun t _ ↦ stock_adapted t)
      ⟨hR, tilted_absolutelyContinuous _ _,
        absolutelyContinuous_tilted Integrable.of_finite⟩).2 fun k hk ↦ (hFair k hk).2
  · simp only [R, real_singleton_tilted, digital_exp_moment, physical_real_singleton]
    norm_num [weights, digital, exp_log]

/-- Delivering the stock itself fixes both indifference prices at its time-zero quote. -/
theorem stock_delivery_bid_and_ask {γ : ℝ} (hγ : 0 < γ) :
    exponentialBuyerPrice physical 𝒢 (stock 1) γ = 2 ∧
      exponentialSellerPrice physical 𝒢 (stock 1) γ = 2 := by
  have hg : martingaleTransform (fun _ _ ↦ (1 : ℝ)) stock 1 ∈ 𝒢 :=
    martingaleTransform_mem_tradedGains (fun _ _ ↦ stronglyMeasurable_const)
      ⟨1, fun _ _ _ ↦ by simp⟩
  have hrep : stock 1 ∈ wealthsFromGains 𝒢 2 := by
    refine mem_wealthsFromGains_iff.2 ⟨_, hg, ?_⟩
    funext ω
    simp [martingaleTransform_real, stock]
  exact exponentialIndifferencePrices_of_mem_wealthsFromGains
    physical_fullSupport physical_prices_gains physical_weights_pos hγ hrep

/-- The seller charging the logarithmic ask preserves the optimal utility of keeping
the initial cash and declining the digital, which is `-exp (-γ * x)`. -/
theorem middle_digital_equalized_utility {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    IsGreatest ((fun g ↦ ∫ ω, caraUtility γ
        (x + (γ⁻¹ * log ((1 + exp γ) / 2)) + g ω - digital ω) ∂physical) ''
      entropicHedgeDomain physical 𝒢 digital γ) (-exp (-γ * x)) ∧
    IsGreatest ((fun g ↦ ∫ ω, caraUtility γ (x + g ω) ∂physical) ''
      entropicHedgeDomain physical 𝒢 0 γ) (-exp (-γ * x)) := by
  have hH := isLeast_optimizedRisk hγ digital (by simp [digital])
  have h0 : IsLeast ((fun g ↦ entropicRisk (-g) physical γ) ''
      entropicHedgeDomain physical 𝒢 0 γ) (hedgedEntropicRisk physical 𝒢 0 γ) := by
    simpa only [zero_sub] using isLeast_optimizedRisk hγ 0 rfl
  have hz : hedgedEntropicRisk physical 𝒢 0 γ = 0 := by
    rw [hedgedEntropicRisk, (hopt γ hγ 0 rfl).csInf_eq]
    simp [entropicRisk]
  have h := isGreatest_caraUtility_of_isLeast_hedgedEntropicRisk hγ x (H := 0)
    (by simpa only [zero_sub] using h0)
  have hey : γ * (0 - x) = -γ * x := by ring
  rw [hz, hey] at h
  simp only [Pi.zero_apply, sub_zero] at h
  obtain ⟨u, hwith, hwithout⟩ := (eq_exponentialSellerPrice_iff (x := x) hγ hH h0).1
    (middle_digital_ask hγ).symm
  exact ⟨by rwa [(hwithout.unique h)] at hwith, h⟩

/-- With cash `x` and the unpriced digital liability, terminal wealth `x - digital`, obtained by
holding no stock, is feasible and optimal, and it is the only optimal terminal wealth. -/
theorem middle_digital_optimal_wealth {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    let feasible := {W : Fin 3 → ℝ | W + digital ∈ wealthsFromGains 𝒢 x}
    (fun ω ↦ x - digital ω) ∈ feasible ∧
      IsMaxOn (fun W ↦ ∫ ω, caraUtility γ (W ω) ∂physical) feasible (fun ω ↦ x - digital ω) ∧
      ∀ W ∈ feasible, IsMaxOn (fun W ↦ ∫ ω, caraUtility γ (W ω) ∂physical) feasible W →
        W = fun ω ↦ x - digital ω := by
  intro feasible
  have hmem : (fun ω ↦ x - digital ω) ∈ feasible := by
    change (fun ω ↦ x - digital ω) + digital ∈ wealthsFromGains 𝒢 x
    refine mem_wealthsFromGains_iff.2 ⟨0, Submodule.zero_mem _, funext fun ω ↦ ?_⟩
    simp
  have hval : (∫ ω, caraUtility γ (x - digital ω) ∂physical) =
      -exp (γ * (hedgedEntropicRisk physical 𝒢 digital γ - x)) := by
    have hu (ω : Fin 3) :
        caraUtility γ (x - digital ω) = -(exp (-γ * x) * exp (γ * digital ω)) := by
      rw [caraUtility, ← exp_add]
      ring_nf
    simp_rw [hu]
    rw [integral_neg, integral_const_mul, digital_exp_moment, digital_optimized_risk hγ, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, exp_sub, exp_log (by positivity),
      neg_mul, exp_neg, inv_mul_eq_div]
  have hmax : IsMaxOn (fun W ↦ ∫ ω, caraUtility γ (W ω) ∂physical) feasible
      (fun ω ↦ x - digital ω) := by
    intro W hW
    change W + digital ∈ wealthsFromGains 𝒢 x at hW
    obtain ⟨g, hg, he⟩ := mem_wealthsFromGains_iff.1 hW
    have hWg : W = fun ω ↦ x + g ω - digital ω := funext fun ω ↦ by
      have h := congrFun he ω
      simp only [Pi.add_apply] at h
      linarith
    change (∫ ω, caraUtility γ (W ω) ∂physical) ≤ ∫ ω, caraUtility γ (x - digital ω) ∂physical
    rw [hval, hWg]
    exact (isGreatest_caraUtility_of_isLeast_hedgedEntropicRisk hγ x
      (isLeast_optimizedRisk hγ digital (by simp [digital]))).2
      ⟨g, ⟨hg, Integrable.of_finite⟩, rfl⟩
  refine ⟨hmem, hmax, fun W hW hWmax ↦ ?_⟩
  exact (existsUnique_max_caraUtility_wealth_of_finite physical_fullSupport physical_prices_gains
    physical_weights_pos hγ x digital).unique ⟨hW, hWmax⟩ ⟨hmem, hmax⟩

/-- The ask for `a` units of the digital has the same form with the exponent multiplied
by `a`. -/
theorem middle_digital_bulk_ask {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    exponentialSellerPrice physical 𝒢 (a • digital) γ =
      γ⁻¹ * log ((1 + exp (a * γ)) / 2) := by
  rw [exponentialSellerPrice_smul ha, middle_digital_ask (mul_pos ha hγ)]
  field_simp

private theorem digital_superhedge : superhedgingPriceForGains 𝒢 digital = 1 := by
  unfold superhedgingPriceForGains
  apply IsLeast.csInf_eq
  refine ⟨⟨0, Submodule.zero_mem 𝒢, fun ω ↦ ?_⟩, ?_⟩
  · fin_cases ω <;> norm_num [digital]
  · rintro x ⟨g, hg, hdom⟩
    obtain ⟨_, _, hmid, _⟩ := gain_coordinates g hg
    simpa only [hmid, add_zero, digital, Matrix.cons_val_one, Matrix.cons_val_zero] using hdom 1

private theorem digital_reverse_superhedge : superhedgingPriceForGains 𝒢 (-digital) = 0 := by
  unfold superhedgingPriceForGains
  apply IsLeast.csInf_eq
  refine ⟨⟨0, Submodule.zero_mem 𝒢, fun ω ↦ ?_⟩, ?_⟩
  · fin_cases ω <;> norm_num [digital]
  · rintro x ⟨g, hg, hdom⟩
    obtain ⟨a, hlo, _, hhi⟩ := gain_coordinates g hg
    have hl := hdom 0
    have hh := hdom 2
    norm_num [digital, hlo, hhi] at hl hh
    linarith

/-- With extreme risk aversion the parties' prices approach 0 and 1, the exact
subhedging and superhedging values of the digital. -/
theorem middle_digital_indifferencePrices_high_aversion :
    Tendsto (fun γ ↦ exponentialBuyerPrice physical 𝒢 digital γ) atTop (𝓝 0) ∧
      Tendsto (fun γ ↦ exponentialSellerPrice physical 𝒢 digital γ) atTop (𝓝 1) :=
  ⟨by simpa only [digital_reverse_superhedge, neg_zero] using
      tendsto_exponentialBuyerPrice_atTop (H := digital)
        physical_fullSupport physical_prices_gains physical_weights_pos,
    by simpa only [digital_superhedge] using
      tendsto_exponentialSellerPrice_atTop (H := digital)
        physical_fullSupport physical_prices_gains physical_weights_pos⟩

private theorem physical_entropy_minimizer (R : Measure (Fin 3))
    (hR : R ∈ finiteEntropyPricingMeasuresForGains physical 𝒢)
    (hRmin : IsMinOn (fun Q ↦ (klDiv Q physical).toReal)
      (finiteEntropyPricingMeasuresForGains physical 𝒢) R) : R = physical := by
  obtain ⟨Q, ⟨_, _⟩, hQunique⟩ := existsUnique_minimumEntropyPricingMeasure_of_finite
    physical_fullSupport physical_prices_gains physical_weights_pos
  have hp : physical ∈ finiteEntropyPricingMeasuresForGains physical 𝒢 :=
    ⟨inferInstance, by simp, fun k hk ↦
      ⟨Integrable.of_finite, real_singleton_mem_pricingProbVectorsForGains_iff.1
        physical_prices_gains k hk⟩⟩
  have hmin : IsMinOn (fun Q ↦ (klDiv Q physical).toReal)
      (finiteEntropyPricingMeasuresForGains physical 𝒢) physical := by
    intro Q _
    change (klDiv physical physical).toReal ≤ (klDiv Q physical).toReal
    simp
  exact (hQunique R ⟨hR, hRmin⟩).trans (hQunique physical ⟨hp, hmin⟩).symm

/-- At vanishing risk aversion both prices converge to one half, the physical
probability that the stock finishes unchanged. -/
theorem middle_digital_indifferencePrices_low_aversion :
    Tendsto (fun γ ↦ exponentialBuyerPrice physical 𝒢 digital γ) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun γ ↦ exponentialSellerPrice physical 𝒢 digital γ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨R, hR, hRmin, hlim⟩ := exists_tendsto_exponentialIndifferencePrices_zero
    physical_fullSupport physical_prices_gains physical_weights_pos
  rw [physical_entropy_minimizer R hR hRmin] at hlim
  have he : (∫ ω, digital ω ∂physical) = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    norm_num [digital, physical_real_singleton, weights]
  simpa only [he] using hlim digital

end MathFinLib.Examples.ExponentialIndifference
