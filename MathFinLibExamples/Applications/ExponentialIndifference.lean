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

/-- At risk aversion `log 4`, the dual optimizer assigns the digital strictly more
than its physical probability. The optimum is an equivalent martingale law. -/
theorem middle_digital_dual_raises_probability :
    ∃ (R : Measure (Fin 3)), IsEMM (Filtration.twoStep (Fin 3)) physical stock 1 R ∧
      1 / 2 < R.real {1} := by
  have hγ : 0 < log 4 := log_pos (by norm_num)
  obtain ⟨g, _, hR, _, hval, _⟩ := exponentialHedge_duality_tradedGains_of_finite hγ
    physical_fullSupport (fun t _ ↦ stock_adapted t) physical_isEMM.noArbitrage digital
  let R := physical.tilted fun ω ↦ log 4 * (digital - g) ω
  have hprob : IsProbabilityMeasure R := hR.isProb
  have hm : (∫ ω, digital ω ∂R) = R.real {1} := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    norm_num [digital]
  change (∫ ω, digital ω ∂R) -
    (log 4)⁻¹ * (klDiv R physical).toReal = hedgedEntropicRisk physical 𝒢 digital (log 4) at hval
  have hprice : 1 / 2 < hedgedEntropicRisk physical 𝒢 digital (log 4) := by
    rw [digital_optimized_risk hγ, exp_log (by norm_num : (0 : ℝ) < 4)]
    have hlog : log 4 < 2 * log ((1 + 4) / 2) := by
      have h := log_lt_log (by norm_num : (0 : ℝ) < 4)
        (by norm_num : (4 : ℝ) < ((1 + 4) / 2) ^ (2 : ℕ))
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    rw [inv_mul_eq_div, lt_div_iff₀ hγ]
    linarith
  refine ⟨R, hR, ?_⟩
  rw [hm] at hval
  linarith [mul_nonneg (inv_nonneg.2 hγ.le) (ENNReal.toReal_nonneg (a := klDiv R physical))]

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
the initial cash and declining the digital. -/
theorem middle_digital_equalized_utility {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    IsGreatest ((fun g ↦ ∫ ω, caraUtility γ
        (x + (γ⁻¹ * log ((1 + exp γ) / 2)) + g ω - digital ω) ∂physical) ''
      entropicHedgeDomain physical 𝒢 digital γ) (-exp (-γ * x)) := by
  have hH : IsLeast ((fun g ↦ entropicRisk (digital - g) physical γ) ''
      entropicHedgeDomain physical 𝒢 digital γ) (hedgedEntropicRisk physical 𝒢 digital γ) := by
    rw [hedgedEntropicRisk, (hopt γ hγ digital (by simp [digital])).csInf_eq]
    exact hopt γ hγ digital (by simp [digital])
  have h0 : IsLeast ((fun g ↦ entropicRisk (-g) physical γ) ''
      entropicHedgeDomain physical 𝒢 0 γ) (hedgedEntropicRisk physical 𝒢 0 γ) := by
    rw [hedgedEntropicRisk, (hopt γ hγ 0 rfl).csInf_eq]
    simpa only [zero_sub] using hopt γ hγ 0 rfl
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
  rwa [(hwithout.unique h)] at hwith

/-- With cash `x` and the unpriced digital liability, the unique optimal terminal wealth
in the middle state is `x - 1`, because the traded stock makes no gain there. -/
theorem middle_digital_wealth_at_unchanged_stock {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ∃! W, W + digital ∈ wealthsFromGains 𝒢 x ∧
      IsMaxOn (fun W ↦ ∫ ω, caraUtility γ (W ω) ∂physical)
        {W | W + digital ∈ wealthsFromGains 𝒢 x} W ∧ W 1 = x - 1 := by
  obtain ⟨W, ⟨hW, hWmax⟩, huniq⟩ := existsUnique_max_caraUtility_wealth_of_finite
    physical_fullSupport physical_prices_gains physical_weights_pos hγ x digital
  refine ⟨W, ⟨hW, hWmax, ?_⟩, fun V ⟨hV, hVmax, _⟩ ↦ huniq V ⟨hV, hVmax⟩⟩
  obtain ⟨g, hg, he⟩ := mem_wealthsFromGains_iff.1 hW
  obtain ⟨_, _, hmid, _⟩ := gain_coordinates g hg
  have h := congrFun he 1
  simp only [Pi.add_apply, hmid, add_zero] at h
  norm_num [digital] at h
  linarith

/-- The ask for `a` units of the digital has the same form with the exponent multiplied
by `a`. -/
theorem middle_digital_bulk_ask {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    exponentialSellerPrice physical 𝒢 (a • digital) γ =
      γ⁻¹ * log ((1 + exp (a * γ)) / 2) := by
  rw [exponentialSellerPrice_smul physical_fullSupport physical_prices_gains physical_weights_pos
    hγ ha, middle_digital_ask (mul_pos ha hγ)]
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
