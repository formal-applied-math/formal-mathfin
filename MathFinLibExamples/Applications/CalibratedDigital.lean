/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A label-contingent digital with a quoted stock marginal

In this illustrative six-state market the initial label is public and the terminal stock can
be one, two or three at either label. A customer wants one unit of cash only when the label
is true and the stock finishes at three. Without option quotes its range of equivalent
martingale expectations is `(0, 1/2)`. When the market quotes all stock digitals from the
marginal `(1/8, 3/4, 1/8)`, the range is `(0, 1/8)`. A digital covering both labels at stock
price three superhedges the customer's claim. With exponential preferences its seller's
indifference price is strictly inside the calibrated interval for every positive risk aversion.

The stock prices, physical probabilities, and quotes are illustrative, in numéraire units.
The terminal index is the only uncertainty after the initial label is observed. The endpoints
are suprema or infima of prices under laws equivalent to the given physical measure.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.4.
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal Semistatic
  Portfolios*][NutzWieselZhao2023], equations (1.2) and (1.4)–(1.5)

## Tags

semistatic hedging, marginal calibration, superhedging, exponential indifference price,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.CalibratedDigital

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Public initial label and terminal stock index. -/
abbrev State := Bool × Fin 3

/-- Date zero reveals the label. Date one reveals the entire state. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace State) where
  seq n := if n = 0 then MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance
    else inferInstance
  mono' i j hij := by
    obtain rfl | hj := eq_or_ne j 0
    · have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      subst i
      exact le_rfl
    · by_cases hi : i = 0
      · simpa [hi, hj] using (measurable_fst : Measurable (Prod.fst : State → Bool)).comap_le
      · simp [hi, hj]
  le' n := by
    by_cases hn : n = 0
    · simpa [hn] using (measurable_fst : Measurable (Prod.fst : State → Bool)).comap_le
    · simp [hn]

/-- The terminal stock prices are one, two and three. -/
noncomputable def terminalLevel (j : Fin 3) : ℝ := (j.val : ℝ) + 1

/-- The stock costs two initially at both labels. -/
noncomputable def stock (n : ℕ) (ω : State) : ℝ := if n = 0 then 2 else terminalLevel ω.2

/-- The claim pays when the label is true and the stock finishes at three. -/
noncomputable def claim (ω : State) : ℝ := if ω.1 = true ∧ ω.2 = 2 then 1 else 0

private theorem stock_adapted (n : ℕ) : StronglyMeasurable[information n] (stock n) := by
  cases n with
  | zero => exact stronglyMeasurable_const
  | succ n =>
    change StronglyMeasurable (stock (n + 1))
    exact (measurable_of_finite _).stronglyMeasurable

private theorem holding_eq_on_label {f : State → ℝ} (hf : StronglyMeasurable[information 0] f)
    (s : Bool) (j : Fin 3) : f (s, j) = f (s, 0) := by
  have hm := hf.measurable (measurableSet_singleton (f (s, 0)))
  obtain ⟨A, _, hA⟩ := MeasurableSpace.measurableSet_comap.mp hm
  have he (i : Fin 3) : (s ∈ A) = (f (s, i) ∈ ({f (s, 0)} : Set ℝ)) := by
    simpa only [Set.mem_preimage] using congrArg (fun B : Set State ↦ (s, i) ∈ B) hA
  exact Set.mem_singleton_iff.mp ((he j).mp ((he 0).mpr (Set.mem_singleton _)))

/-- The label probabilities are `t` and `1 - t`, with extreme masses `a` and `b` per label. -/
noncomputable def weight (t a b : ℝ) (ω : State) : ℝ :=
  if ω.2 = 1 then (if ω.1 then t - 2 * a else 1 - t - 2 * b)
  else if ω.1 then a else b

/-- The law of the six states with the specified label and extreme-state weights. -/
noncomputable def law (t a b : ℝ) : Measure State :=
  Measure.ofWeights Finset.univ (weight t a b)

private theorem weight_sum (t a b : ℝ) : ∑ ω : State, weight t a b ω = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Fin.sum_univ_three, weight]
  ring

private theorem weight_pos {t a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hta : 2 * a < t) (htb : 2 * b < 1 - t) (ω : State) : 0 < weight t a b ω := by
  rcases ω with ⟨label, j⟩
  cases label <;> fin_cases j <;> norm_num [weight] <;> linarith

private theorem law_probability {t a b : ℝ} (h : ∀ ω, 0 ≤ weight t a b ω) :
    IsProbabilityMeasure (law t a b) :=
  Measure.isProbabilityMeasure_ofWeights (fun ω _ ↦ h ω) (weight_sum t a b)

/-- The physical law allocates one half to each label and one eighth to each extreme
state within a label. -/
noncomputable def physical : Measure State := law (1 / 2) (1 / 8) (1 / 8)

private theorem physical_weight_pos (ω : State) : 0 < weight (1 / 2) (1 / 8) (1 / 8) ω :=
  weight_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) ω

noncomputable instance : IsProbabilityMeasure physical :=
  law_probability (fun ω ↦ (physical_weight_pos ω).le)

private theorem physical_fullSupport (ω : State) : 0 < physical {ω} := by
  rw [physical, law, Measure.ofWeights_singleton, ENNReal.ofReal_pos]
  exact physical_weight_pos ω

private theorem law_emm {t a b : ℝ} (h : ∀ ω, 0 < weight t a b ω) :
    IsEMM information physical stock 1 (law t a b) := by
  have := law_probability (fun ω ↦ (h ω).le)
  refine ⟨⟨this, Measure.ofWeights_absolutelyContinuous_of_pos physical_weight_pos,
    Measure.ofWeights_absolutelyContinuous_of_pos h⟩, ?_⟩
  apply martingale_min_of_integral_tradedGainsSubmodule_eq_zero (fun n _ ↦ stock_adapted n)
  rintro g ⟨φ, hφ, _, rfl⟩
  have he := holding_eq_on_label (hφ 0 Nat.zero_lt_one)
  rw [law, Measure.integral_ofWeights _ (fun ω _ ↦ (h ω).le), Fintype.sum_prod_type,
    Fintype.sum_bool]
  norm_num [Fin.sum_univ_three, martingaleTransform_real, stock, terminalLevel, weight, he]

/-- The quote assigns the middle price three quarters and each extreme one eighth. -/
noncomputable def quotedWeight (x : ℝ) : ℝ := if x = 2 then 3 / 4 else 1 / 8

/-- The marginal quotes place one eighth at each extreme stock price. -/
noncomputable def quotedLaw : Measure ℝ := Measure.ofWeights {1, 2, 3} quotedWeight

noncomputable instance : IsProbabilityMeasure quotedLaw := by
  refine Measure.isProbabilityMeasure_ofWeights (fun x _ ↦ ?_) ?_
  · simp only [quotedWeight]
    split_ifs <;> norm_num
  · norm_num [Finset.sum_insert, quotedWeight]

private theorem integral_quotedLaw (f : ℝ → ℝ) :
    (∫ x, f x ∂quotedLaw) = (1 / 8) * f 1 + (3 / 4) * f 2 + (1 / 8) * f 3 := by
  rw [quotedLaw, Measure.integral_ofWeights]
  · norm_num [Finset.sum_insert, quotedWeight]
    ring
  · intro x _
    simp only [quotedWeight]
    split_ifs <;> norm_num

private theorem integral_stock_of_law {t a b : ℝ} (h : ∀ ω, 0 ≤ weight t a b ω) (f : ℝ → ℝ) :
    (∫ ω, f (stock 1 ω) ∂law t a b) =
      (a + b) * f 1 + (1 - 2 * (a + b)) * f 2 + (a + b) * f 3 := by
  rw [law, Measure.integral_ofWeights _ (fun ω _ ↦ h ω), Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Fin.sum_univ_three, stock, terminalLevel, weight]
  ring

private theorem law_calibrated {t a b : ℝ} (h : ∀ ω, 0 < weight t a b ω) (hab : a + b = 1 / 8) :
    law t a b ∈ calibratedMartingaleMeasures information physical stock quotedLaw := by
  have := law_probability (fun ω ↦ (h ω).le)
  refine ⟨law_emm h, (map_eq_iff_integral_terminalIndicator (measurable_of_finite _)).mpr
    fun A ↦ ?_⟩
  change (∫ ω, A.1.indicator (1 : ℝ → ℝ) (stock 1 ω) ∂law t a b) = _
  rw [integral_stock_of_law (fun ω ↦ (h ω).le), ← integral_indicator_one A.2,
    integral_quotedLaw, hab]
  norm_num

/-- The symmetric law with one sixteenth per extreme state meets the full marginal. -/
theorem calibrated_example :
    law (1 / 2) (1 / 16) (1 / 16) ∈ calibratedMartingaleMeasures information physical stock
      quotedLaw :=
  law_calibrated (weight_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

/-- The claim singles out exactly one of the six terminal states. -/
theorem integral_claim (R : Measure State) [IsFiniteMeasure R] :
    (∫ ω, claim ω ∂R) = R.real {(true, 2)} := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Fin.sum_univ_three, claim, smul_eq_mul]

/-- The high-stock event, shared by the two initial labels. -/
def high : {s : Set ℝ // MeasurableSet s} := ⟨{3}, measurableSet_singleton 3⟩

private theorem high_quote : quotedLaw.real high.1 = 1 / 8 := by
  rw [← integral_indicator_one high.2, integral_quotedLaw]
  norm_num [high]

private theorem integral_high (R : Measure State) [IsFiniteMeasure R] :
    (∫ ω, terminalIndicator (stock 1) high ω ∂R) =
      R.real {(true, 2)} + R.real {(false, 2)} := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Fin.sum_univ_three, terminalIndicator, stock, terminalLevel, high, smul_eq_mul]

private theorem value_law {t a b : ℝ} (h : ∀ ω, 0 < weight t a b ω) :
    (∫ ω, claim ω ∂law t a b) = a := by
  have := law_probability (fun ω ↦ (h ω).le)
  rw [integral_claim, measureReal_def, law, Measure.ofWeights_singleton,
    ENNReal.toReal_ofReal (h (true, 2)).le]
  norm_num [weight]

/-- With the quoted marginal, the two label-specific high-state masses sum to one
eighth. Every interior split is realized by a strictly positive pricing law. -/
theorem calibrated_price_interval :
    (fun R ↦ ∫ ω, claim ω ∂R) ''
        calibratedMartingaleMeasures information physical stock quotedLaw =
      Set.Ioo 0 (1 / 8) := by
  ext x
  constructor
  · rintro ⟨R, hR, rfl⟩
    have := hR.1.isProb
    have hhigh := (map_eq_iff_integral_terminalIndicator
      (X := stock 1) (measurable_of_finite _)).mp hR.2 high
    rw [integral_high, high_quote] at hhigh
    change (∫ ω, claim ω ∂R) ∈ Set.Ioo 0 (1 / 8)
    rw [integral_claim]
    exact ⟨hR.1.positive_state_weights physical_fullSupport (true, 2),
      by linarith [hR.1.positive_state_weights physical_fullSupport (false, 2)]⟩
  · intro hx
    have hx' : 0 < x ∧ x < (1 : ℝ) / 8 := hx
    have h := weight_pos (t := 1 / 2) (a := x) (b := 1 / 8 - x) hx'.1
      (by linarith [hx'.2]) (by linarith [hx'.2]) (by linarith [hx'.1])
    exact ⟨law (1 / 2) x (1 / 8 - x), law_calibrated h (by ring), value_law h⟩

/-- With no static quotes, equivalent martingale prices fill the larger interval.
The pricing law can allocate nearly all its mass to the true label. -/
theorem dynamic_price_interval :
    emmPriceRange information physical stock 1 claim = Set.Ioo 0 (1 / 2) := by
  ext x
  constructor
  · rintro ⟨R, hR, rfl⟩
    have hR : IsEMM information physical stock 1 R := hR
    have := hR.isProb
    have hzero := hR.integral_martingaleTransform (φ := fun _ _ ↦ (1 : ℝ))
      (fun _ _ ↦ stronglyMeasurable_const) ⟨1, fun _ _ _ ↦ by norm_num⟩
    rw [integral_fintype Integrable.of_finite] at hzero
    have hsum : ∑ ω : State, R.real {ω} = 1 :=
      (sum_measureReal_singleton Finset.univ).trans (by simp)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three] at hsum
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
      martingaleTransform_real, stock, terminalLevel, smul_eq_mul] at hzero
    change (∫ ω, claim ω ∂R) ∈ Set.Ioo 0 (1 / 2)
    rw [integral_claim]
    exact ⟨hR.positive_state_weights physical_fullSupport (true, 2),
      by linarith [hR.positive_state_weights physical_fullSupport (false, 2),
        measureReal_nonneg (μ := R) (s := {(false, (1 : Fin 3))}),
        measureReal_nonneg (μ := R) (s := {(true, (1 : Fin 3))})]⟩
  · intro hx
    have hx' : 0 < x ∧ x < (1 : ℝ) / 2 := hx
    let t := x + 1 / 2
    let b := (1 - t) / 4
    have h := weight_pos (t := t) (a := x) (b := b) hx'.1
      (by dsimp [b, t]; linarith [hx'.2]) (by dsimp [t]; linarith [hx'.2])
      (by dsimp [b, t]; linarith [hx'.2])
    exact ⟨law t x b, law_emm h, value_law h⟩

/-- An equivalent martingale law giving one quarter for the contingent digital
cannot match the terminal marginal. -/
theorem uncalibrated_quarter :
    ∃ R, IsEMM information physical stock 1 R ∧
      R ∉ calibratedMartingaleMeasures information physical stock quotedLaw ∧
      (∫ ω, claim ω ∂R) = 1 / 4 := by
  have h : (1 / 4 : ℝ) ∈ emmPriceRange information physical stock 1 claim := by
    rw [dynamic_price_interval]
    norm_num
  obtain ⟨R, hR, hvalue⟩ := h
  refine ⟨R, hR, fun hC ↦ ?_, hvalue⟩
  have h' : (1 / 4 : ℝ) ∈ (fun R ↦ ∫ ω, claim ω ∂R) ''
      calibratedMartingaleMeasures information physical stock quotedLaw := ⟨R, hC, hvalue⟩
  rw [calibrated_price_interval] at h'
  norm_num at h'


/-- If the high digital were free, the stock and that single quote would admit an arbitrage. -/
theorem free_highDigital_has_arbitrage :
    ∃ g ∈ quotedGainsSubmodule information stock 1
      (fun _ : Unit ↦ terminalIndicator (stock 1) high) (fun _ ↦ 0),
      0 ≤ᵐ[physical] g ∧ ¬g =ᵐ[physical] 0 := by
  by_contra habs
  have hNA (g : State → ℝ)
      (hg : g ∈ quotedGainsSubmodule information stock 1
        (fun _ : Unit ↦ terminalIndicator (stock 1) high) (fun _ ↦ 0))
      (hge : 0 ≤ᵐ[physical] g) : g =ᵐ[physical] 0 := by
    by_contra hz
    exact habs ⟨g, hg, hge, hz⟩
  obtain ⟨R, hR⟩ := (ftap_finite_quotedGains (fun n _ ↦ stock_adapted n)
    physical_fullSupport).mp hNA
  have := hR.1.isProb
  have hvalue := (hR.2 ()).2
  change (∫ ω, terminalIndicator (stock 1) high ω ∂R) = 0 at hvalue
  rw [integral_high] at hvalue
  exact (add_pos (hR.1.positive_state_weights physical_fullSupport (true, 2))
    (hR.1.positive_state_weights physical_fullSupport (false, 2))).ne' hvalue

/-- The market admits no semistatic arbitrage at the quoted terminal law. -/
theorem quote_noArbitrage : NoSemistaticArbitrage information physical stock quotedLaw := by
  apply (noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite
    (fun n _ ↦ stock_adapted n) physical_fullSupport).mpr
  rw [finiteEntropyCalibratedMartingaleMeasures_eq_of_finite physical_fullSupport]
  exact ⟨_, calibrated_example⟩

/-- One eighth is the least cash capital of a semistatic superhedge of the contingent digital. -/
theorem calibrated_hedge_capital :
    IsLeast {x | ∃ ψ : SemistaticStrategy State, ψ.Admissible information quotedLaw ∧
      ∀ ω, claim ω ≤ x + ψ.gain stock quotedLaw ω} (1 / 8) := by
  have h := semistaticSuperhedging_isLeast physical_fullSupport calibrated_example claim
  rw [calibrated_price_interval, csSup_Ioo (by norm_num : (0 : ℝ) < 1 / 8)] at h
  exact h


/-- Purchase one high digital and hold no stock. -/
noncomputable def highHedge : SemistaticStrategy State := ⟨0, high.1.indicator 1⟩

/-- Buying the high digital at its quote actually attains the least hedge capital. -/
theorem highHedge_attains :
    highHedge.Admissible information quotedLaw ∧
      ∀ ω, claim ω ≤ (1 / 8 : ℝ) + highHedge.gain stock quotedLaw ω := by
  have hcost : (∫ y, highHedge.payoff y ∂quotedLaw) = 1 / 8 :=
    (integral_indicator_one high.2).trans high_quote
  refine ⟨⟨stronglyMeasurable_zero, ⟨0, fun _ ↦ by simp [highHedge]⟩,
    measurable_one.indicator high.2, (integrable_const (1 : ℝ)).indicator high.2⟩, ?_⟩
  rintro ⟨b, j⟩
  unfold SemistaticStrategy.gain
  rw [hcost, martingaleTransform_real]
  cases b <;> fin_cases j <;>
    norm_num [highHedge, high, stock, terminalLevel, claim]

/-- The stock-only hedge needs four times as much cash as the semistatic hedge. -/
theorem stock_only_hedge_capital :
    dynamicSuperhedgingPrice information stock 1 claim = 1 / 2 := by
  have h := dynamicSuperhedgingPrice_isLUB_emmPriceRange physical_fullSupport
    (law_emm physical_weight_pos) claim
  rw [dynamic_price_interval] at h
  exact (h.csSup_eq ⟨1 / 4, by norm_num⟩).symm.trans (csSup_Ioo (by norm_num))

/-- The seller's indifference price of the label-contingent digital is strictly
inside the interval of calibrated equivalent-martingale expectations. -/
theorem indifference_price_inside_calibrated_interval {γ : ℝ} (hγ : 0 < γ) :
    exponentialSellerPrice physical (terminalMarginalGains information stock quotedLaw) claim γ ∈
      Set.Ioo 0 (1 / 8) := by
  obtain ⟨R₀, hR₀, hmin, hvalue⟩ := exponentialSellerPrice_isGreatest_calibrated
    physical_fullSupport calibrated_example hγ claim
  have hinside {R : Measure State}
      (hR : R ∈ finiteEntropyCalibratedMartingaleMeasures information physical stock quotedLaw) :
      (∫ ω, claim ω ∂R) ∈ Set.Ioo 0 (1 / 8) := by
    rw [← calibrated_price_interval]
    exact ⟨R, hR.1, rfl⟩
  obtain ⟨R, hR, hr⟩ := hvalue.1
  have hzero : (∫ ω, claim ω ∂R₀) ≤ _ := hvalue.2 ⟨R₀, hR₀, by simp⟩
  refine ⟨(hinside hR₀).1.trans_le hzero, ?_⟩
  have hp : 0 ≤ γ⁻¹ * ((klDiv R physical).toReal - (klDiv R₀ physical).toReal) :=
    mul_nonneg (inv_pos.mpr hγ).le (sub_nonneg.mpr (hmin hR))
  rw [← hr]
  exact (sub_le_self _ hp).trans_lt (hinside hR).2

/-- Charging the superhedge cost does not make the CARA seller indifferent to the
claim. Her indifference payment is strictly smaller. -/
theorem hedge_cost_exceeds_indifference_payment {γ : ℝ} (hγ : 0 < γ) :
    ¬∃ u, IsGreatest ((fun ψ : SemistaticStrategy State ↦
        ∫ ω, caraUtility γ (1 / 8 + ψ.gain stock quotedLaw ω - claim ω) ∂physical) ''
        {ψ | ψ.Admissible information quotedLaw}) u ∧
      IsGreatest ((fun ψ : SemistaticStrategy State ↦
        ∫ ω, caraUtility γ (ψ.gain stock quotedLaw ω) ∂physical) ''
        {ψ | ψ.Admissible information quotedLaw}) u := by
  intro h
  have he := (eq_exponentialSellerPrice_iff_semistatic (x := 0) (m := 1 / 8)
    physical_fullSupport calibrated_example hγ claim).mpr (by simpa only [zero_add] using h)
  exact (ne_of_lt (indifference_price_inside_calibrated_interval hγ).2) he.symm

end MathFinLib.Examples.CalibratedDigital
