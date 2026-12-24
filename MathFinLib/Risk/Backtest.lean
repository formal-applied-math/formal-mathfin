/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.BernoulliCount
public import MathFinLib.Risk.DiscreteVaR

/-!
# The backtest: exceptions of a value-at-risk forecast

A backtest watches a value-at-risk forecast over `n` days and counts the days on which the loss
exceeded the reported quantile. If the model is right, the exception probability is exactly the
tail level `1 − α` (`probability_of_exception`: the value-at-risk is the `α`-quantile of the
loss law, and the mass of `{X ≤ quantile μ α}` is `α` when the cdf is continuous), so under the
model's hypothesis the exception indicators are i.i.d. Bernoulli with parameter `1 − α`, and the
count of exceptions over `n` days has the binomial law `Bin(n, 1 − α)`
(`exceptionCount_binomial`). This is the count test a regulator reads: too many exceptions
raises the capital multiplier.

The second section records what splitting a position does to the two risk measures of the
same fixed notional, at the 95% level: at the two-half-bond position of `Risk/DiscreteVaR.lean`,
where value-at-risk jumps at the split (`finiteVaR_subadditivity_fails`), expected shortfall
falls — the split position's `51.6` is strictly below the single bond's `80`
(`finiteES_two_halves_lt_one_bond`), in the very window where the subadditivity of value-at-risk
fails.

## Main definitions

* none.

## Main results

* `probability_of_exception`: the loss exceeds the `α`-value-at-risk with probability `1 − α`
  when the loss cdf is continuous.
* `exceptionCount_binomial`: the count of i.i.d. exceptions with `true`-mass `1 − α` has the
  real binomial law `Bin(ℝ, n, 1 − α)`.
* `finiteES_one_bond_window`: the single bond's expected shortfall as a function of the level.
* `finiteES_two_halves`: at the 95% level the split position's expected shortfall is `258/5`.
* `finiteES_two_halves_lt_one_bond`: at the 95% level the split position's expected shortfall is
  strictly below the single bond's.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 24 §24.9 (the
  backtest; the count and its independence), §24.5 fig. 24.1 (expected shortfall falls as a
  fixed notional is split across independent names)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 20 §20.6
  thm 20.8 (the exception indicator is the tail of the probability-integral transform)
* [P. Kupiec, *Techniques for Verifying the Accuracy of Risk Measurement Models*][Kupiec1995]

## Tags

backtesting, value at risk, exceptions, exceedance count, expected shortfall, splitting,
diversification, MSC 91G70, MSC 62P05, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {α : ℝ} {X : Ω → ℝ}

/-! ### The exception probability -/

/-- **A loss exceeds its `α`-value-at-risk with probability `1 − α`**: when the loss cdf is
continuous, `{X > VaR_α}` carries exactly the tail mass `1 − α`, because value-at-risk is the
`α`-quantile of the loss law and the mass of `{X ≤ quantile μ α}` is `α`. Under the model's
hypothesis this is the binomial parameter of the exception indicators (thm 20.8 of the
reference: the exception indicator is the tail of the probability-integral transform). -/
theorem probability_of_exception (hX : Measurable X) (hF : Continuous (cdf (P.map X)))
    (hα : α ∈ Set.Ioo 0 1) :
    P.real (X ⁻¹' (Set.Ioi (valueAtRisk X P α))) = 1 - α := by
  have hcompl : X ⁻¹' (Set.Ioi (valueAtRisk X P α))
      = (X ⁻¹' (Set.Iic (valueAtRisk X P α)))ᶜ := by
    ext ω
    simp [Set.mem_compl_iff, not_le]
  have hmap : P.real (X ⁻¹' (Set.Iic (valueAtRisk X P α)))
      = cdf (P.map X) (valueAtRisk X P α) := by
    rw [measureReal_def, ← Measure.map_apply hX measurableSet_Iic, cdf_eq_real, measureReal_def]
  rw [hcompl, measureReal_compl (hX measurableSet_Iic), hmap,
    show valueAtRisk X P α = quantile (P.map X) α from rfl, cdf_quantile hF hα]
  simp

/-! ### The count of exceptions -/

/-- **The count test of a backtest.** If the exception indicators `e i` are independent with
`true`-mass `1 − α` (the model's own hypothesis, by `probability_of_exception`), the number of
exceptions over `n` days has the real binomial law `Bin(ℝ, n, 1 − α)`. -/
theorem exceptionCount_binomial {e : Fin n → Ω → Bool} (hα : α ∈ Set.Ioo 0 1)
    (he : ∀ i, Measurable (e i)) (hm : ∀ i, P.real ((e i) ⁻¹' {true}) = 1 - α)
    (hind : iIndepFun e P) :
    HasLaw (fun ω ↦ ((bernoulliCount e ω : ℕ) : ℝ))
      Bin(ℝ, n, ⟨1 - α, by
        obtain ⟨h1, h2⟩ := hα
        exact ⟨by linarith, by linarith⟩⟩) P := by
  have h1 : 0 < α := hα.1
  have h2 : α < 1 := hα.2
  have hpI : (1 - α) ∈ unitInterval := ⟨by linarith, by linarith⟩
  have hlaw : ∀ i : Fin n, P.map (e i) = Ber(true, false, ⟨1 - α, hpI⟩) :=
    fun i ↦ map_eq_bernoulliMeasure (he i) _ (hm i)
  have hcount : P.map (bernoulliCount e) = ProbabilityTheory.binomial n ⟨1 - α, hpI⟩ :=
    map_bernoulliCount_eq_binomial he hlaw hind
  have hc : Measurable ((Nat.cast : ℕ → ℝ) ∘ (bernoulliCount e)) :=
    (by fun_prop : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_bernoulliCount he)
  refine ⟨hc.aemeasurable, ?_⟩
  rw [show (fun ω ↦ ((bernoulliCount e ω : ℕ) : ℝ))
      = (Nat.cast : ℕ → ℝ) ∘ (bernoulliCount e) from rfl, ← Measure.map_map
      (by fun_prop : Measurable (Nat.cast : ℕ → ℝ)) (measurable_bernoulliCount he), hcount]

/-- The count of actual VaR exceedances for independent losses with continuous marginal CDFs
has the binomial law. Each day may have its own marginal loss distribution. -/
theorem valueAtRisk_exceptionCount_binomial {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hF : ∀ i, Continuous (cdf (P.map (X i))))
    (hind : iIndepFun X P) (hα : α ∈ Set.Ioo 0 1) :
    HasLaw (fun ω ↦ (bernoulliCount
      (fun i v ↦ if valueAtRisk (X i) P α < X i v then true else false) ω : ℝ))
      Bin(ℝ, n, ⟨1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩) P := by
  let g (i : Fin n) (v : ℝ) : Bool := if valueAtRisk (X i) P α < v then true else false
  have hg (i : Fin n) : Measurable (g i) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  apply exceptionCount_binomial (e := fun i ↦ g i ∘ X i) hα (fun i ↦ (hg i).comp (hX i)) _
    (hind.comp g hg)
  intro i
  convert probability_of_exception (hX i) (hF i) hα using 2
  ext ω
  simp [g, Set.mem_Ioi]

/-! ### Expected shortfall under splitting (the two half-bonds) -/

open DiscreteVaR

/-- The integral of a quantile that is constant `c` on the half-open window `(a, b]`. -/
private lemma integral_window {ι : Type*} [Fintype ι] (q : Convexity.StdSimplex ℝ ι)
    (L : ι → ℝ) {a b c : ℝ} (hab : a ≤ b) (h : ∀ v ∈ Set.Ioc a b, finiteVaR q L v = c) :
    IntervalIntegrable (finiteVaR q L) volume a b
      ∧ ∫ u in a..b, finiteVaR q L u = c * (b - a) := by
  have hae : finiteVaR q L =ᵐ[volume.restrict (Set.uIoc a b)] fun _ ↦ c :=
    Set.EqOn.aeEq_restrict (fun v hv ↦ by
      rw [uIoc_of_le hab] at hv
      exact h v hv) measurableSet_uIoc
  refine ⟨intervalIntegrable_const.congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict hae]
  simp
  ring

/-- The expected shortfall of the single bond as a function of the level `α ∈ (0, 1)`:
`4/(1−α)` on `α ≤ 24/25`, where the quantile is `0` on `(α, 24/25]` and `100` above, and `100`
itself once `α` passes the default mass. -/
theorem finiteES_one_bond_window (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    finiteES oneQ oneL α = if α ≤ 24 / 25 then 4 / (1 - α) else 100 := by
  rw [finiteES]
  split_ifs with hq
  · have hI1 := integral_window oneQ oneL (a := α) (b := 24 / 25) (c := 0) hq
      (fun v hv ↦ by
        obtain ⟨hv1, hv2⟩ := hv
        rw [finiteVaR_one_bond_window v (by linarith [hα0, hv1]) (by linarith [hv2, hα1])]
        split_ifs with hc
        · rfl
        · exact absurd hv2 hc)
    have hI2 := integral_window oneQ oneL (a := 24 / 25) (b := 1) (c := 100) (by norm_num)
      (fun v hv ↦ by
        obtain ⟨hv1, hv2⟩ := hv
        rw [finiteVaR_one_bond_window v (by linarith [hα0, hv1]) (by linarith [hv2, hα1])]
        split_ifs with hc
        · exact absurd hc (not_le.2 hv1)
        · rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1.1 hI2.1, hI1.2, hI2.2]
    field_simp
    norm_num
  · rw [not_le] at hq
    have hI2 := integral_window oneQ oneL (a := α) (b := 1) (c := 100) (le_of_lt hα1)
      (fun v hv ↦ by
        obtain ⟨hv1, hv2⟩ := hv
        rw [finiteVaR_one_bond_window v (by linarith [hα0, hv1]) (by linarith [hv2, hα1])]
        split_ifs with hc
        · exact absurd hc (by linarith [hv1, hq])
        · rfl)
    have hnz : (1 : ℝ) - α ≠ 0 := by linarith
    rw [hI2.2]
    field_simp [hnz]

/-- At the 95% level the two half-bonds' expected shortfall is `258/5 = 51.6`: the quantile of
the split position is `50` on `(19/20, 9984/10000]` and `100` on `(9984/10000, 1]`, so the
quantile average over `[19/20, 1]` is `50 · (9984/10000 − 19/20) + 100 · (1 − 9984/10000)`,
scaled by `1/(1 − 19/20)`. -/
theorem finiteES_two_halves : finiteES jointQ (halfL₁ + halfL₂) (19 / 20) = 258 / 5 := by
  have hz : (0 : ℝ) < 19 / 20 := by norm_num
  have hle : (19 / 20 : ℝ) ≤ 1 := by norm_num
  have h59 : (9216 : ℝ) / 10000 < 19 / 20 := by norm_num
  have h95 : (0 : ℝ) < 9984 / 10000 := by norm_num
  have h9984 : (9984 : ℝ) / 10000 ≤ 1 := by norm_num
  rw [finiteES]
  have hI2 := integral_window jointQ (halfL₁ + halfL₂) (a := 19 / 20) (b := 9984 / 10000)
    (c := 50) (by norm_num) (fun v hv ↦ by
      obtain ⟨hv1, hv2⟩ := hv
      rw [finiteVaR_joint_window v (by linarith [hz, hv1]) (by linarith [hv2, hle])]
      split_ifs with hc1
      · exact absurd hc1 (by linarith [h59, hv1])
      · rfl)
  have hI3 := integral_window jointQ (halfL₁ + halfL₂) (a := 9984 / 10000) (b := 1)
    (c := 100) (by norm_num) (fun v hv ↦ by
      obtain ⟨hv1, hv2⟩ := hv
      rw [finiteVaR_joint_window v (by linarith [h95, hv1]) (by linarith [hv2, h9984])]
      split_ifs with hc1 hc2
      · exact absurd hc1 (by linarith [hv1])
      · exact absurd hv1 (not_lt.2 hc2)
      · rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hI2.1 hI3.1, hI2.2, hI3.2]
  norm_num

/-- The same fall stated through the library's expected shortfall: at the 95% level the
split position's expected shortfall (the quantile average `MathFinLib.expectedShortfall` at the
joint law of the two half-bonds) is `258/5`, strictly below the single bond's `80`
(`finiteES_one_bond`), in the same window where the value-at-risk of the split position
exceeds the sum of the halves' (`finiteVaR_counterexample_window`, `Risk/DiscreteVaR.lean`):
the subadditivity failure of value-at-risk and the fall of expected shortfall are the two
sides of the same split. -/
theorem expectedShortfall_two_halves :
    expectedShortfall (halfL₁ + halfL₂)
        (Measure.ofWeights Finset.univ jointQ.weights) (19 / 20)
      = 258 / 5 := by
  rw [← DiscreteVaR.finiteES_eq_expectedShortfall (α := 19 / 20) (by norm_num)]
  exact finiteES_two_halves

theorem finiteES_two_halves_lt_one_bond :
    finiteES jointQ (halfL₁ + halfL₂) (19 / 20) < finiteES oneQ oneL (19 / 20) := by
  rw [finiteES_two_halves, finiteES_one_bond]
  norm_num

/-- At the 95% level, the quantile-average expected shortfall strictly falls when the fixed
notional is split between the two independent half-bonds. -/
theorem expectedShortfall_two_halves_lt_one_bond :
    expectedShortfall (halfL₁ + halfL₂) (Measure.ofWeights Finset.univ jointQ.weights) (19 / 20)
      < expectedShortfall oneL (Measure.ofWeights Finset.univ oneQ.weights) (19 / 20) := by
  rw [← DiscreteVaR.finiteES_eq_expectedShortfall (α := 19 / 20) (by norm_num),
    ← DiscreteVaR.finiteES_eq_expectedShortfall (α := 19 / 20) (by norm_num)]
  exact finiteES_two_halves_lt_one_bond

end MathFinLib
