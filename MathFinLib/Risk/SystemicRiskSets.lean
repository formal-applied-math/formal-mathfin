/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.JointElicitability

/-!
# Systemic risk as a set of capital vectors, and why its forecasts cannot be scored

A financial system of firms `ι` has a random vector `Y` of gains. An **aggregation** `Λ`, a
nondecreasing function of the vector, says what the gains mean for the system, and a scalar risk
measure `ρ` of laws of gains says which systems are acceptable. The **systemic risk** of `Y`
(Feinstein, Rudloff and Weber) is the set of capital vectors that make the system acceptable,
`R^ρ(Y) = {k | ρ(Λ(Y + k)) ≤ 0}`: `systemicRiskSet ρ Λ F` for the law `F` of `Y`.

If the aggregation is the sum of the gains, the set is a half-space that carries the same
information as the number `ρ(∑ Yᵢ)` (`systemicRiskSet_sum`). For a general aggregation it carries
only the *sign* of `ρ(Λ(Y + k))` at each `k`. This matters for forecasting. The pair of
value-at-risk and expected shortfall of one position is elicitable
(`isElicitable_quantile_lowerExpectedShortfall`), so forecasts of the pair can be ranked by their
average score. Fissler, Hlavinová and Rudloff conjectured that the corresponding pair of sets
`(R^VaR, R^ES)` in general has no convex level sets for a system of two or more firms, which rules
out a score.

This module proves it, at every level `α ∈ (0, 1)` and for every system with at least two firms.
The aggregation counts the failures among two firms, `Λ(y) = 5 − 4·𝟙{y₀ < 0} − 4·𝟙{y₁ < 0}`
(`failureAggregation`). With `a(k)` and `u(k)` the probabilities that both firms fail and that at
least one fails under the capital `k`,

* `k ∈ R^VaR` exactly when `a(k) < α` (`mem_systemicRiskSet_valueAtRisk`);
* `k ∈ R^ES` exactly when `a(k) ≤ α/4` or `u(k) + a(k) ≤ 5α/4`
  (`mem_systemicRiskSet_expectedShortfall`).

Two firms gain `0` or `1`, each `0` with probability `p` and both `0` with probability `r`
(`twoFirmLaw`). For `α/4 < p < α` the sets are explicit (`systemicRiskSet_valueAtRisk_twoFirmLaw`,
`systemicRiskSet_expectedShortfall_twoFirmLaw`): `R^VaR = {k₀ ≥ -1 or k₁ ≥ -1}`, and `R^ES` is
`{k₀ ≥ 0 or k₁ ≥ 0}`, together with the square `{k₀ ≥ -1 and k₁ ≥ -1}` exactly when `r ≤ α/4` or
`2p ≤ 5α/4`. That region of the pairs `(p, r)` is not convex: one law satisfies only `r ≤ α/4`, the
other only `2p ≤ 5α/4`, and every mixture of the two satisfies neither
(`exists_systemicRiskSet_pair_mixture_ne`).

The aggregation is bounded, so expected shortfall is finite for every law. All the sets above are
closed upper sets other than the whole space (`closedUpperSets`), the values that the paper allows.
The aggregation is a step function and the two laws have four atoms, which the paper's definitions
allow. Nothing is proved here about continuous aggregations or laws with a density.

## Main definitions

* `systemicRiskSet`: the capital vectors `k` with `ρ(Λ(Y + k)) ≤ 0`, for the law of `Y`.
* `closedUpperSets`: the closed upper sets of capital vectors other than the whole space.
* `failureAggregation`: the aggregation `5 − 4·𝟙{y₀ < 0} − 4·𝟙{y₁ < 0}` of two firms.
* `twoFirmLaw`: two firms that gain `0` or `1`, by the marginal and the joint probability of `0`.

## Main results

* `systemicRiskSet_sum`: for the sum of the gains and a cash-invariant `ρ`, the set is the
  half-space `{k | ρ(∑ Yᵢ) ≤ ∑ kᵢ}`.
* `exists_systemicRiskSet_pair_mixture_ne`: two laws with the same pair of sets, for value-at-risk
  and for expected shortfall, none of whose mixtures has that pair.
* `not_isElicitable_systemicRiskSet_pair`: the pair of sets is not elicitable on a class that
  contains all probability laws.

## References

* [T. Fissler, J. Hlavinová and B. Rudloff, *Elicitability and identifiability of set-valued
  measures of systemic risk*][FisslerHlavinovaRudloff2021], Section 2.1 and the conjecture in
  Section 4
* [T. Fissler and J. F. Ziegel, *Higher order elicitability and Osband's
  principle*][FisslerZiegel2016], Corollary 5.5

## Tags

systemic risk, set-valued risk measure, capital allocation, aggregation function, elicitability,
convex level sets, value at risk, expected shortfall, backtesting, MSC 91G70, MSC 91G45, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {ι : Type*}

/-! ### Capital vectors that make a system acceptable -/

/-- The **systemic risk** of a system whose gains `Y` have the law `F`: the capital vectors `k`
that make the aggregated system acceptable, `{k | ρ(Λ(Y + k)) ≤ 0}`, for a risk measure `ρ` of laws
of gains and an aggregation `Λ`. -/
def systemicRiskSet (ρ : Measure ℝ → ℝ) (Λ : (ι → ℝ) → ℝ) (F : Measure (ι → ℝ)) : Set (ι → ℝ) :=
  {k | ρ (F.map fun y ↦ Λ (y + k)) ≤ 0}

/-- The values of a systemic risk measure: closed upper sets of capital vectors, other than the
whole space. More capital keeps a system acceptable, and no system is acceptable whatever is
withdrawn from it. -/
def closedUpperSets (ι : Type*) : Set (Set (ι → ℝ)) := {A | IsClosed A ∧ IsUpperSet A ∧ A ≠ univ}

/-- **For the sum of the gains the systemic risk is one number**: if `ρ` is cash-invariant, the
acceptable capital vectors are those whose total is at least the risk of the total gain. -/
theorem systemicRiskSet_sum [Fintype ι] {ρ : Measure ℝ → ℝ}
    (hρ : ∀ (μ : Measure ℝ) (c : ℝ), ρ (μ.map (· + c)) = ρ μ - c) (F : Measure (ι → ℝ)) :
    systemicRiskSet ρ (fun y ↦ ∑ i, y i) F = {k | ρ (F.map fun y ↦ ∑ i, y i) ≤ ∑ i, k i} := by
  ext k
  have h : F.map (fun y ↦ ∑ i, (y + k) i) = (F.map fun y ↦ ∑ i, y i).map (· + ∑ i, k i) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext y
    simp [Finset.sum_add_distrib]
  rw [systemicRiskSet, mem_ofPred_eq, h, hρ, sub_nonpos, mem_ofPred_eq]

/-! ### Laws of a gain with the three values `-3`, `1` and `5` -/

section ThreeValues

variable {μ : Measure ℝ} {a u α : ℝ}

/-- The distribution function of a gain with values `-3`, `1` and `5`, at most `-3` with probability
`a` and at most `1` with probability `u`. -/
private def IsThreeValued (μ : Measure ℝ) (a u : ℝ) : Prop :=
  (∀ x < -3, cdf μ x = 0) ∧ (∀ x ∈ Ico (-3 : ℝ) 1, cdf μ x = a) ∧
    (∀ x ∈ Ico (1 : ℝ) 5, cdf μ x = u) ∧ cdf μ 5 = 1

private lemma IsThreeValued.quantile_eq (h : IsThreeValued μ a u) (hau : a ≤ u)
    (hα : α ∈ Ioo 0 1) :
    quantile μ α = 5 - 4 * (if α ≤ u then 1 else 0) - 4 * (if α ≤ a then 1 else 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [quantile_eq_iff hα]
  by_cases ha : α ≤ a
  · rw [ite_eq_left (ha.trans hau), ite_eq_left ha]
    exact ⟨by rwa [h1 _ (by norm_num)], fun x hx ↦ by rw [h0 x (by linarith)]; exact hα.1⟩
  rw [ite_eq_right ha]
  have hlow (x : ℝ) (hx : x < 1) : cdf μ x < α := by
    rcases lt_or_ge x (-3) with h | h
    · rw [h0 x h]; exact hα.1
    · rw [h1 x ⟨h, hx⟩]; exact not_le.1 ha
  by_cases hu : α ≤ u
  · rw [ite_eq_left hu]
    exact ⟨by rwa [h2 _ (by norm_num)], fun x hx ↦ hlow x (by linarith)⟩
  rw [ite_eq_right hu]
  refine ⟨by norm_num [h3, hα.2.le], fun x hx ↦ ?_⟩
  rcases lt_or_ge x 1 with h | h
  · exact hlow x h
  · rw [h2 x ⟨h, by linarith⟩]; exact not_le.1 hu

private lemma IsThreeValued.lowerExpectedShortfall_eq (h : IsThreeValued μ a u) (ha : 0 ≤ a)
    (hau : a ≤ u) (hα : α ∈ Ioo 0 1) :
    lowerExpectedShortfall μ α = α⁻¹ * (5 * α - 4 * min u α - 4 * min a α) := by
  have hite {c : ℝ} (hc : 0 ≤ c) :
      ∫ p in Ioc 0 α, (if p ≤ c then (1 : ℝ) else 0) = min c α := by
    have h : (fun p : ℝ ↦ if p ≤ c then (1 : ℝ) else 0) = (Iic c).indicator fun _ ↦ 1 := by
      ext p; simp [indicator]
    rw [h, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      setIntegral_const, inter_comm, Ioc_inter_Iic, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (le_min hα.1.le hc), sub_zero, min_comm]
  have hint (c : ℝ) : IntegrableOn (fun p : ℝ ↦ if p ≤ c then (1 : ℝ) else 0) (Ioc 0 α) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    split_ifs <;> simp
  have hq : ∀ p ∈ Ioc 0 α,
      quantile μ p = 5 - 4 * (if p ≤ u then 1 else 0) - 4 * (if p ≤ a then 1 else 0) :=
    fun p hp ↦ h.quantile_eq hau ⟨hp.1, hp.2.trans_lt hα.2⟩
  rw [lowerExpectedShortfall, setIntegral_congr_fun measurableSet_Ioc hq,
    integral_sub (f := fun p ↦ 5 - 4 * (if p ≤ u then (1 : ℝ) else 0))
      ((integrable_const _).sub ((hint u).const_mul 4)) ((hint a).const_mul 4),
    integral_sub (integrable_const _) ((hint u).const_mul 4), integral_const_mul,
    integral_const_mul, hite (ha.trans hau), hite ha,
    setIntegral_const, Real.volume_real_Ioc_of_le hα.1.le, smul_eq_mul]
  ring

end ThreeValues

/-! ### Counting the failures of two firms -/

section TwoFirms

variable (i₀ i₁ : ι)

/-- The aggregation that counts which of the two firms `i₀` and `i₁` have a negative position: `5`
if none has, `1` if one has and `-3` if both have. -/
noncomputable def failureAggregation (y : ι → ℝ) : ℝ :=
  5 - 4 * (if y i₀ < 0 then 1 else 0) - 4 * (if y i₁ < 0 then 1 else 0)

lemma monotone_failureAggregation : Monotone (failureAggregation i₀ i₁) := by
  intro x y h
  have h0 := h i₀
  have h1 := h i₁
  unfold failureAggregation
  split_ifs <;> linarith

lemma measurable_failureAggregation : Measurable (failureAggregation i₀ i₁) := by
  have h (i : ι) : Measurable fun y : ι → ℝ ↦ if y i < 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurable_pi_apply i measurableSet_Iio) measurable_const measurable_const
  exact (measurable_const.sub ((h i₀).const_mul 4)).sub ((h i₁).const_mul 4)

lemma abs_failureAggregation_le (y : ι → ℝ) : |failureAggregation i₀ i₁ y| ≤ 5 := by
  unfold failureAggregation
  split_ifs <;> norm_num

/-- The event that both firms have a negative position with the capital `k`. -/
def bothFail (k : ι → ℝ) : Set (ι → ℝ) := {y | y i₀ + k i₀ < 0 ∧ y i₁ + k i₁ < 0}

/-- The event that at least one of the firms has a negative position with the capital `k`. -/
def someFail (k : ι → ℝ) : Set (ι → ℝ) := {y | y i₀ + k i₀ < 0 ∨ y i₁ + k i₁ < 0}

private lemma measurableSet_bothFail (k : ι → ℝ) : MeasurableSet (bothFail i₀ i₁ k) := by
  have h (i : ι) : MeasurableSet {y : ι → ℝ | y i + k i < 0} :=
    measurableSet_lt ((measurable_pi_apply i).add_const _) measurable_const
  exact (h i₀).inter (h i₁)

private lemma measurableSet_someFail (k : ι → ℝ) : MeasurableSet (someFail i₀ i₁ k) := by
  have h (i : ι) : MeasurableSet {y : ι → ℝ | y i + k i < 0} :=
    measurableSet_lt ((measurable_pi_apply i).add_const _) measurable_const
  exact (h i₀).union (h i₁)

variable {i₀ i₁} (F : Measure (ι → ℝ)) [IsProbabilityMeasure F] (k : ι → ℝ) {α : ℝ}

private lemma isThreeValued_failureAggregation :
    IsThreeValued (F.map fun y ↦ failureAggregation i₀ i₁ (y + k)) (F.real (bothFail i₀ i₁ k))
      (F.real (someFail i₀ i₁ k)) := by
  have hcdf (x : ℝ) : cdf (F.map fun y ↦ failureAggregation i₀ i₁ (y + k)) x =
      F.real {y | failureAggregation i₀ i₁ (y + k) ≤ x} :=
    cdf_map_eq_measureReal
      ((measurable_failureAggregation i₀ i₁).comp (measurable_id.add_const k)).aemeasurable x
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [hcdf, ← measureReal_empty (μ := F)]
    congr 1
    ext y
    simp only [failureAggregation, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    split_ifs <;> linarith
  · rw [hcdf]
    congr 1
    ext y
    simp only [failureAggregation, bothFail, mem_ofPred_eq, Pi.add_apply]
    split_ifs with h0 h1 h1 <;>
      simp only [h0, h1, and_true, and_false, iff_true, iff_false, not_le] <;>
      linarith [hx.1, hx.2]
  · rw [hcdf]
    congr 1
    ext y
    simp only [failureAggregation, someFail, mem_ofPred_eq, Pi.add_apply]
    split_ifs with h0 h1 h1 <;>
      simp only [h0, h1, or_true, or_false, or_self, iff_true, iff_false, not_le] <;>
      linarith [hx.1, hx.2]
  · rw [hcdf, ← probReal_univ (μ := F)]
    congr 1
    ext y
    simp only [failureAggregation, mem_ofPred_eq, mem_univ, iff_true]
    split_ifs <;> linarith

private lemma real_bothFail_le : F.real (bothFail i₀ i₁ k) ≤ F.real (someFail i₀ i₁ k) :=
  measureReal_mono fun _ h ↦ .inl h.1

/-- A capital vector is acceptable for value-at-risk at level `α` exactly when both firms fail
together with probability less than `α`. -/
theorem mem_systemicRiskSet_valueAtRisk (hα : α ∈ Ioo 0 1) :
    k ∈ systemicRiskSet (fun μ ↦ -quantile μ α) (failureAggregation i₀ i₁) F ↔
      F.real (bothFail i₀ i₁ k) < α := by
  have h := real_bothFail_le (i₀ := i₀) (i₁ := i₁) F k
  rw [systemicRiskSet, mem_ofPred_eq, (isThreeValued_failureAggregation F k).quantile_eq h hα]
  rcases lt_or_ge (F.real (bothFail i₀ i₁ k)) α with ha | ha
  · rw [ite_eq_right ha.not_ge]
    simp only [ha, iff_true]
    split_ifs <;> linarith
  · rw [ite_eq_left ha, ite_eq_left (ha.trans h)]
    simp only [ha.not_gt, iff_false]
    norm_num

/-- A capital vector is acceptable for expected shortfall at level `α` exactly when both firms fail
together with probability at most `α/4`, or the probabilities of a failure and of a joint failure
add up to at most `5α/4`. -/
theorem mem_systemicRiskSet_expectedShortfall (hα : α ∈ Ioo 0 1) :
    k ∈ systemicRiskSet (fun μ ↦ -lowerExpectedShortfall μ α) (failureAggregation i₀ i₁) F ↔
      F.real (bothFail i₀ i₁ k) ≤ α / 4 ∨
        F.real (someFail i₀ i₁ k) + F.real (bothFail i₀ i₁ k) ≤ 5 / 4 * α := by
  have h := real_bothFail_le (i₀ := i₀) (i₁ := i₁) F k
  have hα0 := hα.1
  rw [systemicRiskSet, mem_ofPred_eq, neg_nonpos, (isThreeValued_failureAggregation F
    k).lowerExpectedShortfall_eq measureReal_nonneg h hα, ← mul_zero α⁻¹,
    mul_le_mul_iff_right₀ (inv_pos.2 hα0)]
  set a := F.real (bothFail i₀ i₁ k)
  set u := F.real (someFail i₀ i₁ k)
  rcases le_total u α with hu | hu
  · rw [min_eq_left hu, min_eq_left (h.trans hu)]
    exact ⟨fun h ↦ .inr (by linarith), fun h ↦ h.elim (fun h ↦ by linarith) fun h ↦ by linarith⟩
  · rw [min_eq_right hu]
    refine ⟨fun h ↦ .inl (not_lt.1 fun hc ↦ ?_), fun h ↦ ?_⟩
    · linarith [lt_min hc (show α / 4 < α by linarith)]
    · have := min_le_left a α
      rcases h with h | h <;> linarith

/-! ### Two firms with gains `0` or `1` -/

variable [DecidableEq ι] {p r : ℝ}

/-- The gains `s` of the firm `i₀`, `t` of the firm `i₁` and `0` of every other firm. -/
def twoFirmGains (i₀ i₁ : ι) (s t : ℝ) : ι → ℝ :=
  fun i ↦ if i = i₀ then s else if i = i₁ then t else 0

/-- The law of the gains of a system in which `i₀` and `i₁` gain `0` or `1`: each gains `0` with
probability `p`, both gain `0` with probability `r`, and the other firms gain `0`. -/
noncomputable def twoFirmLaw (i₀ i₁ : ι) (p r : ℝ) : Measure (ι → ℝ) :=
  ENNReal.ofReal r • .dirac (twoFirmGains i₀ i₁ 0 0) +
    ENNReal.ofReal (p - r) • .dirac (twoFirmGains i₀ i₁ 0 1) +
    ENNReal.ofReal (p - r) • .dirac (twoFirmGains i₀ i₁ 1 0) +
    ENNReal.ofReal (1 - 2 * p + r) • .dirac (twoFirmGains i₀ i₁ 1 1)

instance : IsFiniteMeasure (twoFirmLaw i₀ i₁ p r) := by
  have (c : ℝ) (y : ι → ℝ) : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac y) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold twoFirmLaw
  infer_instance

private lemma twoFirmLaw_real (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 2 * p ≤ 1 + r) {s : Set (ι → ℝ)}
    (hs : MeasurableSet s) :
    (twoFirmLaw i₀ i₁ p r).real s = r * s.indicator 1 (twoFirmGains i₀ i₁ 0 0) +
      (p - r) * s.indicator 1 (twoFirmGains i₀ i₁ 0 1) +
      (p - r) * s.indicator 1 (twoFirmGains i₀ i₁ 1 0) +
      (1 - 2 * p + r) * s.indicator 1 (twoFirmGains i₀ i₁ 1 1) := by
  have (c : ℝ) (y : ι → ℝ) : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac y) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h {c : ℝ} (y : ι → ℝ) (hc : 0 ≤ c) :
      (ENNReal.ofReal c • Measure.dirac y).real s = c * s.indicator 1 y := by
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hc, measureReal_def,
      Measure.dirac_apply' _ hs]
    by_cases hy : y ∈ s <;> simp [hy]
  rw [twoFirmLaw, measureReal_add_apply, measureReal_add_apply, measureReal_add_apply, h _ hr,
    h _ (sub_nonneg.2 hrp), h _ (sub_nonneg.2 hrp), h _ (by linarith)]

lemma isProbabilityMeasure_twoFirmLaw (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 2 * p ≤ 1 + r) :
    IsProbabilityMeasure (twoFirmLaw i₀ i₁ p r) := by
  rw [isProbabilityMeasure_iff_real, twoFirmLaw_real hr hrp hp .univ]
  simp only [indicator_univ, Pi.one_apply]
  ring

/-- A mixture of two laws of the family is the law of the family with the mixed probabilities. -/
lemma twoFirmLaw_mixture {p' r' : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 2 * p ≤ 1 + r)
    (hr' : 0 ≤ r') (hrp' : r' ≤ p') (hp' : 2 * p' ≤ 1 + r') {c : ℝ≥0} (hc : c ≤ 1) :
    c • twoFirmLaw i₀ i₁ p r + (1 - c) • twoFirmLaw i₀ i₁ p' r' =
      twoFirmLaw i₀ i₁ (c * p + (1 - c) * p') (c * r + (1 - c) * r') := by
  have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
  have hc1 : (0 : ℝ) ≤ 1 - c := sub_nonneg.2 hc
  ext s hs
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (c • twoFirmLaw i₀ i₁ p r + (1 - c) • twoFirmLaw i₀ i₁ p' r').real s = Measure.real _ s
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    twoFirmLaw_real hr hrp hp hs, twoFirmLaw_real hr' hrp' hp' hs,
    twoFirmLaw_real (by positivity) (by nlinarith) (by nlinarith) hs, NNReal.coe_sub hc,
    NNReal.coe_one]
  ring

private lemma real_bothFail (h : i₀ ≠ i₁) (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 2 * p ≤ 1 + r)
    (k : ι → ℝ) : (twoFirmLaw i₀ i₁ p r).real (bothFail i₀ i₁ k) =
      r * (if k i₀ < 0 ∧ k i₁ < 0 then 1 else 0) +
      (p - r) * (if k i₀ < 0 ∧ 1 + k i₁ < 0 then 1 else 0) +
      (p - r) * (if 1 + k i₀ < 0 ∧ k i₁ < 0 then 1 else 0) +
      (1 - 2 * p + r) * (if 1 + k i₀ < 0 ∧ 1 + k i₁ < 0 then 1 else 0) := by
  rw [twoFirmLaw_real hr hrp hp (s := bothFail i₀ i₁ k)
    (measurableSet_bothFail i₀ i₁ k)]
  simp [bothFail, twoFirmGains, h.symm, indicator_apply]

private lemma real_someFail (h : i₀ ≠ i₁) (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 2 * p ≤ 1 + r)
    (k : ι → ℝ) : (twoFirmLaw i₀ i₁ p r).real (someFail i₀ i₁ k) =
      r * (if k i₀ < 0 ∨ k i₁ < 0 then 1 else 0) +
      (p - r) * (if k i₀ < 0 ∨ 1 + k i₁ < 0 then 1 else 0) +
      (p - r) * (if 1 + k i₀ < 0 ∨ k i₁ < 0 then 1 else 0) +
      (1 - 2 * p + r) * (if 1 + k i₀ < 0 ∨ 1 + k i₁ < 0 then 1 else 0) := by
  rw [twoFirmLaw_real hr hrp hp (s := someFail i₀ i₁ k)
    (measurableSet_someFail i₀ i₁ k)]
  simp [someFail, twoFirmGains, h.symm, indicator_apply]

/-- **The value-at-risk set of two firms.** If each firm gains `0` with probability less than `α`,
a capital vector is acceptable when it gives one of the two firms at least `-1`. -/
theorem systemicRiskSet_valueAtRisk_twoFirmLaw (h : i₀ ≠ i₁) (hr : 0 ≤ r) (hrp : r ≤ p)
    (hp : 2 * p ≤ 1 + r) (hα : α ∈ Ioo 0 1) (hpα : p < α) :
    systemicRiskSet (fun μ ↦ -quantile μ α) (failureAggregation i₀ i₁) (twoFirmLaw i₀ i₁ p r) =
      {k | -1 ≤ k i₀ ∨ -1 ≤ k i₁} := by
  have := isProbabilityMeasure_twoFirmLaw (i₀ := i₀) (i₁ := i₁) hr hrp hp
  ext k
  have h0 : -1 ≤ k i₀ ↔ ¬ 1 + k i₀ < 0 := by constructor <;> intro h <;> linarith
  have h1 : -1 ≤ k i₁ ↔ ¬ 1 + k i₁ < 0 := by constructor <;> intro h <;> linarith
  rw [mem_systemicRiskSet_valueAtRisk _ _ hα, real_bothFail h hr hrp hp, mem_ofPred_eq, h0, h1]
  obtain ⟨hα0, hα1⟩ := hα
  by_cases a : k i₀ < 0 <;> by_cases b : k i₁ < 0 <;> by_cases c : 1 + k i₀ < 0 <;>
    by_cases d : 1 + k i₁ < 0 <;>
    first
      | exact absurd (by linarith) a
      | exact absurd (by linarith) b
      | (simp only [a, b, c, d, and_self, and_true, and_false, ite_true, ite_false,
          not_true_eq_false, not_false_eq_true, or_self, or_true, or_false, iff_true, iff_false,
          not_lt]
         linarith)

/-- **The expected shortfall set of two firms.** If each firm gains `0` with probability more than
`α/4`, a capital vector is acceptable when it gives one of the firms at least `0`. It is also
acceptable when it gives both at least `-1`, exactly if the probability `r` that both gain `0` is
at most `α/4` or the marginal probability `p` is at most `5α/8`. -/
theorem systemicRiskSet_expectedShortfall_twoFirmLaw (h : i₀ ≠ i₁) (hr : 0 ≤ r) (hrp : r ≤ p)
    (hp : 2 * p ≤ 1 + r) (hα : α ∈ Ioo 0 1) (hpα : α / 4 < p) :
    systemicRiskSet (fun μ ↦ -lowerExpectedShortfall μ α) (failureAggregation i₀ i₁)
      (twoFirmLaw i₀ i₁ p r) =
      {k | 0 ≤ k i₀ ∨ 0 ≤ k i₁ ∨ (r ≤ α / 4 ∨ p ≤ 5 / 8 * α) ∧ -1 ≤ k i₀ ∧ -1 ≤ k i₁} := by
  have := isProbabilityMeasure_twoFirmLaw (i₀ := i₀) (i₁ := i₁) hr hrp hp
  ext k
  have h0 : -1 ≤ k i₀ ↔ ¬ 1 + k i₀ < 0 := by constructor <;> intro h <;> linarith
  have h1 : -1 ≤ k i₁ ↔ ¬ 1 + k i₁ < 0 := by constructor <;> intro h <;> linarith
  rw [mem_systemicRiskSet_expectedShortfall _ _ hα, real_bothFail h hr hrp hp,
    real_someFail h hr hrp hp, mem_ofPred_eq, h0, h1, ← not_lt (a := k i₀), ← not_lt (a := k i₁)]
  obtain ⟨hα0, hα1⟩ := hα
  by_cases a : k i₀ < 0 <;> by_cases b : k i₁ < 0 <;> by_cases c : 1 + k i₀ < 0 <;>
    by_cases d : 1 + k i₁ < 0 <;>
    first
      | exact absurd (by linarith) a
      | exact absurd (by linarith) b
      | (simp only [a, b, c, d, and_self, and_true, and_false, ite_true, ite_false,
          not_true_eq_false, not_false_eq_true, or_self, or_true, true_or, or_false, false_or,
          iff_true, iff_false, not_or, not_le]
         first
           | (refine ⟨?_, ?_⟩ <;> linarith)
           | (left; linarith)
           | exact or_congr (by constructor <;> intro h' <;> linarith)
               (by constructor <;> intro h' <;> linarith))

/-! ### The pair of sets has no convex level sets -/

omit [DecidableEq ι]

/-- **The pair of systemic value-at-risk and systemic expected shortfall has no convex level sets**,
at every level `α ∈ (0, 1)` and for every system with two firms or more: two laws of the gains have
the same pair of sets, and no mixture of them has it. All these sets are closed upper sets other
than the whole space. -/
theorem exists_systemicRiskSet_pair_mixture_ne (h : i₀ ≠ i₁) (hα : α ∈ Ioo 0 1) :
    let T (F : Measure (ι → ℝ)) :=
      (systemicRiskSet (fun μ ↦ -quantile μ α) (failureAggregation i₀ i₁) F,
        systemicRiskSet (fun μ ↦ -lowerExpectedShortfall μ α) (failureAggregation i₀ i₁) F)
    ∃ F₀ F₁ : Measure (ι → ℝ), IsProbabilityMeasure F₀ ∧ IsProbabilityMeasure F₁ ∧ T F₀ = T F₁ ∧
      T F₀ ∈ closedUpperSets ι ×ˢ closedUpperSets ι ∧ ∀ c : ℝ≥0, 0 < c → c < 1 →
        T (c • F₀ + (1 - c) • F₁) ∈ closedUpperSets ι ×ˢ closedUpperSets ι ∧
          T (c • F₀ + (1 - c) • F₁) ≠ T F₀ := by
  classical
  intro T
  obtain ⟨hα0, hα1⟩ := id hα
  obtain ⟨δ, hδ, hδ1, hδα⟩ : ∃ δ : ℝ, 0 < δ ∧ α + δ ≤ 1 ∧ δ < 3 / 4 * α := by
    refine ⟨min (1 - α) (α / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · linarith [min_le_left (1 - α) (α / 2)]
    · linarith [min_le_right (1 - α) (α / 2)]
  have hcl (i : ι) (a : ℝ) : IsClosed {k : ι → ℝ | a ≤ k i} :=
    isClosed_le continuous_const (continuous_apply i)
  -- the sets of a law of the family with `α/4 < p < α`
  have hT {p r : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 2 * p ≤ 1 + r) (hp0 : α / 4 < p)
      (hp1 : p < α) : T (twoFirmLaw i₀ i₁ p r) = ({k | -1 ≤ k i₀ ∨ -1 ≤ k i₁},
        {k | 0 ≤ k i₀ ∨ 0 ≤ k i₁ ∨ (r ≤ α / 4 ∨ p ≤ 5 / 8 * α) ∧ -1 ≤ k i₀ ∧ -1 ≤ k i₁}) :=
    Prod.ext (systemicRiskSet_valueAtRisk_twoFirmLaw h hr hrp hp hα hp1)
      (systemicRiskSet_expectedShortfall_twoFirmLaw h hr hrp hp hα hp0)
  have hclT {p r : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 2 * p ≤ 1 + r) (hp0 : α / 4 < p)
      (hp1 : p < α) : T (twoFirmLaw i₀ i₁ p r) ∈ closedUpperSets ι ×ˢ closedUpperSets ι := by
    rw [hT hr hrp hp hp0 hp1]
    have hlow {A : Set (ι → ℝ)} (h : (fun _ ↦ -2) ∉ A) : A ≠ univ := fun h' ↦ h (h' ▸ mem_univ _)
    refine ⟨⟨(hcl i₀ _).union (hcl i₁ _),
      fun _ _ hk ha ↦ ha.imp (le_trans · (hk i₀)) (le_trans · (hk i₁)), hlow ?_⟩,
      (hcl i₀ _).union ((hcl i₁ _).union (isClosed_const.inter ((hcl i₀ _).inter (hcl i₁ _)))),
      fun _ _ hk ha ↦ ha.imp (le_trans · (hk i₀)) (Or.imp (le_trans · (hk i₁)) fun ha ↦
        ⟨ha.1, ha.2.1.trans (hk i₀), ha.2.2.trans (hk i₁)⟩), hlow ?_⟩ <;>
    norm_num
  have h₀ := hT (p := (5 / 4 * α + δ) / 2) (r := α / 4) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h₁ := hT (p := 5 / 8 * α) (r := α / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hc₀ := hclT (p := (5 / 4 * α + δ) / 2) (r := α / 4) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨twoFirmLaw i₀ i₁ ((5 / 4 * α + δ) / 2) (α / 4), twoFirmLaw i₀ i₁ (5 / 8 * α) (α / 2),
    isProbabilityMeasure_twoFirmLaw (by linarith) (by linarith) (by linarith),
    isProbabilityMeasure_twoFirmLaw (by linarith) (by linarith) (by linarith), ?_, hc₀,
    fun c hc hc1 ↦ ?_⟩
  · simp only [h₀, h₁, le_refl, true_or, or_true]
  have hc' : (0 : ℝ) < c := hc
  have hc1' : (0 : ℝ) < 1 - c := sub_pos.2 hc1
  have e1 : 0 < c * δ := mul_pos hc' hδ
  have e2 : 0 < (1 - c) * α := mul_pos hc1' hα0
  have e3 : c * δ < δ := mul_lt_of_lt_one_left hδ hc1
  have e4 : (1 - c) * α < α := mul_lt_of_lt_one_left hα0 (by linarith)
  rw [twoFirmLaw_mixture (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hc1.le]
  have hm := hclT (p := c * ((5 / 4 * α + δ) / 2) + (1 - c) * (5 / 8 * α))
    (r := c * (α / 4) + (1 - c) * (α / 2)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  refine ⟨hm, fun he ↦ ?_⟩
  rw [hT (by linarith) (by linarith) (by linarith) (by linarith) (by linarith), h₀] at he
  have hk := (Set.ext_iff.1 (congrArg Prod.snd he) fun _ ↦ -1 / 2).2
    (.inr (.inr ⟨.inl le_rfl, by norm_num, by norm_num⟩))
  norm_num at hk
  rcases hk with h' | h' <;> linarith

/-- **The pair of systemic risk sets cannot be scored.** For a system with two firms or more, no
scoring function has the pair of value-at-risk and expected shortfall sets as the unique minimizer
of its expected value under every probability law of the gains. -/
theorem not_isElicitable_systemicRiskSet_pair (h : i₀ ≠ i₁) (hα : α ∈ Ioo 0 1)
    {C : Set (Measure (ι → ℝ))} (hC : ∀ F : Measure (ι → ℝ), IsProbabilityMeasure F → F ∈ C) :
    ¬ IsElicitable (fun F : Measure (ι → ℝ) ↦
      (systemicRiskSet (fun μ ↦ -quantile μ α) (failureAggregation i₀ i₁) F,
        systemicRiskSet (fun μ ↦ -lowerExpectedShortfall μ α) (failureAggregation i₀ i₁) F))
      C := fun hT ↦ by
  obtain ⟨F₀, F₁, h₀, h₁, he, -, hne⟩ := exists_systemicRiskSet_pair_mixture_ne h hα
  have hc : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  exact (hne (1 / 2) (by positivity) hc).2 (hT.apply_mixture (hC _ h₀) (hC _ h₁) hc.le
    (hC _ (isProbabilityMeasure_mixture hc.le)) he)

end TwoFirms

end MathFinLib
