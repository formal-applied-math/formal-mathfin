/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Two loans that need no capital apart and one unit together

A bank holds two loans. Each loses one unit over the year with probability 0.5% and nothing
otherwise. Capital is set by value-at-risk above the 99% level, and the bank knows each loan's loss
law but not how the two defaults depend on each other. How much capital can the pair need?

Alone, each loan needs none: its value-at-risk is zero at every level up to 99.5%
(`valueAtRisk_loan`). Two common assumptions about the pair also give zero just above 99%. If the
loans default together, the value-at-risk of the total is zero up to 99.5%
(`valueAtRisk_comonotone_loans`). If they default independently, it is zero up to 99.0025%, since
no default occurs with probability `0.995² = 0.990025` (`valueAtRisk_independent_loans`).

Over all joint laws the answer is one unit just above the 99% level (`isGreatest_two_loans`). The
joint law that attains it makes the two defaults mutually exclusive, so that a default occurs with
probability exactly 1%. The library
theorem behind it (`isGreatest_valueAtRisk_sum`) says that the worst case is the number of loans
times the expected shortfall of one loan, here `2 · 1/2`, provided the tail of the loss law is
completely mixable. The example checks that condition: in the worst 1% of outcomes one loan
defaults on the upper half of the levels and the other on the lower half, so the total is
constant (`completelyMixable_tail`).

## What it does not say

The probabilities are illustrative and there are two identical loans, one horizon and full loss
on default. The worst case is over every joint law with these margins, so it is a bound for a bank
that knows nothing about the dependence and not a forecast.

The words "above the 99% level" matter. The library's value-at-risk is the lower quantile, and at
the level 99% itself no joint law needs any capital: some loan defaults with probability at most 1%
(`valueAtRisk_two_loans_nonpos`). The unit of capital appears as soon as the level passes 99%.

## References

* [P. Embrechts, G. Puccetti and L. Rüschendorf, *Model uncertainty and VaR
  aggregation*][EmbrechtsPuccettiRuschendorf2013]
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Ch 8

## Tags

worst-case value-at-risk, dependence uncertainty, complete mixability, credit portfolio,
expected shortfall, JEL G32, MSC 91G70
-/

@[expose] public section

namespace MathFinLib.Examples.TwoLoanCapital

open MeasureTheory ProbabilityTheory Set

/-! ### One loan -/

/-- The loss on one loan over the year: one unit with probability `1/200`, otherwise nothing. -/
noncomputable def loanLaw : Measure ℝ :=
  ENNReal.ofReal (199 / 200) • Measure.dirac 0 + ENNReal.ofReal (1 / 200) • Measure.dirac 1

lemma ofReal_add_ofReal_default :
    ENNReal.ofReal (199 / 200) + ENNReal.ofReal (1 / 200) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure loanLaw := ⟨by
  simpa [loanLaw] using ofReal_add_ofReal_default⟩

lemma integrable_id_loanLaw : Integrable id loanLaw :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- The loss is at most `x ∈ [0, 1)` exactly when the loan does not default. -/
lemma cdf_loanLaw (x : ℝ) :
    cdf loanLaw x = if x < 0 then 0 else if x < 1 then 199 / 200 else 1 := by
  rw [cdf_eq_real, measureReal_def, loanLaw, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with h0 h1
  · simp [h0.not_ge, (h0.trans zero_lt_one).not_ge]
  · simp [not_lt.1 h0, h1.not_ge, show (0 : ℝ) ≤ 199 / 200 by norm_num]
  · rw [indicator_of_mem (mem_Iic.2 (not_lt.1 h0)), indicator_of_mem (mem_Iic.2 (not_lt.1 h1)),
      Pi.one_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ofReal_add_ofReal_default, ENNReal.toReal_one]

/-- The quantile function of the loan loss jumps from `0` to `1` at the level `199/200`. -/
lemma quantile_loanLaw {u : ℝ} (hu : u ∈ Ioo 0 1) :
    quantile loanLaw u = (Ioi (199 / 200)).indicator 1 u := by
  refine (quantile_eq_iff hu).2 ?_
  by_cases h : 199 / 200 < u
  · rw [indicator_of_mem (mem_Ioi.2 h), Pi.one_apply, cdf_loanLaw]
    refine ⟨by norm_num [hu.2.le], fun x hx ↦ ?_⟩
    rw [cdf_loanLaw, ite_eq_left hx]
    split_ifs
    exacts [hu.1, h]
  · rw [indicator_of_notMem (by simpa using h), cdf_loanLaw]
    refine ⟨by norm_num [not_lt.1 h], fun x hx ↦ ?_⟩
    rw [cdf_loanLaw, ite_eq_left hx]
    exact hu.1

/-- **Each loan alone needs no capital**: its value-at-risk is zero at every level up to 99.5%. -/
theorem valueAtRisk_loan {β : ℝ} (hβ : β ∈ Ioc 0 (199 / 200)) :
    valueAtRisk id loanLaw β = 0 := by
  rw [valueAtRisk_eq_quantile HasLaw.id, quantile_loanLaw ⟨hβ.1, hβ.2.trans_lt (by norm_num)⟩,
    indicator_of_notMem (by simpa using hβ.2)]

/-- The expected shortfall of one loan at 99% is `1/2`: a default fills half of the worst 1% of
outcomes. -/
theorem expectedShortfall_loan : expectedShortfall id loanLaw (99 / 100) = 1 / 2 := by
  have h (u : ℝ) (hu : u ∈ Ioo (99 / 100) 1) :
      valueAtRisk id loanLaw u = (Ioi (199 / 200)).indicator 1 u := by
    rw [valueAtRisk_eq_quantile HasLaw.id,
      quantile_loanLaw ⟨lt_trans (by norm_num) hu.1, hu.2⟩]
  rw [expectedShortfall, setIntegral_congr_fun measurableSet_Ioo h,
    integral_indicator_one measurableSet_Ioi, measureReal_restrict_apply measurableSet_Ioi,
    inter_comm, Ioo_inter_Ioi, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-! ### Two loans, three kinds of dependence -/

/-- **Joint default hides the risk**: if the second loan defaults exactly when the first does, the
value-at-risk of the total loss is zero at every level up to 99.5%. -/
theorem valueAtRisk_comonotone_loans {β : ℝ} (hβ : β ∈ Ioc 0 (199 / 200)) :
    valueAtRisk (fun y ↦ ∑ _i : Fin 2, y) loanLaw β = 0 := by
  have h := valueAtRisk_const_mul (X := id) (P := loanLaw) aemeasurable_id
    ⟨hβ.1, hβ.2.trans_lt (by norm_num)⟩ zero_le_two
  simpa [valueAtRisk_loan hβ, two_mul] using h

/-- **Independence hides it too**: for two independent loans the value-at-risk of the total loss
is zero at every level up to `0.995² = 99.0025%`. -/
theorem valueAtRisk_independent_loans {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Fin 2 → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (h01 : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1) (hp : ∀ i, P.real {ω | Y i ω = 1} = 1 / 200)
    (hind : iIndepFun Y P) {β : ℝ} (hβ : β ∈ Ioc 0 (39601 / 40000)) :
    valueAtRisk (fun ω ↦ ∑ i, Y i ω) P β = 0 := by
  have hβ' : β ∈ Ioo 0 1 := ⟨hβ.1, hβ.2.trans_lt (by norm_num)⟩
  have h0 (i : Fin 2) : valueAtRisk (Y i) P β = 0 := by
    rw [valueAtRisk_of_bernoulli (hY i) (h01 i) (hp i) hβ',
      ite_eq_left (hβ.2.trans (by norm_num))]
  have h := (valueAtRisk_sum_bernoulli_superadditive_iff hY h01 hp hind hβ').not.2 fun h ↦
    h.1.not_ge (hβ.2.trans (by norm_num))
  refine le_antisymm (by simpa [h0] using h) ?_
  rw [← valueAtRisk_const (P := P) 0 hβ']
  exact valueAtRisk_mono aemeasurable_const
    (Finset.measurable_sum _ fun i _ ↦ hY i).aemeasurable
    (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun i _ ↦ by rcases h01 i ω with h | h <;> simp [h]) hβ'

/-- **The tail of the loan loss is completely mixable for two loans**: in the worst 1% of outcomes
let the second loan default exactly when the first does not. -/
theorem completelyMixable_tail :
    CompletelyMixable 2 ((volume[|Ioo (99 / 100) 1]).map (quantile loanLaw)) := by
  set P : Measure ℝ := volume[|Ioo (99 / 100) 1]
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure_of_finite (by norm_num) (by simp)
  set g : ℝ → ℝ := (Ioi (199 / 200)).indicator 1
  have hg : Measurable g := measurable_one.indicator measurableSet_Ioi
  have hlaw : P.map (quantile loanLaw) = P.map g :=
    Measure.map_congr <| (ae_cond_mem measurableSet_Ioo).mono fun u hu ↦
      quantile_loanLaw ⟨lt_trans (by norm_num) hu.1, hu.2⟩
  -- the second loan's loss is the first one's at the level reflected in the middle of the tail
  let r : ℝ ≃ᵃ[ℝ] ℝ := AffineEquiv.pointReflection ℝ (199 / 200)
  have hr (u : ℝ) : r u = 199 / 100 - u := by
    change (199 / 200 - u) + 199 / 200 = _
    ring
  have hrP : MeasurePreserving r P P := by
    refine measurePreserving_cond_of_image_eq volume r ?_
    rw [show (r : ℝ → ℝ) = fun u ↦ 199 / 100 - u from funext hr, image_const_sub_Ioo]
    norm_num
  rw [hlaw]
  refine JointlyMixable.of_hasLaw (P := P) (X := ![g, g ∘ r]) (fun i ↦ ?_) (fun i ↦ ?_) 1 ?_
  · fin_cases i
    exacts [hg, hg.comp hrP.measurable]
  · fin_cases i
    exacts [rfl, (Measure.map_map hg hrP.measurable).symm.trans (by rw [hrP.map_eq])]
  · filter_upwards [cond_absolutelyContinuous.ae_le (Measure.ae_ne volume (199 / 200))] with u hu
    rcases hu.lt_or_gt with h | h
    · simp [g, hr, indicator, h.not_gt, show 199 / 200 < 199 / 100 - u by linarith]
    · simp [g, hr, indicator, h, show ¬ 199 / 200 < 199 / 100 - u by linarith]

/-- **The pair can need one unit of capital**: over all joint laws of the two loans, the largest
`x` such that the value-at-risk of the total loss is at least `x` at every level above 99% is
`1`. -/
theorem isGreatest_two_loans :
    IsGreatest {x | ∃ π : Measure (Fin 2 → ℝ), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun y ↦ y i) = loanLaw) ∧
        ∀ β ∈ Ioo (99 / 100) 1, x ≤ valueAtRisk (fun y ↦ ∑ i, y i) π β} 1 := by
  simpa [expectedShortfall_loan] using
    isGreatest_valueAtRisk_sum integrable_id_loanLaw (by norm_num) completelyMixable_tail

/-- **At the level 99% itself no joint law needs capital**: some loan defaults with probability at
most `1/200 + 1/200`, so the total loss is zero with probability at least 99%. -/
theorem valueAtRisk_two_loans_nonpos {π : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure π]
    (hπ : ∀ i, π.map (fun y ↦ y i) = loanLaw) :
    valueAtRisk (fun y ↦ ∑ i, y i) π (99 / 100) ≤ 0 := by
  have hS : Measurable fun y : Fin 2 → ℝ ↦ ∑ i, y i := by fun_prop
  have hdefault (i : Fin 2) : π.real {y | 0 < y i} = 1 / 200 := by
    have h : loanLaw.real (Ioi 0) = 1 / 200 := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, cdf_loanLaw]
      norm_num
    rw [← h, ← hπ i, map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi]
    rfl
  have hsub : ((fun y : Fin 2 → ℝ ↦ ∑ i, y i) ⁻¹' Iic 0)ᶜ ⊆ ⋃ i, {y | 0 < y i} := fun y hy ↦ by
    by_contra h
    exact hy (Finset.sum_nonpos fun i _ ↦ not_lt.1 fun hi ↦ h (mem_iUnion.2 ⟨i, hi⟩))
  have h := (measureReal_mono (μ := π) hsub).trans (measureReal_iUnion_fintype_le _)
  rw [probReal_compl_eq_one_sub (hS measurableSet_Iic), Fin.sum_univ_two, hdefault, hdefault] at h
  rw [valueAtRisk, quantile_le_iff (by norm_num), cdf_eq_real,
    map_measureReal_apply hS measurableSet_Iic]
  linarith

end MathFinLib.Examples.TwoLoanCapital
