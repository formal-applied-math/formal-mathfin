/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Using the library: a put when only a band for the volatility is known

A desk sells a put with strike `K` that settles after `n` periods. In each period the price moves
from `s` to `s exp (σ Z - σ²/2)`, with a standard normal `Z`. The desk does not trust one number for
`σ`. It only fixes a band, which may depend on the current price, and asks for the largest expected
payoff over all scenarios in the band.

With `n` periods to go this worst case is computed backwards: it is the largest expectation, over
the volatilities in the band, of the worst case with `n - 1` periods to go. Two questions arise
before any number is computed.

* Is the worst case at a later date a function that can be integrated at the date before? A supremum
  over a band need not be a Borel function of the price. It is upper semianalytic at every date
  (`isUpperSemianalytic_worstPut`), and this is enough.
* Is there one scenario rule, a function of the price, that comes within `ε` of the worst case at
  every price at once? Yes (`exists_scenario_rule`).

## What the library supplies

* `MeasureTheory.IsUpperSemianalytic.upperExpectation`: the upper expectation over an analytic set
  of laws is upper semianalytic, so the step can be repeated.
* `MeasureTheory.exists_selection_upperExpectation`: an `ε`-optimal choice of laws.
* `MeasureTheory.standardBorelSpace_probabilityMeasure`: the laws of the price form a standard Borel
  space, so the set of the scenarios is analytic as an image.

## Limits

There is no interest, and the band is an input. The rule picks a scenario for one period; that the
rules of all periods together give a law on paths is not proved here. The worst case is not shown to
be the price of a hedge.

For these laws one can expect the worst case to be a Borel function, because a normal expectation of
a bounded payoff is continuous in the volatility away from zero, so countably many volatilities
should be enough. That is not proved here. The example shows the theorem and does not need its
strength, which is for sets of laws without such a parameter. The band may contain zero, where the
price does not move; the volatilities `σ` and `-σ` give the same law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib

namespace MathFinLib.Examples.WorstCaseVolatility

/-- The law of the logarithm of the price after one period, from the log-price `p.1` with the
volatility `p.2`. -/
noncomputable def nextLogPrice (p : ℝ × ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map ⟨gaussianReal 0 1, inferInstance⟩ fun z ↦ p.1 + (p.2 * z - p.2 ^ 2 / 2)

/-- The law of the next log-price depends measurably on the log-price and the volatility. -/
theorem measurable_nextLogPrice : Measurable nextLogPrice := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
  have h : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + (q.1.2 * q.2 - q.1.2 ^ 2 / 2) := by fun_prop
  have h1 := measurable_measure_prodMk_left (ν := gaussianReal 0 1) (h hs)
  convert h1 using 2 with p
  exact Measure.map_apply (by fun_prop) hs

/-- The band for the volatility: two measurable functions of the log-price. -/
structure Band where
  /-- The lowest volatility. -/
  lo : ℝ → ℝ
  /-- The highest volatility. -/
  hi : ℝ → ℝ
  measurable_lo : Measurable lo
  measurable_hi : Measurable hi
  lo_le_hi : ∀ x, lo x ≤ hi x

variable (B : Band) (K : ℝ)

/-- The scenarios: at the log-price `x`, the laws of the next log-price with a volatility in the
band. -/
noncomputable def Band.scenarios : Set (ℝ × ProbabilityMeasure ℝ) :=
  (fun p : ℝ × ℝ ↦ (p.1, nextLogPrice p)) '' {p | p.2 ∈ Icc (B.lo p.1) (B.hi p.1)}

/-- The set of the scenarios is analytic. -/
theorem Band.isMeasurableAnalytic_scenarios : IsMeasurableAnalytic B.scenarios := by
  have h : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (B.lo p.1) (B.hi p.1)} :=
    (measurableSet_le (B.measurable_lo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (B.measurable_hi.comp measurable_fst))
  exact h.isMeasurableAnalytic.image (measurable_fst.prodMk measurable_nextLogPrice)

/-- There is a scenario at every log-price. -/
theorem Band.mem_fst_image_scenarios (x : ℝ) : x ∈ Prod.fst '' B.scenarios :=
  ⟨_, ⟨(x, B.lo x), ⟨le_rfl, B.lo_le_hi x⟩, rfl⟩, rfl⟩

/-- The largest expected payoff of the put with `n` periods to go, as a function of the
log-price. -/
noncomputable def worstPut : ℕ → ℝ → EReal
  | 0 => fun x ↦ (max (K - Real.exp x) 0 : ℝ)
  | n + 1 => upperExpectation B.scenarios fun p ↦ worstPut n p.2

/-- At every date the worst case is upper semianalytic in the log-price. -/
theorem isUpperSemianalytic_worstPut : ∀ n, IsUpperSemianalytic (worstPut B K n)
  | 0 => (show Measurable fun x ↦ ((max (K - Real.exp x) 0 : ℝ) : EReal) by
      fun_prop).isUpperSemianalytic
  | n + 1 => ((isUpperSemianalytic_worstPut n).comp_measurable measurable_snd).upperExpectation
      B.isMeasurableAnalytic_scenarios

/-- The worst case lies between zero and the strike. -/
theorem worstPut_mem_Icc (hK : 0 ≤ K) : ∀ n x, worstPut B K n x ∈ Icc (0 : EReal) K
  | 0, x => ⟨EReal.coe_nonneg.2 (le_max_right _ _),
      EReal.coe_le_coe_iff.2 (max_le (sub_le_self K (Real.exp_pos x).le) hK)⟩
  | n + 1, x => by
    have h (μ : ProbabilityMeasure ℝ) (c : ℝ) :
        erealIntegral (μ : Measure ℝ) (fun _ ↦ (c : EReal)) = c := by
      rw [erealIntegral_coe (integrable_const c)]
      simp
    constructor
    · obtain ⟨⟨_, μ⟩, hμ, rfl⟩ := B.mem_fst_image_scenarios x
      refine le_trans ?_ (erealIntegral_le_upperExpectation hμ)
      rw [← EReal.coe_zero, ← h μ 0]
      exact erealIntegral_mono (.of_forall fun y ↦ (worstPut_mem_Icc hK n y).1)
    · refine iSup₂_le fun μ _ ↦ ?_
      rw [← h μ K]
      exact erealIntegral_mono (.of_forall fun y ↦ (worstPut_mem_Icc hK n y).2)

/-- **One scenario rule for all prices.** With `n + 1` periods to go and any `ε > 0`, some
universally measurable rule chooses at each log-price a scenario of the band for the next period,
and the expectation of the later worst case in this scenario is within `ε` of the worst case
now. -/
theorem exists_scenario_rule (hK : 0 ≤ K) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ℝ → ProbabilityMeasure ℝ, Measurable[universalCompletion ℝ] ν ∧
      ∀ x, (∃ σ ∈ Icc (B.lo x) (B.hi x), ν x = nextLogPrice (x, σ)) ∧
        worstPut B K (n + 1) x ≤ erealIntegral (ν x) (worstPut B K n) + ε := by
  obtain ⟨ν, hν, h⟩ := exists_selection_upperExpectation B.isMeasurableAnalytic_scenarios
    ((isUpperSemianalytic_worstPut B K n).comp_measurable measurable_snd) hε
  refine ⟨ν, hν, fun x ↦ ?_⟩
  obtain ⟨⟨⟨y, σ⟩, hσ, hy⟩, -, hle, -⟩ := h x (B.mem_fst_image_scenarios x)
  obtain ⟨rfl, hy⟩ := Prod.mk.inj hy
  exact ⟨⟨σ, hσ, hy.symm⟩, hle ((worstPut_mem_Icc B K hK (n + 1) y).2.trans_lt
    (EReal.coe_lt_top K)).ne⟩

end MathFinLib.Examples.WorstCaseVolatility
