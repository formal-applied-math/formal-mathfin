/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.CallTransform
public import MathFinLib.Risk.Coherent
public import MathFinLib.Risk.Elicitability

/-!
# Expectiles

The **`α`-expectile** of an integrable loss `Y` is the threshold `e` at which the
`α`-weighted expected excess above `e` balances the `(1 − α)`-weighted expected shortfall below
it:

  `α · E[(Y − e)⁺] = (1 − α) · E[(e − Y)⁺]`

(McNeil–Frey–Embrechts, §8.2.6; QRM Exercise Book, Exercises 8.13–8.14). Write
`expectileGap α Y e = α E[(Y − e)⁺] − (1 − α) E[(e − Y)⁺]`. Because `(y − e)⁺ − (e − y)⁺ = y − e`,
the gap equals `(2α − 1)·E[(Y − e)⁺] + (1 − α)(E[Y] − e)`. The map `e ↦ E[(Y − e)⁺]` is
`1`-Lipschitz and antitone, so the gap falls with slope at most `−min(α, 1 − α)`
(`expectileGap_sub_le`). A continuous function falling at a linear rate has exactly one root.
That root is the expectile (`existsUnique_expectileGap_eq_zero`).

Raising the level raises the gap pointwise, since `∂/∂α = E[(Y − e)⁺] + E[(e − Y)⁺] ≥ 0`, so it
moves the root to the right: **expectiles are nondecreasing in the level**
(`expectile_mono`, Exercise 8.13). At the level `1/2` the gap is `(E[Y] − e)/2`, so the
`1/2`-expectile is the mean (`expectile_half`).

For a law with finite second moment the expectile is also the forecast that minimizes the
expected **asymmetric squared loss** `S(e, y) = α ((y − e)⁺)² + (1 − α) ((e − y)⁺)²`
(`expectileLoss`; Newey and Powell, *Asymmetric least squares estimation and testing*,
Econometrica 55 (1987), 819–847). The loss is strongly convex in the forecast with modulus
`min(α, 1 − α)`, and minus half its derivative at `e` is `g = α (y − e)⁺ − (1 − α)(e − y)⁺`
(`expectileLoss_ge`, a pointwise bound). The expectation of `g` is the gap, which vanishes at the
expectile, so integrating the bound there gives
`E[S(e, Y)] ≥ E[S(e_α, Y)] + min(α, 1 − α)(e − e_α)²`. Hence the loss strictly elicits the
expectile, in the sense of `StrictlyElicits` (`Risk/Elicitability.lean`), on the laws with
finite second moment (`strictlyElicits_expectileLoss`). The quantile is elicited by the pinball
loss (`strictlyElicits_pinballLoss`); expected shortfall is not elicitable
(`not_isElicitable_expectedShortfall`).

The expectile at level `1/2 ≤ α < 1` is a **coherent risk measure**
(`isCoherentRiskMeasure_expectile`), and by `strictlyElicits_expectileLoss` it is elicitable. The
expectile is at most a threshold exactly when the gap
there is nonpositive (`expectile_le_iff`); monotonicity, translation and positive homogeneity read
off the gap. Subadditivity is the gap's form `(2α − 1) E[(Y − e)⁺] + (1 − α)(E[Y] − e)` for
`α ≥ 1/2`, with the subadditive `(a + b)⁺ ≤ a⁺ + b⁺` under the expectation: the gap of `X + Y` at
`e_α(X) + e_α(Y)` is at most the sum of the two gaps, which vanish.

## Main definitions

* `expectileGap`: the gap `α E[(Y − e)⁺] − (1 − α) E[(e − Y)⁺]`, whose root is the expectile.
* `expectile`: the `α`-expectile of `Y`, the infimum of the thresholds with a nonpositive gap.
* `expectileLoss`: the asymmetric squared loss `α ((y − e)⁺)² + (1 − α) ((e − y)⁺)²` of a
  forecast `e` for an outcome `y`.

## Main results

* `expectile_sub_integral_le_expectedShortfall`: upper comparison with centered ES.
* `integral_le_expectile_le_expectedShortfall`: for levels in `[1/2, 1)`, the expectile
  lies between the mean and expected shortfall.
* `expectileGap_sub_le`: the gap falls at rate at least `min(α, 1 − α)`.
* `strictAnti_expectileGap`: the gap is strictly decreasing.
* `existsUnique_expectileGap_eq_zero`: for integrable `Y` and `α ∈ (0, 1)`, the gap has a unique
  root.
* `expectileGap_expectile`: for integrable `Y` and `α ∈ (0, 1)`, the expectile is that root.
* `expectile_mono`: expectiles are nondecreasing in the level.
* `expectile_half`: the `1/2`-expectile is the mean.
* `expectile_le_iff`: the expectile is at most `e` iff the gap at `e` is nonpositive.
* `expectile_add_const`, `expectile_const_mul`, `expectile_mono_of_ae_le`, `expectile_add_le`: the
  four coherence axioms (subadditivity for `α ≥ 1/2`).
* `isCoherentRiskMeasure_expectile`: for `α ∈ [1/2, 1)` the expectile is a coherent risk measure.
* `expectileLoss_ge`: a strong-convexity inequality for the asymmetric squared loss.
* `strictlyElicits_expectileLoss`: the asymmetric squared loss strictly elicits the expectile on
  the probability laws with a finite second moment.

## References

* [M. Tadese and S. Drapeau, *Relative bound and asymptotic comparison of expectile with
  respect to expected shortfall*][TadeseDrapeau2020], Proposition 3.1 (upper bound).
* [T. Gneiting, *Making and evaluating point forecasts*][Gneiting2011]
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Section 8.2.6
* [W. K. Newey and J. L. Powell, *Asymmetric least squares estimation and testing*][NeweyPowell1987]
* [*QRM Exercise Book*][QRMExerciseBook], Exercises 8.13 and 8.14

## Tags

expectile, asymmetric least squares, Newey-Powell, asymmetric squared loss, risk measure,
elicitability, MSC 91G70, MSC 62F10, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} {α : ℝ}

/-- The **expectile gap** `α E[(Y − e)⁺] − (1 − α) E[(e − Y)⁺]`, whose root is the
`α`-expectile. -/
noncomputable def expectileGap (α : ℝ) (Y : Ω → ℝ) (P : Measure Ω) (e : ℝ) : ℝ :=
  α * ∫ ω, max (Y ω - e) 0 ∂P - (1 - α) * ∫ ω, max (e - Y ω) 0 ∂P

/-- The **`α`-expectile** of `Y`: the infimum of the thresholds with a nonpositive gap, which is
the unique root of the gap for an integrable `Y` and `α ∈ (0, 1)` (`expectileGap_expectile`). -/
noncomputable def expectile (α : ℝ) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  sInf {e | expectileGap α Y P e ≤ 0}

/-- The gap in terms of the upper partial moment alone:
`(2α − 1)·E[(Y − e)⁺] + (1 − α)(E[Y] − e)`, from `(e − y)⁺ = (y − e)⁺ − (y − e)`. -/
lemma expectileGap_eq (hY : Integrable Y P) (e : ℝ) :
    expectileGap α Y P e =
      (2 * α - 1) * ∫ ω, max (Y ω - e) 0 ∂P + (1 - α) * ((∫ ω, Y ω ∂P) - e) := by
  have hpt : (fun ω ↦ max (e - Y ω) 0) = fun ω ↦ max (Y ω - e) 0 - (Y ω - e) := by
    ext ω
    rcases le_total (Y ω) e with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
  have hYe : Integrable (fun ω ↦ Y ω - e) P := hY.sub (integrable_const e)
  have hM : Integrable (fun ω ↦ max (Y ω - e) 0) P := hYe.pos_part
  rw [expectileGap, hpt, integral_sub hM hYe,
    integral_sub hY (integrable_const e), integral_const, probReal_univ, one_smul]
  ring

/-- The upper partial moment `e ↦ E[(Y − e)⁺]` is antitone and falls by at most the increment
(`antitone_integral_call` and `lipschitzWith_integral_call`, for a probability measure). -/
lemma upperPartialMoment_sub_nonneg_and_le (hY : Integrable Y P) {e e' : ℝ} (h : e ≤ e') :
    0 ≤ (∫ ω, max (Y ω - e) 0 ∂P) - ∫ ω, max (Y ω - e') 0 ∂P ∧
      (∫ ω, max (Y ω - e) 0 ∂P) - ∫ ω, max (Y ω - e') 0 ∂P ≤ e' - e := by
  refine ⟨sub_nonneg.2 (antitone_integral_call hY h), ?_⟩
  have hL := (lipschitzWith_integral_call hY).dist_le_mul e e'
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h)] at hL
  simp only [measure_univ, ENNReal.toNNReal_one, NNReal.coe_one, one_mul] at hL
  linarith [le_abs_self ((∫ ω, max (Y ω - e) 0 ∂P) - ∫ ω, max (Y ω - e') 0 ∂P)]

/-- **The gap falls at a linear rate**: for `e ≤ e'`,
`min(α, 1 − α)·(e' − e) ≤ gap(e) − gap(e')`. -/
theorem expectileGap_sub_le (hY : Integrable Y P) {e e' : ℝ} (h : e ≤ e') :
    min α (1 - α) * (e' - e) ≤ expectileGap α Y P e - expectileGap α Y P e' := by
  rw [expectileGap_eq hY, expectileGap_eq hY]
  obtain ⟨h0, h1⟩ := upperPartialMoment_sub_nonneg_and_le hY h
  rcases le_total 0 (2 * α - 1) with hs | hs
  · nlinarith [mul_nonneg hs h0,
      mul_le_mul_of_nonneg_right (min_le_right α (1 - α)) (sub_nonneg.2 h)]
  · nlinarith [mul_le_mul_of_nonpos_left h1 hs,
      mul_le_mul_of_nonneg_right (min_le_left α (1 - α)) (sub_nonneg.2 h)]

/-- **The gap is strictly decreasing**: it falls at a linear rate (`expectileGap_sub_le`). -/
theorem strictAnti_expectileGap (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) :
    StrictAnti (expectileGap α Y P) := fun e e' h ↦ by
  have := expectileGap_sub_le (α := α) hY h.le
  nlinarith [mul_pos (lt_min hα.1 (sub_pos.2 hα.2)) (sub_pos.2 h)]

/-- The gap is continuous: the upper partial moment is `1`-Lipschitz. -/
lemma continuous_expectileGap (hY : Integrable Y P) : Continuous (expectileGap α Y P) := by
  have hm : Continuous fun e ↦ ∫ ω, max (Y ω - e) 0 ∂P := continuous_integral_call hY
  simp_rw [funext (expectileGap_eq (α := α) hY)]
  fun_prop

/-- **The expectile exists and is unique**: the gap has exactly one root. -/
theorem existsUnique_expectileGap_eq_zero (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) :
    ∃! e, expectileGap α Y P e = 0 := by
  have hc : 0 < min α (1 - α) := lt_min hα.1 (sub_pos.2 hα.2)
  set G := expectileGap α Y P
  set t := |G 0| / min α (1 - α)
  have ht : min α (1 - α) * t = |G 0| := mul_div_cancel₀ _ hc.ne'
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hc.le
  have hlo : 0 ≤ G (-t) := by
    have := expectileGap_sub_le (α := α) hY (show -t ≤ 0 by linarith)
    linarith [neg_abs_le (G 0)]
  have hhi : G t ≤ 0 := by
    have := expectileGap_sub_le (α := α) hY ht0
    linarith [le_abs_self (G 0)]
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc' (by linarith : -t ≤ t)
    (continuous_expectileGap hY).continuousOn ⟨hhi, hlo⟩
  exact ⟨r, hr, fun r' hr' ↦ (strictAnti_expectileGap hY hα).injective (hr'.trans hr.symm)⟩

/-- **The expectile is the root of the gap**: the thresholds with a nonpositive gap are exactly
`[e_α, ∞)`, so their infimum `expectile α Y P` is the root. -/
theorem expectileGap_expectile (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) :
    expectileGap α Y P (expectile α Y P) = 0 := by
  obtain ⟨r, hr, -⟩ := existsUnique_expectileGap_eq_zero hY hα
  have hset : {e | expectileGap α Y P e ≤ 0} = Ici r := by
    ext e
    simpa [hr] using StrictAnti.le_iff_ge (strictAnti_expectileGap hY hα) (a := e) (b := r)
  rw [expectile, hset, csInf_Ici, hr]

/-- **Expectiles are nondecreasing in the level** (QRM Exercise 8.13): raising the level raises
the gap at every threshold, which moves its root to the right. -/
theorem expectile_mono (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (hαβ : α ≤ β) : expectile α Y P ≤ expectile β Y P := by
  set e := expectile α Y P
  have hA : 0 ≤ ∫ ω, max (Y ω - e) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
  have hB : 0 ≤ ∫ ω, max (e - Y ω) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
  have hge : 0 ≤ expectileGap β Y P e := by
    have h := expectileGap_expectile hY hα
    rw [expectileGap] at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hαβ) hA, mul_nonneg (sub_nonneg.2 hαβ) hB]
  by_contra hlt
  have := strictAnti_expectileGap (α := β) hY hβ (not_le.1 hlt)
  rw [expectileGap_expectile hY hβ] at this
  linarith

/-- **The `1/2`-expectile is the mean**: at the level `1/2` the gap is `(E[Y] − e)/2`
(`expectileGap_eq`), whose root is `E[Y]`. -/
theorem expectile_half (hY : Integrable Y P) : expectile (1 / 2) Y P = ∫ ω, Y ω ∂P := by
  have hα : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨r, -, hr⟩ := existsUnique_expectileGap_eq_zero hY hα
  have hmean : expectileGap (1 / 2) Y P (∫ ω, Y ω ∂P) = 0 := by
    rw [expectileGap_eq hY]
    ring
  rw [hr _ (expectileGap_expectile hY hα), hr _ hmean]

/-! ### Elicitability -/

/-- The **asymmetric squared loss** `S(e, y) = α ((y − e)⁺)² + (1 − α) ((e − y)⁺)²` of a forecast
`e` for an outcome `y`. -/
noncomputable def expectileLoss (α e y : ℝ) : ℝ :=
  α * max (y - e) 0 ^ 2 + (1 - α) * max (e - y) 0 ^ 2

/-- **The asymmetric squared loss is strongly convex in the forecast**, with modulus
`min(α, 1 − α)`: moving the forecast from `e` to `e'` raises the loss by at least
`−2 (e' − e) g + min(α, 1 − α)(e' − e)²`, where `g = α (y − e)⁺ − (1 − α)(e − y)⁺` is minus half
the derivative of the loss at `e`. The four cases are the positions of `y` relative to `e` and
`e'`. -/
lemma expectileLoss_ge (e e' y : ℝ) :
    min α (1 - α) * (e' - e) ^ 2 ≤
      expectileLoss α e' y - expectileLoss α e y +
        2 * (e' - e) * (α * max (y - e) 0 - (1 - α) * max (e - y) 0) := by
  have h1 := min_le_left α (1 - α)
  have h2 := min_le_right α (1 - α)
  unfold expectileLoss
  rcases le_total e y with hy | hy <;> rcases le_total e' y with hy' | hy'
  · rw [max_eq_left (sub_nonneg.2 hy), max_eq_right (sub_nonpos.2 hy),
      max_eq_left (sub_nonneg.2 hy'), max_eq_right (sub_nonpos.2 hy')]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (e' - e))]
  · rw [max_eq_left (sub_nonneg.2 hy), max_eq_right (sub_nonpos.2 hy),
      max_eq_right (sub_nonpos.2 hy'), max_eq_left (sub_nonneg.2 hy')]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (e' - y)),
      mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (y - e)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy)) (sub_nonneg.2 hy')]
  · rw [max_eq_right (sub_nonpos.2 hy), max_eq_left (sub_nonneg.2 hy),
      max_eq_left (sub_nonneg.2 hy'), max_eq_right (sub_nonpos.2 hy')]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (y - e')),
      mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (e - y)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy)) (sub_nonneg.2 hy')]
  · rw [max_eq_right (sub_nonpos.2 hy), max_eq_left (sub_nonneg.2 hy),
      max_eq_right (sub_nonpos.2 hy'), max_eq_left (sub_nonneg.2 hy')]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (e' - e))]

/-- **The asymmetric squared loss strictly elicits the expectile**: for `α ∈ (0, 1)` and a law
`μ` on `ℝ` with finite second moment, every expected loss `∫ S(e, y) dμ(y)` is finite and the
`α`-expectile of `μ` is its unique minimizer. Integrating `expectileLoss_ge` at the expectile,
where the gap vanishes, gives `E[S(e, Y)] − E[S(e_α, Y)] ≥ min(α, 1 − α)(e − e_α)² > 0` for
`e ≠ e_α`. -/
theorem strictlyElicits_expectileLoss (hα : α ∈ Ioo 0 1) :
    StrictlyElicits (expectileLoss α) (fun μ ↦ expectile α id μ)
      {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ} := by
  rintro μ ⟨hμ, h2⟩
  have hint : Integrable id μ := h2.integrable one_le_two
  have hp (e : ℝ) : Integrable (fun y : ℝ ↦ max (y - e) 0) μ :=
    integrable_call hint e
  have hn (e : ℝ) : Integrable (fun y : ℝ ↦ max (e - y) 0) μ :=
    ((integrable_const e).sub hint).pos_part
  have hp2 (e : ℝ) : Integrable (fun y : ℝ ↦ max (y - e) 0 ^ 2) μ :=
    (h2.sub (memLp_const e)).pos_part.integrable_sq
  have hn2 (e : ℝ) : Integrable (fun y : ℝ ↦ max (e - y) 0 ^ 2) μ :=
    ((memLp_const e).sub h2).pos_part.integrable_sq
  have hS (e : ℝ) : Integrable (expectileLoss α e) μ :=
    ((hp2 e).const_mul α).add ((hn2 e).const_mul (1 - α))
  refine ⟨hS, fun e he ↦ ?_⟩
  have he' : e ≠ expectile α id μ := he
  change ∫ y, expectileLoss α (expectile α id μ) y ∂μ < ∫ y, expectileLoss α e y ∂μ
  set r := expectile α id μ
  have hgap : α * ∫ y, max (y - r) 0 ∂μ - (1 - α) * ∫ y, max (r - y) 0 ∂μ = 0 :=
    expectileGap_expectile hint hα
  have hdiff : Integrable (fun y ↦ expectileLoss α e y - expectileLoss α r y) μ :=
    (hS e).sub (hS r)
  have hg : Integrable (fun y ↦ α * max (y - r) 0 - (1 - α) * max (r - y) 0) μ :=
    ((hp r).const_mul α).sub ((hn r).const_mul (1 - α))
  have hD : ∫ y, (expectileLoss α e y - expectileLoss α r y +
        2 * (e - r) * (α * max (y - r) 0 - (1 - α) * max (r - y) 0)) ∂μ =
      ∫ y, expectileLoss α e y ∂μ - ∫ y, expectileLoss α r y ∂μ := by
    rw [integral_add hdiff (hg.const_mul _), integral_sub (hS e) (hS r), integral_const_mul,
      integral_sub ((hp r).const_mul α) ((hn r).const_mul (1 - α)), integral_const_mul,
      integral_const_mul, hgap, mul_zero, add_zero]
  have hlow : min α (1 - α) * (e - r) ^ 2 ≤
      ∫ y, expectileLoss α e y ∂μ - ∫ y, expectileLoss α r y ∂μ :=
    calc min α (1 - α) * (e - r) ^ 2 = ∫ _, min α (1 - α) * (e - r) ^ 2 ∂μ := by simp
      _ ≤ ∫ y, (expectileLoss α e y - expectileLoss α r y +
            2 * (e - r) * (α * max (y - r) 0 - (1 - α) * max (r - y) 0)) ∂μ :=
          integral_mono (integrable_const _) (hdiff.add (hg.const_mul _))
            fun y ↦ expectileLoss_ge r e y
      _ = _ := hD
  have hpos : 0 < min α (1 - α) * (e - r) ^ 2 :=
    mul_pos (lt_min hα.1 (sub_pos.2 hα.2)) (sq_pos_of_ne_zero (sub_ne_zero.2 he'))
  linarith

/-! ### Coherence for `α ≥ 1/2` -/

/-- **The expectile is at most `e` iff the gap at `e` is nonpositive**: the gap falls through its
root at a linear rate (`expectileGap_sub_le`). -/
lemma expectile_le_iff (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) {e : ℝ} :
    expectile α Y P ≤ e ↔ expectileGap α Y P e ≤ 0 := by
  simpa [expectileGap_expectile hY hα] using
    (StrictAnti.le_iff_ge (strictAnti_expectileGap hY hα) (a := e) (b := expectile α Y P)).symm

/-- **Upper comparison of Tadese and Drapeau, Proposition 3.1**, after centering
and clearing the positive denominator. An upper expectile's excess over the mean
is at most `(2α - 1) / α` times that of expected shortfall at the same level. -/
theorem expectile_sub_integral_le_expectedShortfall (hY : Integrable Y P)
    (hα : α ∈ Ico (1 / 2) 1) :
    α * (expectile α Y P - P[Y]) ≤ (2 * α - 1) * (expectedShortfall Y P α - P[Y]) := by
  have ha : α ∈ Ioo 0 1 := ⟨lt_of_lt_of_le (by norm_num) hα.1, hα.2⟩
  have h₂ : 0 ≤ 2 * α - 1 := by linarith [hα.1]
  let q := valueAtRisk Y P α
  let e := expectile α Y P
  let t := expectedShortfall Y P α
  let call (x : ℝ) := ∫ ω, max (Y ω - x) 0 ∂P
  have htail : (1 - α) * (t - q) = call q := by
    have ht : t = q + (1 - α)⁻¹ * call q := (rockafellarUryasev_valueAtRisk hY ha).symm
    rw [ht, add_sub_cancel_left, mul_inv_cancel_left₀ (sub_pos.2 ha.2).ne']
  have hgap : (1 - α) * (e - P[Y]) = (2 * α - 1) * call e := by
    have h : expectileGap α Y P e = 0 := expectileGap_expectile hY ha
    rw [expectileGap_eq hY] at h
    unfold call
    linarith
  change α * (e - P[Y]) ≤ (2 * α - 1) * (t - P[Y])
  rcases le_total e q with he | he
  · -- Lowering the strike from the quantile increases the call by at most the difference.
    have hqt : q ≤ t := valueAtRisk_le_expectedShortfall hY ha
    have hdiff : call e - call q ≤ q - e := (upperPartialMoment_sub_nonneg_and_le hY he).2
    have hbound : call e ≤ t - e := by
      linarith [mul_nonneg ha.1.le (sub_nonneg.2 hqt)]
    linarith [mul_le_mul_of_nonneg_left hbound h₂]
  · -- Above the quantile, the call is bounded by the call at the quantile.
    have hq : P[Y] - q ≤ call q := by
      have h := integral_mono (hY.sub (integrable_const q)) (integrable_call hY q)
        (show (Y - fun _ ↦ q) ≤ (fun ω ↦ max (Y ω - q) 0) from fun _ ↦ le_max_left _ _)
      simpa only [Pi.sub_apply, integral_sub hY (integrable_const q), integral_const,
        probReal_univ, one_smul] using h
    have hcall : call e ≤ call q := antitone_integral_call hY he
    have hbound : α * call e ≤ (1 - α) * (t - P[Y]) := by
      linarith [mul_le_mul_of_nonneg_left hcall ha.1.le,
        mul_le_mul_of_nonneg_left hq (sub_nonneg.2 ha.2.le)]
    apply le_of_mul_le_mul_left _ (sub_pos.2 ha.2)
    rw [mul_left_comm, hgap, mul_left_comm α, mul_left_comm (1 - α)]
    exact mul_le_mul_of_nonneg_left hbound h₂

/-- For an integrable loss and `1/2 ≤ α < 1`, the expectile lies between the mean and
expected shortfall at the same level. -/
theorem integral_le_expectile_le_expectedShortfall (hY : Integrable Y P)
    (hα : α ∈ Ico (1 / 2) 1) :
    P[Y] ≤ expectile α Y P ∧ expectile α Y P ≤ expectedShortfall Y P α := by
  have ha : α ∈ Ioo 0 1 := ⟨lt_of_lt_of_le (by norm_num) hα.1, hα.2⟩
  refine ⟨(expectile_half hY).symm.le.trans (expectile_mono hY (by norm_num) ha hα.1), ?_⟩
  have h := expectile_sub_integral_le_expectedShortfall hY hα
  have hm := sub_nonneg.2 (integral_le_expectedShortfall hY ha)
  exact sub_le_sub_iff_right _ |>.mp <| le_of_mul_le_mul_left
    (h.trans (mul_le_mul_of_nonneg_right (by linarith [ha.2]) hm)) ha.1

omit [IsProbabilityMeasure P] in
/-- Translating the loss by `c` translates the gap's threshold. -/
lemma expectileGap_add_const (Y : Ω → ℝ) (c e : ℝ) :
    expectileGap α (fun ω ↦ Y ω + c) P e = expectileGap α Y P (e - c) := by
  have h1 (ω : Ω) : max (Y ω + c - e) 0 = max (Y ω - (e - c)) 0 := by congr 1; ring
  have h2 (ω : Ω) : max (e - (Y ω + c)) 0 = max ((e - c) - Y ω) 0 := by congr 1; ring
  simp only [expectileGap, h1, h2]

/-- **Cash invariance**: `e_α(Y + c) = e_α(Y) + c`. -/
theorem expectile_add_const (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) (c : ℝ) :
    expectile α (fun ω ↦ Y ω + c) P = expectile α Y P + c := by
  have hYc : Integrable (fun ω ↦ Y ω + c) P := hY.add (integrable_const c)
  refine le_antisymm ?_ ?_
  · rw [expectile_le_iff hYc hα, expectileGap_add_const, add_sub_cancel_right]
    exact (expectileGap_expectile hY hα).le
  · have h0 : expectileGap α Y P (expectile α (fun ω ↦ Y ω + c) P - c) ≤ 0 := by
      rw [← expectileGap_add_const]
      exact (expectileGap_expectile hYc hα).le
    linarith [(expectile_le_iff hY hα).2 h0]

omit [IsProbabilityMeasure P] in
/-- Scaling the loss by `c ≥ 0` scales the gap and its threshold. -/
lemma expectileGap_const_mul {c : ℝ} (hc : 0 ≤ c) (Y : Ω → ℝ) (e : ℝ) :
    expectileGap α (fun ω ↦ c * Y ω) P (c * e) = c * expectileGap α Y P e := by
  have h1 (ω : Ω) : max (c * Y ω - c * e) 0 = c * max (Y ω - e) 0 := by
    rw [← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]
  have h2 (ω : Ω) : max (c * e - c * Y ω) 0 = c * max (e - Y ω) 0 := by
    rw [← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]
  simp only [expectileGap, h1, h2, integral_const_mul]
  ring

/-- **Positive homogeneity**: `e_α(c Y) = c e_α(Y)` for `c ≥ 0`. -/
theorem expectile_const_mul (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) {c : ℝ} (hc : 0 ≤ c) :
    expectile α (fun ω ↦ c * Y ω) P = c * expectile α Y P := by
  have hcY := hY.const_mul c
  rcases hc.eq_or_lt with rfl | hc
  · have h0 : expectileGap α (fun ω ↦ (0 : ℝ) * Y ω) P 0 = 0 := by simp [expectileGap]
    rw [zero_mul]
    exact (existsUnique_expectileGap_eq_zero hcY hα).unique (expectileGap_expectile hcY hα) h0
  · refine (existsUnique_expectileGap_eq_zero hcY hα).unique (expectileGap_expectile hcY hα) ?_
    rw [expectileGap_const_mul hc.le, expectileGap_expectile hY hα, mul_zero]

/-- **Monotonicity**: a loss that is almost surely smaller has the smaller expectile. -/
theorem expectile_mono_of_ae_le {X : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hα : α ∈ Ioo 0 1) (h : X ≤ᵐ[P] Y) : expectile α X P ≤ expectile α Y P := by
  set e := expectile α Y P
  have hXp : Integrable (fun ω ↦ max (X ω - e) 0) P := (hX.sub (integrable_const e)).pos_part
  have hYp : Integrable (fun ω ↦ max (Y ω - e) 0) P := (hY.sub (integrable_const e)).pos_part
  have hXn : Integrable (fun ω ↦ max (e - X ω) 0) P := ((integrable_const e).sub hX).pos_part
  have hYn : Integrable (fun ω ↦ max (e - Y ω) 0) P := ((integrable_const e).sub hY).pos_part
  have h1 : ∫ ω, max (X ω - e) 0 ∂P ≤ ∫ ω, max (Y ω - e) 0 ∂P :=
    integral_mono_ae hXp hYp (h.mono fun ω hω ↦ max_le_max (sub_le_sub_right hω e) le_rfl)
  have h2 : ∫ ω, max (e - Y ω) 0 ∂P ≤ ∫ ω, max (e - X ω) 0 ∂P :=
    integral_mono_ae hYn hXn (h.mono fun ω hω ↦ max_le_max (sub_le_sub_left hω e) le_rfl)
  rw [expectile_le_iff hX hα]
  have h0 := expectileGap_expectile hY hα
  unfold expectileGap at h0 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hα.1.le,
    mul_le_mul_of_nonneg_left h2 (sub_pos.2 hα.2).le]

/-- **Subadditivity for `α ≥ 1/2`**: `e_α(X + Y) ≤ e_α(X) + e_α(Y)`. The gap of `X + Y` at
`e_α(X) + e_α(Y)` is `(2α − 1) E[(X + Y − e_X − e_Y)⁺] + (1 − α)(E[X] + E[Y] − e_X − e_Y)`, and
`(a + b)⁺ ≤ a⁺ + b⁺` bounds it by the sum of the two gaps, which vanish. -/
theorem expectile_add_le {X : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hα : α ∈ Ioo 0 1) (hα2 : 1 / 2 ≤ α) :
    expectile α (fun ω ↦ X ω + Y ω) P ≤ expectile α X P + expectile α Y P := by
  have hXY : Integrable (fun ω ↦ X ω + Y ω) P := hX.add hY
  have hx := expectileGap_expectile hX hα
  have hy := expectileGap_expectile hY hα
  rw [expectileGap_eq hX] at hx
  rw [expectileGap_eq hY] at hy
  set x := expectile α X P
  set y := expectile α Y P
  have hXp : Integrable (fun ω ↦ max (X ω - x) 0) P := (hX.sub (integrable_const x)).pos_part
  have hYp : Integrable (fun ω ↦ max (Y ω - y) 0) P := (hY.sub (integrable_const y)).pos_part
  have hZp : Integrable (fun ω ↦ max (X ω + Y ω - (x + y)) 0) P :=
    (hXY.sub (integrable_const (x + y))).pos_part
  have hint : ∫ ω, max (X ω + Y ω - (x + y)) 0 ∂P ≤
      ∫ ω, max (X ω - x) 0 ∂P + ∫ ω, max (Y ω - y) 0 ∂P := by
    rw [← integral_add hXp hYp]
    refine integral_mono hZp (hXp.add hYp) fun ω ↦ max_le ?_ ?_
    · linarith [le_max_left (X ω - x) 0, le_max_left (Y ω - y) 0]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [expectile_le_iff hXY hα, expectileGap_eq hXY, integral_add hX hY]
  nlinarith [mul_le_mul_of_nonneg_left hint (by linarith : (0 : ℝ) ≤ 2 * α - 1)]

/-- **The expectile at level `α ∈ [1/2, 1)` is a coherent risk measure** (it is also elicited by
the asymmetric squared loss, `strictlyElicits_expectileLoss`): monotone, cash invariant,
positively homogeneous and subadditive, on the integrable losses of a probability space. -/
theorem isCoherentRiskMeasure_expectile (hα : α ∈ Ioo 0 1) (hα2 : 1 / 2 ≤ α) :
    IsCoherentRiskMeasure P fun Y ↦ expectile α Y P where
  mono _ _ hX hY h := expectile_mono_of_ae_le hX hY hα h
  add_const _ hX m := expectile_add_const hX hα m
  const_mul _ hX _ hc := expectile_const_mul hX hα hc
  add_le _ _ hX hY := expectile_add_le hX hY hα hα2

end MathFinLib
