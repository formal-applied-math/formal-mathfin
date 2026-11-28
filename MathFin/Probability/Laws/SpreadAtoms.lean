/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Probability.Laws.ExpMomentIndices

/-!
# Atoms spread over intervals: what the width does to the two indices

The law `expAtomLaw w x` of `ExpMomentIndices.lean` puts mass proportional to `exp (−w (x n))` at
the points `x n`. Here each of those masses is spread uniformly over the interval
`(x n, x n + δ n]` to the right of its atom (`expSpreadLaw w x δ`), which gives a law with a
density, and the two indices of the spread law are compared with those of the atoms.

Throughout, the scale `w` is nondecreasing on `(0, ∞)`, the atoms are positive and
`w (x n) ≥ n + 1`, which makes the masses summable. Two ranges of widths are treated.

* The exponential-moment index is `1` when the widths are positive and the scale gains only a
  vanishing fraction of its height over each interval, `w (x n + δ n) ≤ (1 + ε) · w (x n)`
  eventually for every `ε > 0` (`expMomentIndex_expSpreadLaw`).
* For positive widths the tail index never exceeds that of the atoms, because the inner integral
  `∫_0^y exp (q · w u) du` grows with `y` (`tailExpMomentIndex_expSpreadLaw_le`).
* Short intervals keep it up to `1 + c`: if the scale gains at most `1` over each interval and
  `δ n ≤ exp (−c · w (x n))`, a finite tail integral of the atoms at `0 ≤ q < 1 + c` gives a
  finite tail integral of the spread law (`lintegral_tail_expSpreadLaw_lt_top`), the extra piece
  of the inner integral, over `(x n, y)`, being at most `δ n · exp (q · (w (x n) + 1))`. So for a
  scale that is nonnegative on `(0, ∞)` the tail index of the spread law is at least the smaller
  of that of the atoms and `1 + c` (`min_le_tailExpMomentIndex_expSpreadLaw`).
* Intervals of a width bounded below bring it down to `1`: if `δ n ≥ d > 0`, the tail index is at
  most `1` (`tailExpMomentIndex_expSpreadLaw_le_one`). The call struck at `x n` is worth at least
  a fixed fraction of the mass `exp (−w (x n))`, and `w (x n)` tends to infinity, so every tail
  integral above `1` is infinite. With the first point, for a scale that dominates the logarithm,
  the two indices then agree (`tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex`).

So for positive widths that short, on a scale that is nonnegative on `(0, ∞)`, the tail index of
the spread law lies between `min (p̂, 1 + c)` and `p̂`, where `p̂` is that of the atoms, and for
widths bounded below it is at most `1`. Widths in between are not treated. `TriplingScale.lean`
has the two instances on the tripling scale.

## Main definitions

* `expSpread`, `expSpreadLaw`: the measure with mass `exp (−w (x n))` spread uniformly over
  `(x n, x n + δ n]`, and its normalisation by the total mass of the atoms.

## Main results

* `lintegral_expSpread`, `tsum_mul_le_lintegral_expSpread`, `lintegral_expSpread_le_tsum_mul`: a
  lower integral against `expSpread` is a series of means over the intervals, between the series
  of any lower and upper bounds of the integrand on them.
* `expSpread_univ`, `isProbabilityMeasure_expSpreadLaw`, `lintegral_expSpreadLaw_lt_top_iff`,
  `expSpreadLaw_absolutelyContinuous`, `ae_expSpreadLaw_of_forall`, `expSpreadLaw_Ioi_ne_zero`,
  `integrable_expSpreadLaw_of_abs_le`: the spread law is a probability measure with a density,
  carried by the intervals, with unbounded support when `x n ≥ n + 1`, and it integrates what a
  summable sequence dominates on the intervals.
* `integrable_exp_expSpreadLaw_iff`, `expMomentIndex_expSpreadLaw`: `exp (p · w)` is integrable
  exactly for `p < 1`, and the exponential-moment index is `1`.
* `tailExpMomentIndex_expSpreadLaw_le`, `lintegral_tail_expSpreadLaw_lt_top`,
  `min_le_tailExpMomentIndex_expSpreadLaw`, `tailExpMomentIndex_expSpreadLaw_le_one`,
  `tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex`: the tail index of the spread law, as
  described above.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4

## Tags

exponential moment, tail exponential-moment index, absolutely continuous law, uniform mixture,
atomic law, call price decay rate, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

section Spread

variable (w : ℝ → ℝ) (x δ : ℕ → ℝ)

/-- The measure with mass `exp (−w (x n))` spread uniformly over the interval
`(x n, x n + δ n]`, for each `n`: the mass times the uniform law on the interval, Lebesgue measure
conditioned on it. A term with `δ n ≤ 0` is zero. -/
noncomputable def expSpread : Measure ℝ :=
  Measure.sum fun n ↦ ENNReal.ofReal (rexp (-w (x n))) • volume[|Ioc (x n) (x n + δ n)]

/-- The law `expAtomLaw w x` with each atom spread uniformly over the interval of width `δ n` to
its right: `expSpread` normalised by the total mass of the atoms. It is a probability measure
when the widths are positive and `n + 1 ≤ w (x n)`, which makes the masses summable
(`isProbabilityMeasure_expSpreadLaw`), and it has a density
(`expSpreadLaw_absolutelyContinuous`). If the total mass of the atoms is infinite the factor is
`∞⁻¹ = 0` and this is the zero measure; an interval of width `δ n ≤ 0` drops its mass, and the
total mass is then less than `1`. -/
noncomputable def expSpreadLaw : Measure ℝ := (expAtoms w x univ)⁻¹ • expSpread w x δ

variable {w x δ}

/-- A lower integral against `expSpread` is the series of the masses times the means of the
integrand under the uniform laws on the intervals. -/
lemma lintegral_expSpread (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expSpread w x δ
      = ∑' n, ENNReal.ofReal (rexp (-w (x n))) * ∫⁻ y, f y ∂volume[|Ioc (x n) (x n + δ n)] := by
  simp [expSpread, lintegral_sum_measure, lintegral_smul_measure]

/-- **A lower bound of the integrand on each interval bounds the integral from below.** -/
lemma tsum_mul_le_lintegral_expSpread (hδ : ∀ n, 0 < δ n) {f : ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hf : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), c n ≤ f y) :
    ∑' n, ENNReal.ofReal (rexp (-w (x n))) * c n ≤ ∫⁻ y, f y ∂expSpread w x δ := by
  rw [lintegral_expSpread]
  refine ENNReal.tsum_le_tsum fun n ↦ mul_le_mul' le_rfl ?_
  have := cond_isProbabilityMeasure_of_finite (μ := volume) (s := Ioc (x n) (x n + δ n))
    (by simp [hδ n]) measure_Ioc_lt_top.ne
  calc c n = ∫⁻ _, c n ∂volume[|Ioc (x n) (x n + δ n)] := by simp
    _ ≤ _ := lintegral_mono_ae (ae_cond_of_forall_mem measurableSet_Ioc (hf n))

/-- **An upper bound of the integrand on each interval bounds the integral from above.** -/
lemma lintegral_expSpread_le_tsum_mul {f : ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hf : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), f y ≤ c n) :
    ∫⁻ y, f y ∂expSpread w x δ ≤ ∑' n, ENNReal.ofReal (rexp (-w (x n))) * c n := by
  rw [lintegral_expSpread]
  refine ENNReal.tsum_le_tsum fun n ↦ mul_le_mul' le_rfl ?_
  calc ∫⁻ y, f y ∂volume[|Ioc (x n) (x n + δ n)]
      ≤ ∫⁻ _, c n ∂volume[|Ioc (x n) (x n + δ n)] :=
        lintegral_mono_ae (ae_cond_of_forall_mem measurableSet_Ioc (hf n))
    _ ≤ c n := by
        rw [lintegral_const]
        exact mul_le_of_le_one_right' prob_le_one

/-- For positive widths, spreading does not change the total mass. -/
lemma expSpread_univ (hδ : ∀ n, 0 < δ n) : expSpread w x δ univ = expAtoms w x univ := by
  rw [← lintegral_one, ← lintegral_one, lintegral_expAtoms]
  exact le_antisymm (lintegral_expSpread_le_tsum_mul fun _ _ _ ↦ le_rfl)
    (tsum_mul_le_lintegral_expSpread hδ fun _ _ _ ↦ le_rfl)

lemma isProbabilityMeasure_expSpreadLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hδ : ∀ n, 0 < δ n) : IsProbabilityMeasure (expSpreadLaw w x δ) :=
  ⟨by simp [expSpreadLaw, expSpread_univ hδ,
    ENNReal.inv_mul_cancel expAtoms_univ_ne_zero (expAtoms_univ_ne_top hx)]⟩

lemma lintegral_expSpreadLaw (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expSpreadLaw w x δ = (expAtoms w x univ)⁻¹ * ∫⁻ y, f y ∂expSpread w x δ := by
  rw [expSpreadLaw, lintegral_smul_measure, smul_eq_mul]

/-- A lower integral that is finite against `expSpread` is finite against the spread law. -/
lemma lintegral_expSpreadLaw_lt_top {f : ℝ → ℝ≥0∞} (h : ∫⁻ y, f y ∂expSpread w x δ < ∞) :
    ∫⁻ y, f y ∂expSpreadLaw w x δ < ∞ := by
  rw [lintegral_expSpreadLaw]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 expAtoms_univ_ne_zero)) h

/-- A lower integral against the spread law is finite exactly when it is against `expSpread`. -/
lemma lintegral_expSpreadLaw_lt_top_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expSpreadLaw w x δ < ∞ ↔ ∫⁻ y, f y ∂expSpread w x δ < ∞ := by
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hcon ↦ ?_, lintegral_expSpreadLaw_lt_top⟩
  rw [lintegral_expSpreadLaw, hcon,
    ENNReal.mul_top (ENNReal.inv_ne_zero.2 (expAtoms_univ_ne_top hx))] at h
  exact lt_irrefl _ h

/-- **The spread law has a density**: it is a countable mixture of uniform laws on intervals. -/
theorem expSpreadLaw_absolutelyContinuous : expSpreadLaw w x δ ≪ volume :=
  (Measure.absolutelyContinuous_sum_left fun _ ↦
    cond_absolutelyContinuous.smul_left _).smul_left _

/-- A property of every point of every interval holds almost surely. -/
lemma ae_expSpreadLaw_of_forall {p : ℝ → Prop} (h : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), p y) :
    ∀ᵐ y ∂expSpreadLaw w x δ, p y :=
  Measure.ae_smul_measure (Measure.ae_sum_iff.2 fun n ↦
    Measure.ae_smul_measure (ae_cond_of_forall_mem measurableSet_Ioc (h n)) _) _

/-- The spread law is carried by `(0, ∞)` when the atoms are positive. -/
lemma ae_expSpreadLaw_pos (hx0 : ∀ n, 0 < x n) : ∀ᵐ y ∂expSpreadLaw w x δ, 0 < y :=
  ae_expSpreadLaw_of_forall fun n _ hy ↦ (hx0 n).trans hy.1

/-- The spread law has unbounded support when its atoms go to infinity, `n + 1 ≤ x n`. -/
lemma expSpreadLaw_Ioi_ne_zero (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (hδ : ∀ n, 0 < δ n)
    (hx1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ x n) (K : ℝ) : expSpreadLaw w x δ (Ioi K) ≠ 0 := by
  have hK : K < x ⌈K⌉₊ := (Nat.le_ceil K).trans_lt ((lt_add_one _).trans_le (hx1 _))
  rw [← lintegral_indicator_one measurableSet_Ioi, lintegral_expSpreadLaw]
  refine (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (expAtoms_univ_ne_top hx)) ?_).ne'
  refine (lt_of_lt_of_le ?_ (tsum_mul_le_lintegral_expSpread hδ
    (c := fun n ↦ if n = ⌈K⌉₊ then 1 else 0) fun n y hy ↦ ?_)).ne'
  · exact (lt_of_lt_of_le (by simp [Real.exp_pos]) (ENNReal.le_tsum ⌈K⌉₊))
  · split_ifs with hn
    · subst hn
      simp [indicator_of_mem (mem_Ioi.2 (hK.trans hy.1))]
    · exact zero_le

/-- **The spread law integrates what a summable sequence dominates on the intervals**: if
`|f| ≤ c n` on `(x n, x n + δ n]` and `∑ exp (−w (x n)) · c n` converges, then `f` is
integrable. -/
lemma integrable_expSpreadLaw_of_abs_le (hδ : ∀ n, 0 < δ n) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (expSpreadLaw w x δ))
    {c : ℕ → ℝ} (hc : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), |f y| ≤ c n)
    (hsum : Summable fun n ↦ rexp (-w (x n)) * c n) : Integrable f (expSpreadLaw w x δ) := by
  have hc0 (n : ℕ) : 0 ≤ c n :=
    (abs_nonneg _).trans (hc n (x n + δ n) ⟨by linarith [hδ n], le_rfl⟩)
  refine ⟨hf, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lintegral_expSpreadLaw_lt_top ((lintegral_expSpread_le_tsum_mul
    (c := fun n ↦ ENNReal.ofReal (c n)) fun n y hy ↦ ?_).trans_lt ?_)
  · rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hc n y hy)
  · simp only [← ENNReal.ofReal_mul (exp_pos _).le]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (exp_pos _).le (hc0 n)) hsum]
    exact ENNReal.ofReal_lt_top

/-! ### The exponential-moment index -/

/-- **`exp (p · w)` is integrable for the spread law exactly when `p < 1`**, for positive atoms
with `w (x n) ≥ n + 1`, positive widths, and a scale that is nondecreasing on `(0, ∞)` and gains
only a vanishing fraction of its height over each interval: `w (x n + δ n) ≤ (1 + ε) · w (x n)`
eventually, for every `ε > 0`. For `p ≥ 1` the integrand is at least `exp (w (x n))` on the `n`-th
interval, which the mass cancels. For `p ≤ 0` it is at most `exp (p · w (x n))` there, and for
`0 < p < 1` at most `exp (p (1 + ε) · w (x n))` for large `n`, with `p (1 + ε) < 1`. -/
theorem integrable_exp_expSpreadLaw_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hδ : ∀ n, 0 < δ n) (hmono : MonotoneOn w (Ioi 0))
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) {p : ℝ} :
    Integrable (fun y ↦ rexp (p * w y)) (expSpreadLaw w x δ) ↔ p < 1 := by
  have hmem (n : ℕ) {y : ℝ} (hy : y ∈ Ioc (x n) (x n + δ n)) :
      w (x n) ≤ w y ∧ w y ≤ w (x n + δ n) :=
    ⟨hmono (mem_Ioi.2 (hx0 n)) (mem_Ioi.2 ((hx0 n).trans hy.1)) hy.1.le,
      hmono (mem_Ioi.2 ((hx0 n).trans hy.1)) (mem_Ioi.2 (by linarith [hx0 n, hδ n])) hy.2⟩
  have hw0 (n : ℕ) : 0 ≤ w (x n) := le_trans (by positivity) (hx n)
  have hmeas : AEStronglyMeasurable (fun y ↦ rexp (p * w y)) (expSpreadLaw w x δ) :=
    (measurable_exp.comp_aemeasurable ((aemeasurable_of_monotoneOn_Ioi hmono
      (ae_expSpreadLaw_pos hx0)).const_mul p)).aestronglyMeasurable
  refine ⟨fun h ↦ not_le.1 fun hp ↦ ?_, fun hp ↦ ?_⟩
  · -- for `p ≥ 1` every interval contributes at least its mass times `exp (w (x n))`
    have hfin := h.2
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le),
      lintegral_expSpreadLaw_lt_top_iff hx] at hfin
    refine hfin.ne (top_le_iff.1 (le_trans ?_ (tsum_mul_le_lintegral_expSpread hδ
      (c := fun n ↦ ENNReal.ofReal (rexp (w (x n)))) fun n y hy ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 ?_))))
    · simp only [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
        ENNReal.ofReal_one]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).ge
    · nlinarith [(hmem n hy).1, hw0 n]
  · rcases le_or_gt p 0 with hp0 | hp0
    · -- `p ≤ 0`: the integrand is at most `exp (p · w (x n))` on the `n`-th interval
      refine integrable_expSpreadLaw_of_abs_le hδ hmeas (c := fun n ↦ rexp (p * w (x n)))
        (fun n y hy ↦ ?_) ?_
      · rw [abs_of_pos (exp_pos _)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hmem n hy).1 hp0)
      · simp only [← exp_add]
        refine (Real.summable_exp_nat_mul_of_ge (c := p - 1) (by linarith) (f := fun n ↦ w (x n))
          fun n ↦ by linarith [hx n]).congr fun n ↦ ?_
        ring_nf
    · -- `0 < p < 1`: at most `exp (p · w (x n + δ n))`, eventually `exp ((1 + p) / 2 · w (x n))`
      refine integrable_expSpreadLaw_of_abs_le hδ hmeas
        (c := fun n ↦ rexp (p * w (x n + δ n))) (fun n y hy ↦ ?_) ?_
      · rw [abs_of_pos (exp_pos _)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmem n hy).2 hp0.le)
      · refine Summable.of_norm_bounded_eventually_nat
          (Real.summable_exp_nat_mul_of_ge (c := -((1 - p) / 2)) (by linarith)
            (f := fun n ↦ w (x n)) fun n ↦ by linarith [hx n]) ?_
        filter_upwards [hratio ((1 - p) / (2 * p)) (by positivity)] with n hn
        rw [Real.norm_of_nonneg (by positivity), ← exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : p * w (x n + δ n) ≤ p * ((1 + (1 - p) / (2 * p)) * w (x n)) :=
          mul_le_mul_of_nonneg_left hn hp0.le
        have h2 : p * ((1 + (1 - p) / (2 * p)) * w (x n)) = (1 + p) / 2 * w (x n) := by
          field_simp
          ring
        linarith

/-- A scale that gains at most `1` over each interval gains a vanishing fraction of its height
there, because `w (x n) ≥ n + 1`. -/
lemma eventually_le_one_add_mul_of_le_add_one (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hshort : ∀ n, w (x n + δ n) ≤ w (x n) + 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n) := by
  filter_upwards [eventually_ge_atTop ⌈1 / ε⌉₊] with n hn
  have h1 : 1 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 (Nat.ceil_le.1 hn)
  nlinarith [hx n, hshort n]

/-- **The exponential-moment index of the spread law is `1`**, under the hypotheses of
`integrable_exp_expSpreadLaw_iff`. -/
theorem expMomentIndex_expSpreadLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hδ : ∀ n, 0 < δ n) (hmono : MonotoneOn w (Ioi 0))
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) :
    expMomentIndex (expSpreadLaw w x δ) w = 1 :=
  expMomentIndex_eq_one_of_integrable_exp_iff fun _ ↦
    integrable_exp_expSpreadLaw_iff hx hx0 hδ hmono hratio

/-! ### The tail index -/

/-- **Spreading the atoms to the right does not raise the tail index**: the inner integral
`∫_0^y exp (q · w u) du` grows with `y`, so each tail integral of the spread law is at least that
of the atoms. -/
theorem tailExpMomentIndex_expSpreadLaw_le (hδ : ∀ n, 0 < δ n) :
    tailExpMomentIndex (expSpreadLaw w x δ) w ≤ tailExpMomentIndex (expAtomLaw w x) w := by
  refine iSup₂_le fun p hp ↦ le_iSup₂_of_le p (lt_of_le_of_lt ?_ hp) le_rfl
  rw [lintegral_expAtomLaw, lintegral_expSpreadLaw]
  exact mul_le_mul' le_rfl (tsum_mul_le_lintegral_expSpread hδ fun n y hy ↦
    lintegral_mono_set (Ioo_subset_Ioo_right hy.1.le))

/-- **Short intervals keep the tail integrals finite.** For positive atoms with `w (x n) ≥ n + 1`,
let the scale be nondecreasing on `(0, ∞)` and gain at most `1` over each interval,
`w (x n + δ n) ≤ w (x n) + 1`, and let the widths be at most `exp (−c · w (x n))`. Then for
`0 ≤ q < 1 + c` a finite tail integral of the atoms at `q` gives a finite tail integral of the
spread law at `q`: for `y` in the `n`-th interval,
`∫_0^y exp (q · w) ≤ ∫_0^{x n} exp (q · w) + δ n · exp (q · (w (x n) + 1))`, and the second terms,
weighted by the masses, are summable. -/
theorem lintegral_tail_expSpreadLaw_lt_top (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0))
    (hshort : ∀ n, w (x n + δ n) ≤ w (x n) + 1) {c : ℝ}
    (hδc : ∀ n, δ n ≤ rexp (-c * w (x n))) {q : ℝ} (hq0 : 0 ≤ q) (hqc : q < 1 + c)
    (hfin : ∫⁻ y, (∫⁻ u in Ioo 0 y, ENNReal.ofReal (rexp (q * w u))) ∂expAtomLaw w x < ∞) :
    ∫⁻ y, (∫⁻ u in Ioo 0 y, ENNReal.ofReal (rexp (q * w u))) ∂expSpreadLaw w x δ < ∞ := by
  rw [lintegral_expAtomLaw_lt_top_iff hx] at hfin
  refine lintegral_expSpreadLaw_lt_top ((lintegral_expSpread_le_tsum_mul (c := fun n ↦
    (∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u)))
      + ENNReal.ofReal (δ n * rexp (q * (w (x n) + 1)))) fun n y hy ↦ ?_).trans_lt ?_)
  · -- the inner integral up to `y`: up to the atom, then the stretch `[x n, y)`
    calc ∫⁻ u in Ioo 0 y, ENNReal.ofReal (rexp (q * w u))
        ≤ ∫⁻ u in Ioo 0 (x n) ∪ Ico (x n) y, ENNReal.ofReal (rexp (q * w u)) :=
          lintegral_mono_set fun u hu ↦ (lt_or_ge u (x n)).elim (fun h ↦ .inl ⟨hu.1, h⟩)
            fun h ↦ .inr ⟨h, hu.2⟩
      _ ≤ (∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u)))
            + ∫⁻ u in Ico (x n) y, ENNReal.ofReal (rexp (q * w u)) := lintegral_union_le _ _ _
      _ ≤ (∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u)))
            + ∫⁻ _ in Ico (x n) y, ENNReal.ofReal (rexp (q * (w (x n) + 1))) :=
          add_le_add le_rfl (setLIntegral_mono' measurableSet_Ico fun u hu ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
              ((hmono (mem_Ioi.2 ((hx0 n).trans_le hu.1))
                (mem_Ioi.2 ((hx0 n).trans (hy.1.trans_le hy.2)))
                (hu.2.le.trans hy.2)).trans (hshort n)) hq0)))
      _ ≤ _ := by
          rw [setLIntegral_const, Real.volume_Ico, mul_comm (ENNReal.ofReal (rexp _)),
            ← ENNReal.ofReal_mul' (exp_pos _).le]
          gcongr
          linarith [hy.2]
  · simp only [mul_add (ENNReal.ofReal _)]
    rw [ENNReal.tsum_add]
    refine ENNReal.add_lt_top.2 ⟨hfin, ?_⟩
    -- the masses times the extra terms are dominated by `exp (q) · exp (−(1 + c − q) · w (x n))`
    have hsum : Summable fun n ↦ rexp q * rexp (-(1 + c - q) * w (x n)) :=
      (Real.summable_exp_nat_mul_of_ge (c := -(1 + c - q)) (by linarith) (f := fun n ↦ w (x n))
        fun n ↦ by linarith [hx n]).mul_left _
    refine (ENNReal.tsum_le_tsum fun n ↦ ?_).trans_lt
      ((ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum).symm.trans_lt
        ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc rexp (-w (x n)) * (δ n * rexp (q * (w (x n) + 1)))
        ≤ rexp (-w (x n)) * (rexp (-c * w (x n)) * rexp (q * (w (x n) + 1))) := by
          gcongr
          exact hδc n
      _ = rexp q * rexp (-(1 + c - q) * w (x n)) := by
          rw [← exp_add, ← exp_add, ← exp_add]
          ring_nf

/-- **Short intervals keep the tail index up to `1 + c`.** Under the hypotheses of
`lintegral_tail_expSpreadLaw_lt_top`, for a scale that is nonnegative on `(0, ∞)`, the tail index
of the spread law is at least the smaller of the tail index of the atoms and `1 + c`: below both,
the tail integral of the atoms is finite (`lintegral_tail_lt_top_of_lt_tailExpMomentIndex`), and
so is that of the spread law. -/
theorem min_le_tailExpMomentIndex_expSpreadLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hshort : ∀ n, w (x n + δ n) ≤ w (x n) + 1) {c : ℝ}
    (hδc : ∀ n, δ n ≤ rexp (-c * w (x n))) :
    min (tailExpMomentIndex (expAtomLaw w x) w) (ENNReal.ofReal (1 + c))
      ≤ tailExpMomentIndex (expSpreadLaw w x δ) w :=
  le_tailExpMomentIndex fun q hq ↦
    lintegral_tail_expSpreadLaw_lt_top hx hx0 hmono hshort hδc q.coe_nonneg
      (by simpa using (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 (lt_min_iff.1 hq).2)
      (lintegral_tail_lt_top_of_lt_tailExpMomentIndex hpos (lt_min_iff.1 hq).1)

/-- **Intervals of a width bounded below bring the tail index down to `1`.** For positive atoms
with `w (x n) ≥ n + 1`, a scale that is nondecreasing on `(0, ∞)` and widths `δ n ≥ d > 0`, the
tail index of the spread law is at most `1`. The call struck at `x n` pays at least `δ n / 2` on
the upper half of the `n`-th interval, so it is worth at least a fixed multiple of the mass
`exp (−w (x n))`; and `w (x n)` tends to infinity, so the tail integrals above `1` are infinite
(`lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call`). The call prices are lower
integrals: no finite mean is assumed. -/
theorem tailExpMomentIndex_expSpreadLaw_le_one (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0)) {d : ℝ} (hd : 0 < d)
    (hδ : ∀ n, d ≤ δ n) : tailExpMomentIndex (expSpreadLaw w x δ) w ≤ 1 := by
  refine tailExpMomentIndex_le fun p hp ↦
    lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call (K := x) hmono
      (tendsto_atTop_mono (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hx n))
        tendsto_natCast_atTop_atTop)
      (a := (expAtoms w x univ)⁻¹.toReal * (d / 4))
      (mul_pos (toReal_inv_expAtoms_univ_pos hx) (by positivity)) p.coe_nonneg
      (show (1 : ℝ) < p by exact_mod_cast hp) (.of_forall fun n ↦ ⟨hx0 n, ?_⟩)
  have hδn : 0 < δ n := hd.trans_le (hδ n)
  calc ENNReal.ofReal ((expAtoms w x univ)⁻¹.toReal * (d / 4) * rexp (-1 * w (x n)))
      = (expAtoms w x univ)⁻¹ * (ENNReal.ofReal (rexp (-w (x n))) * ENNReal.ofReal (d / 4)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (by positivity)),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 expAtoms_univ_ne_zero), neg_one_mul]
        ring
    _ ≤ (expAtoms w x univ)⁻¹ * (ENNReal.ofReal (rexp (-w (x n)))
          * ∫⁻ y, ENNReal.ofReal (max (y - x n) 0) ∂volume[|Ioc (x n) (x n + δ n)]) := by
        gcongr
        -- the upper half of the `n`-th interval, on which the call pays at least `δ n / 2`
        calc ENNReal.ofReal (d / 4) ≤ ENNReal.ofReal (δ n / 4) :=
              ENNReal.ofReal_le_ofReal (by linarith [hδ n])
          _ = (volume (Ioc (x n) (x n + δ n)))⁻¹
                * ∫⁻ _ in Ioc (x n + δ n / 2) (x n + δ n), ENNReal.ofReal (δ n / 2) := by
              rw [setLIntegral_const, Real.volume_Ioc, Real.volume_Ioc, add_sub_cancel_left,
                show x n + δ n - (x n + δ n / 2) = δ n / 2 by ring,
                ← ENNReal.ofReal_inv_of_pos hδn, ← ENNReal.ofReal_mul (half_pos hδn).le,
                ← ENNReal.ofReal_mul (inv_pos.2 hδn).le]
              congr 1
              field_simp
              ring
          _ ≤ (volume (Ioc (x n) (x n + δ n)))⁻¹
                * ∫⁻ y in Ioc (x n) (x n + δ n), ENNReal.ofReal (max (y - x n) 0) :=
              mul_le_mul' le_rfl ((setLIntegral_mono' measurableSet_Ioc fun y hy ↦
                ENNReal.ofReal_le_ofReal (le_max_of_le_left (by linarith [hy.1]))).trans
                  (lintegral_mono_set (Ioc_subset_Ioc_left (by linarith))))
          _ = ∫⁻ y, ENNReal.ofReal (max (y - x n) 0) ∂volume[|Ioc (x n) (x n + δ n)] := by
              rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (max (y - x n) 0) ∂expSpreadLaw w x δ := by
        rw [lintegral_expSpreadLaw, lintegral_expSpread]
        gcongr
        exact ENNReal.le_tsum (f := fun m ↦ ENNReal.ofReal (rexp (-w (x m)))
          * ∫⁻ y, ENNReal.ofReal (max (y - x n) 0) ∂volume[|Ioc (x m) (x m + δ m)]) n

/-- **For intervals of a width bounded below the two indices agree.** Under the hypotheses of
`expMomentIndex_expSpreadLaw` and `tailExpMomentIndex_expSpreadLaw_le_one`, for a scale that
dominates the logarithm, the tail index of the spread law is its exponential-moment index, which
is `1` (`expMomentIndex_expSpreadLaw`). -/
theorem tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex
    (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (hx0 : ∀ n, 0 < x n)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun y ↦ w y / Real.log y) atTop atTop)
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) {d : ℝ}
    (hd : 0 < d) (hδ : ∀ n, d ≤ δ n) :
    tailExpMomentIndex (expSpreadLaw w x δ) w = expMomentIndex (expSpreadLaw w x δ) w := by
  have hδ0 (n : ℕ) : 0 < δ n := hd.trans_le (hδ n)
  have := isProbabilityMeasure_expSpreadLaw hx hδ0
  exact le_antisymm ((tailExpMomentIndex_expSpreadLaw_le_one hx hx0 hmono hd hδ).trans_eq
      (expMomentIndex_expSpreadLaw hx hx0 hδ0 hmono hratio).symm)
    (expMomentIndex_le_tailExpMomentIndex hmono hw)

end Spread

end MathFin
