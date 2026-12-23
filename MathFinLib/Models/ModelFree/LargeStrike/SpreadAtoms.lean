/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Probability.Laws.ExpMoment.Indices
public import MathFinLib.Probability.Laws.ExpMoment.SharpRises

/-!
# Atoms spread over intervals: what the width does to the two indices

The law `expAtomLaw w x` of `Indices.lean` puts mass proportional to `exp (−w (x n))` at
the points `x n`. Here each of those masses is spread uniformly over the interval
`(x n, x n + δ n]` to the right of its atom (`expSpreadLaw w x δ`), which gives a law with a
density, and the two indices of the spread law are compared with those of the atoms. Both laws
are mixtures in the sense of `expMixtureLaw`, of Dirac masses and of uniform laws.

Throughout, the scale `w` is nondecreasing on `(0, ∞)`, the atoms are positive and
`w (x n) ≥ n + 1`, which makes the masses summable. Write `p̂` for the tail index of the atoms.

* The exponential-moment index is `1` when the widths are positive and the scale gains only a
  vanishing fraction of its height over each interval, `w (x n + δ n) ≤ (1 + ε) · w (x n)`
  eventually for every `ε > 0` (`expMomentIndex_expSpreadLaw`). A scale that eventually gains at
  most a fixed amount over each interval does so (`eventually_le_one_add_mul_of_le_add`).
* For positive widths the tail index never exceeds `p̂`, because the inner integral
  `∫_0^y exp (q · w u) du` grows with `y` (`tailExpMomentIndex_expSpreadLaw_le`).
* Narrow intervals keep it up to `1 + c`: under the same condition on the gain of the scale, if
  eventually `δ n ≤ exp (−c · w (x n))`, a finite tail integral of the atoms at `0 ≤ q < 1 + c`
  gives a finite tail integral of the spread law (`lintegral_tail_expSpreadLaw_lt_top`), the
  extra piece of the inner integral, over `(x n, y)`, being at most
  `δ n · exp (q · w (x n + δ n))`. So for a scale that is nonnegative on `(0, ∞)`, if for every
  `ε > 0` eventually `δ n ≤ exp (−(c − ε) · w (x n))`, the tail index of the spread law is at
  least `min (p̂, 1 + c)` (`min_le_tailExpMomentIndex_expSpreadLaw`).
* Wide intervals bring it down to `1 + c`: if for every `ε > 0` the width `δ n` is at least
  `exp (−(c + ε) · w (x n))` for infinitely many `n`, the tail index is at most `1 + c`
  (`tailExpMomentIndex_expSpreadLaw_le_ofReal`). The call struck at `x n` is worth at least a
  quarter of the width times the mass of the atom (`mul_le_lintegral_call_expSpreadLaw`), and
  `w (x n)` tends to infinity, so every tail integral at an exponent `q ≥ 0` above `1 + c` is
  infinite (`lintegral_tail_expSpreadLaw_eq_top`).

Together: for positive widths, eventually at most `1`, on a scale that is nonnegative on
`(0, ∞)` and gains a vanishing fraction of its height over each interval, the tail index of the
spread law is the smaller of
the tail index `p̂` of the atoms and `1 + λ`, where `λ` is the `liminf` of
`−log (δ n) / w (x n)`, the exponential rate at which the widths decay along the atoms
(`tailExpMomentIndex_expSpreadLaw_eq_liminf`). At an exact rate `λ = c`, positive widths that
satisfy both conditions above with that `c` give the tail index `min (p̂, 1 + c)`
(`tailExpMomentIndex_expSpreadLaw_eq_min`). Widths
eventually below a multiple and frequently above a positive multiple of `exp (−c · w (x n))`
satisfy both (`eventually_le_exp_of_eventually_le_mul_exp`,
`frequently_exp_le_of_frequently_mul_exp_le`). At `c = 0` the second condition is that the widths
are frequently above a positive constant, and the tail index is then at most `1`
(`tailExpMomentIndex_expSpreadLaw_le_one`); for a scale that dominates the logarithm and gains a
vanishing fraction of its height over each interval, with every width at least a positive
constant, the two indices agree (`tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex`). At the
other end, on a scale that is nonnegative on `(0, ∞)` and gains a vanishing fraction of its
height over each interval, positive widths that are eventually below `exp (−c · w (x n))` for
every `c` keep the tail index `p̂` of the atoms
(`tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp`).
`TriplingScale.lean`, in this folder, has the family `min (1/2) (exp (−c · w (x n)))` on the
tripling scale.

## Main definitions

* `expSpread`, `expSpreadLaw`: the measure with mass `exp (−w (x n))` spread uniformly over
  `(x n, x n + δ n]`, and its normalisation by the total mass of the atoms; the mixture
  `expMixture` and the mixture law `expMixtureLaw` of the uniform laws on the intervals.

## Main results

* `exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`,
  `forall_tailExpMomentIndex_eq_expMomentIndex_iff`: a scale with sharp rises
  (`SharpRises.lean`) carries a probability law with a density, carried by `(0, ∞)`, with all
  moments and unbounded support, whose exponential-moment index is `1` and whose tail index is
  greater than `1`; and the two indices agree for every probability law on the nonnegative reals
  with all moments finite and unbounded support exactly when the scale has no sharp rises.
* `lintegral_expSpread`, `tsum_mul_le_lintegral_expSpread`, `lintegral_expSpread_le_tsum_mul`: a
  lower integral against `expSpread` is a series of means over the intervals, between the series
  of any lower and upper bounds of the integrand on them.
* `expSpread_univ`, `isProbabilityMeasure_expSpreadLaw`, `lintegral_expSpreadLaw_lt_top_iff`,
  `expSpreadLaw_absolutelyContinuous`, `ae_expSpreadLaw_of_forall`, `expSpreadLaw_Ioi_ne_zero`,
  `integrable_expSpreadLaw_of_abs_le`: the spread law has a density, is carried by the intervals
  and integrates what a summable sequence dominates on them; for positive widths it is a
  probability measure, with unbounded support when `x n ≥ n + 1`.
* `integrable_exp_expSpreadLaw_iff`, `expMomentIndex_expSpreadLaw`: for positive widths over
  which the scale gains a vanishing fraction of its height, `exp (p · w)` is integrable exactly
  for `p < 1`, and the exponential-moment index is `1`.
* `tailExpMomentIndex_expSpreadLaw_le`, `lintegral_tail_expSpreadLaw_lt_top`,
  `min_le_tailExpMomentIndex_expSpreadLaw`, `mul_le_lintegral_call_expSpreadLaw`,
  `lintegral_tail_expSpreadLaw_eq_top`, `tailExpMomentIndex_expSpreadLaw_le_ofReal`,
  `tailExpMomentIndex_expSpreadLaw_eq_liminf`,
  `tailExpMomentIndex_expSpreadLaw_eq_min`,
  `tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp`,
  `tailExpMomentIndex_expSpreadLaw_le_one`, `tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex`:
  the tail index of the spread law, as described above.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4

## Tags

exponential moment, tail exponential-moment index, absolutely continuous law, uniform mixture,
atomic law, call price decay rate, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-- The uniform law on an interval of positive width is a probability measure. -/
private lemma isProbabilityMeasure_cond_Ioc {a d : ℝ} (hd : 0 < d) :
    IsProbabilityMeasure volume[|Ioc a (a + d)] :=
  cond_isProbabilityMeasure_of_finite (by simp [hd]) measure_Ioc_lt_top.ne

/-- A real sequence with `n + 1 ≤ a n` tends to infinity. -/
private lemma tendsto_atTop_of_natCast_add_one_le {a : ℕ → ℝ} (h : ∀ n : ℕ, (n : ℝ) + 1 ≤ a n) :
    Tendsto a atTop atTop :=
  tendsto_atTop_mono (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (h n))
    tendsto_natCast_atTop_atTop

section Spread

variable (w : ℝ → ℝ) (x δ : ℕ → ℝ)

/-- The measure with mass `exp (−w (x n))` spread uniformly over the interval
`(x n, x n + δ n]`, for each `n`: the mixture of the uniform laws on the intervals, Lebesgue
measure conditioned on each. A term with `δ n ≤ 0` is zero. -/
noncomputable def expSpread : Measure ℝ :=
  expMixture w x fun n ↦ volume[|Ioc (x n) (x n + δ n)]

/-- The law `expAtomLaw w x` with each atom spread uniformly over the interval of width `δ n` to
its right: `expSpread` normalised by the total mass of the atoms, the mixture law of the uniform
laws on the intervals. It is a probability measure when the widths are positive and
`n + 1 ≤ w (x n)`, which makes the masses summable (`isProbabilityMeasure_expSpreadLaw`), and it
has a density (`expSpreadLaw_absolutelyContinuous`). If the total mass of the atoms is infinite
the factor is `∞⁻¹ = 0` and this is the zero measure; an interval of width `δ n ≤ 0` drops its
mass, and the total mass is then less than `1`. -/
noncomputable def expSpreadLaw : Measure ℝ :=
  expMixtureLaw w x fun n ↦ volume[|Ioc (x n) (x n + δ n)]

variable {w x δ}

/-- A lower integral against `expSpread` is the series of the masses times the means of the
integrand under the uniform laws on the intervals. -/
lemma lintegral_expSpread (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expSpread w x δ
      = ∑' n, ENNReal.ofReal (rexp (-w (x n))) * ∫⁻ y, f y ∂volume[|Ioc (x n) (x n + δ n)] :=
  lintegral_expMixture f

/-- **A lower bound of the integrand on each interval bounds the integral from below.** -/
lemma tsum_mul_le_lintegral_expSpread (hδ : ∀ n, 0 < δ n) {f : ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hf : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), c n ≤ f y) :
    ∑' n, ENNReal.ofReal (rexp (-w (x n))) * c n ≤ ∫⁻ y, f y ∂expSpread w x δ :=
  tsum_mul_le_lintegral_expMixture (fun n ↦ isProbabilityMeasure_cond_Ioc (hδ n))
    fun n ↦ ae_cond_of_forall_mem measurableSet_Ioc (hf n)

/-- **An upper bound of the integrand on each interval bounds the integral from above.** -/
lemma lintegral_expSpread_le_tsum_mul {f : ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hf : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), f y ≤ c n) :
    ∫⁻ y, f y ∂expSpread w x δ ≤ ∑' n, ENNReal.ofReal (rexp (-w (x n))) * c n :=
  lintegral_expMixture_le_tsum_mul (fun _ ↦ prob_le_one)
    fun n ↦ ae_cond_of_forall_mem measurableSet_Ioc (hf n)

/-- For positive widths, spreading does not change the total mass. -/
lemma expSpread_univ (hδ : ∀ n, 0 < δ n) : expSpread w x δ univ = expAtoms w x univ :=
  (expMixture_univ fun n ↦ isProbabilityMeasure_cond_Ioc (hδ n)).trans expAtoms_univ.symm

lemma isProbabilityMeasure_expSpreadLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hδ : ∀ n, 0 < δ n) : IsProbabilityMeasure (expSpreadLaw w x δ) :=
  isProbabilityMeasure_expMixtureLaw (tsum_ofReal_exp_neg_ne_top hx)
    fun n ↦ isProbabilityMeasure_cond_Ioc (hδ n)

lemma lintegral_expSpreadLaw (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expSpreadLaw w x δ = (expAtoms w x univ)⁻¹ * ∫⁻ y, f y ∂expSpread w x δ := by
  rw [expAtoms_univ]
  exact lintegral_expMixtureLaw f

/-- A lower integral that is finite against `expSpread` is finite against the spread law. -/
lemma lintegral_expSpreadLaw_lt_top {f : ℝ → ℝ≥0∞} (h : ∫⁻ y, f y ∂expSpread w x δ < ∞) :
    ∫⁻ y, f y ∂expSpreadLaw w x δ < ∞ :=
  lintegral_expMixtureLaw_lt_top h

/-- A lower integral against the spread law is finite exactly when it is against `expSpread`. -/
lemma lintegral_expSpreadLaw_lt_top_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expSpreadLaw w x δ < ∞ ↔ ∫⁻ y, f y ∂expSpread w x δ < ∞ :=
  lintegral_expMixtureLaw_lt_top_iff (tsum_ofReal_exp_neg_ne_top hx) f

/-- **The spread law has a density**: it is a countable mixture of uniform laws on intervals. -/
theorem expSpreadLaw_absolutelyContinuous : expSpreadLaw w x δ ≪ volume :=
  expMixtureLaw_absolutelyContinuous fun _ ↦ cond_absolutelyContinuous

/-- A property of every point of every interval holds almost surely. -/
lemma ae_expSpreadLaw_of_forall {p : ℝ → Prop} (h : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), p y) :
    ∀ᵐ y ∂expSpreadLaw w x δ, p y :=
  ae_expMixtureLaw_of_forall fun n ↦ ae_cond_of_forall_mem measurableSet_Ioc (h n)

/-- The spread law is carried by `(0, ∞)` when the atoms are positive. -/
lemma ae_expSpreadLaw_pos (hx0 : ∀ n, 0 < x n) : ∀ᵐ y ∂expSpreadLaw w x δ, 0 < y :=
  ae_expSpreadLaw_of_forall fun n _ hy ↦ (hx0 n).trans hy.1

/-- For positive widths the spread law has unbounded support when its atoms go to infinity,
`n + 1 ≤ x n`: the interval after an atom beyond `K` lies in `(K, ∞)`. -/
lemma expSpreadLaw_Ioi_ne_zero (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (hδ : ∀ n, 0 < δ n)
    (hx1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ x n) (K : ℝ) : expSpreadLaw w x δ (Ioi K) ≠ 0 := by
  have hK : K < x ⌈K⌉₊ := (Nat.le_ceil K).trans_lt ((lt_add_one _).trans_le (hx1 _))
  have h1 : volume[|Ioc (x ⌈K⌉₊) (x ⌈K⌉₊ + δ ⌈K⌉₊)] (Ioc (x ⌈K⌉₊) (x ⌈K⌉₊ + δ ⌈K⌉₊)) = 1 :=
    cond_apply_self (by simp [hδ _]) measure_Ioc_lt_top.ne
  exact expMixtureLaw_ne_zero (tsum_ofReal_exp_neg_ne_top hx) (n := ⌈K⌉₊) fun h ↦
    one_ne_zero (h1.symm.trans (measure_mono_null (fun y hy ↦ hK.trans hy.1) h))

/-- **The spread law integrates what a summable sequence dominates on the intervals**: if
`|f| ≤ c n` on `(x n, x n + δ n]` and `∑ exp (−w (x n)) · c n` converges, then `f` is
integrable. -/
lemma integrable_expSpreadLaw_of_abs_le {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (expSpreadLaw w x δ))
    {c : ℕ → ℝ} (hc : ∀ n, ∀ y ∈ Ioc (x n) (x n + δ n), |f y| ≤ c n)
    (hsum : Summable fun n ↦ rexp (-w (x n)) * c n) : Integrable f (expSpreadLaw w x δ) :=
  integrable_expMixtureLaw_of_abs_le (fun _ ↦ prob_le_one) hf
    (fun n ↦ ae_cond_of_forall_mem measurableSet_Ioc (hc n)) hsum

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
      refine integrable_expSpreadLaw_of_abs_le hmeas (c := fun n ↦ rexp (p * w (x n)))
        (fun n y hy ↦ ?_) ?_
      · rw [abs_of_pos (exp_pos _)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hmem n hy).1 hp0)
      · simp only [← exp_add]
        refine (Real.summable_exp_nat_mul_of_ge (c := p - 1) (by linarith) (f := fun n ↦ w (x n))
          fun n ↦ by linarith [hx n]).congr fun n ↦ ?_
        ring_nf
    · -- `0 < p < 1`: at most `exp (p · w (x n + δ n))`, eventually `exp ((1 + p) / 2 · w (x n))`
      refine integrable_expSpreadLaw_of_abs_le hmeas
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

/-- A scale that eventually gains at most a fixed amount `G` over each interval gains a vanishing
fraction of its height there, because `w (x n) ≥ n + 1`. -/
lemma eventually_le_one_add_mul_of_le_add (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {G : ℝ}
    (hshort : ∀ᶠ n in atTop, w (x n + δ n) ≤ w (x n) + G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n) := by
  filter_upwards [hshort, eventually_ge_atTop ⌈G / ε⌉₊] with n hn hnG
  have h1 : G ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 (Nat.ceil_le.1 hnG)
  nlinarith [mul_le_mul_of_nonneg_left (hx n) hε.le]

/-- **The exponential-moment index of the spread law is `1`**, under the hypotheses of
`integrable_exp_expSpreadLaw_iff`. -/
theorem expMomentIndex_expSpreadLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hδ : ∀ n, 0 < δ n) (hmono : MonotoneOn w (Ioi 0))
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) :
    expMomentIndex (expSpreadLaw w x δ) w = 1 :=
  expMomentIndex_eq_one_of_integrable_exp_iff fun _ ↦
    integrable_exp_expSpreadLaw_iff hx hx0 hδ hmono hratio

/-! ### The tail index: narrow intervals -/

/-- **For positive widths, spreading the atoms to the right does not raise the tail index**: the
inner integral `∫_0^y exp (q · w u) du` grows with `y`, so each tail integral of the spread law
is at least that of the atoms. -/
theorem tailExpMomentIndex_expSpreadLaw_le (hδ : ∀ n, 0 < δ n) :
    tailExpMomentIndex (expSpreadLaw w x δ) w ≤ tailExpMomentIndex (expAtomLaw w x) w := by
  refine iSup₂_le fun p hp ↦ le_iSup₂_of_le p (lt_of_le_of_lt ?_ hp) le_rfl
  simp only [tailExpIntegral]
  rw [lintegral_expAtomLaw, lintegral_expSpreadLaw]
  exact mul_le_mul' le_rfl (tsum_mul_le_lintegral_expSpread hδ fun n y hy ↦
    lintegral_mono_set (Ioo_subset_Ioo_right hy.1.le))

/-- Widths eventually below a multiple of `exp (−c · w (x n))` are eventually below
`exp (−(c − ε) · w (x n))`, for every `ε > 0`, because `w (x n)` tends to infinity. -/
lemma eventually_le_exp_of_eventually_le_mul_exp (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    {A c : ℝ} (h : ∀ᶠ n in atTop, δ n ≤ A * rexp (-c * w (x n))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, δ n ≤ rexp (-(c - ε) * w (x n)) := by
  filter_upwards [h, eventually_le_exp_mul_of_tendsto_atTop
    (tendsto_atTop_of_natCast_add_one_le hx) A hε] with n hn hA
  calc δ n ≤ A * rexp (-c * w (x n)) := hn
    _ ≤ rexp (ε * w (x n)) * rexp (-c * w (x n)) :=
        mul_le_mul_of_nonneg_right hA (exp_pos _).le
    _ = rexp (-(c - ε) * w (x n)) := by
        rw [← exp_add]
        congr 1
        ring

/-- **Narrow intervals keep the tail integrals finite.** For positive atoms with
`w (x n) ≥ n + 1`, let the scale be nondecreasing on `(0, ∞)` and gain only a vanishing fraction
of its height over each interval, `w (x n + δ n) ≤ (1 + ε) · w (x n)` eventually for every
`ε > 0`, and let the widths be eventually at most `exp (−c · w (x n))`. Then for `0 ≤ q < 1 + c`
a finite tail integral of the atoms at `q` gives a finite tail integral of the spread law at `q`:
for `y` in the `n`-th interval,
`∫_0^y exp (q · w) ≤ ∫_0^{x n} exp (q · w) + δ n · exp (q · w (x n + δ n))`, and the second
terms, weighted by the masses, are eventually at most `exp (−(1 + c − q) / 2 · w (x n))`. -/
theorem lintegral_tail_expSpreadLaw_lt_top (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0))
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) {c : ℝ}
    (hδc : ∀ᶠ n in atTop, δ n ≤ rexp (-c * w (x n))) {q : ℝ} (hq0 : 0 ≤ q) (hqc : q < 1 + c)
    (hfin : tailExpIntegral (expAtomLaw w x) w q < ∞) :
    tailExpIntegral (expSpreadLaw w x δ) w q < ∞ := by
  simp only [tailExpIntegral] at hfin ⊢
  rw [lintegral_expAtomLaw_lt_top_iff hx] at hfin
  refine lintegral_expSpreadLaw_lt_top ((lintegral_expSpread_le_tsum_mul (c := fun n ↦
    (∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u)))
      + ENNReal.ofReal (δ n * rexp (q * w (x n + δ n)))) fun n y hy ↦ ?_).trans_lt ?_)
  · -- the inner integral up to `y`: up to the atom, then the stretch `[x n, y)`
    calc ∫⁻ u in Ioo 0 y, ENNReal.ofReal (rexp (q * w u))
        ≤ ∫⁻ u in Ioo 0 (x n) ∪ Ico (x n) y, ENNReal.ofReal (rexp (q * w u)) :=
          lintegral_mono_set fun u hu ↦ (lt_or_ge u (x n)).elim (fun h ↦ .inl ⟨hu.1, h⟩)
            fun h ↦ .inr ⟨h, hu.2⟩
      _ ≤ (∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u)))
            + ∫⁻ u in Ico (x n) y, ENNReal.ofReal (rexp (q * w u)) := lintegral_union_le _ _ _
      _ ≤ (∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u)))
            + ∫⁻ _ in Ico (x n) y, ENNReal.ofReal (rexp (q * w (x n + δ n))) :=
          add_le_add le_rfl (setLIntegral_mono' measurableSet_Ico fun u hu ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
              (hmono (mem_Ioi.2 ((hx0 n).trans_le hu.1))
                (mem_Ioi.2 ((hx0 n).trans (hy.1.trans_le hy.2)))
                (hu.2.le.trans hy.2)) hq0)))
      _ ≤ _ := by
          rw [setLIntegral_const, Real.volume_Ico, mul_comm (ENNReal.ofReal (rexp _)),
            ← ENNReal.ofReal_mul' (exp_pos _).le]
          gcongr
          linarith [hy.2]
  · simp only [mul_add (ENNReal.ofReal _)]
    rw [ENNReal.tsum_add]
    refine ENNReal.add_lt_top.2 ⟨hfin, ?_⟩
    -- the masses times the extra terms: eventually at most `exp (−(1 + c − q) / 2 · w (x n))`
    obtain ⟨ε, hε, hqε⟩ : ∃ ε : ℝ, 0 < ε ∧ q * ε ≤ (1 + c - q) / 2 := by
      refine ⟨(1 + c - q) / (2 * (q + 1)), div_pos (by linarith) (by linarith), ?_⟩
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) two_pos]
      nlinarith
    have hsum : Summable fun n ↦
        max (rexp (-w (x n)) * (δ n * rexp (q * w (x n + δ n)))) 0 := by
      refine Summable.of_norm_bounded_eventually_nat
        (Real.summable_exp_nat_mul_of_ge (c := -((1 + c - q) / 2)) (by linarith)
          (f := fun n ↦ w (x n)) fun n ↦ by linarith [hx n]) ?_
      filter_upwards [hδc, hratio ε hε] with n hn1 hn2
      have hw0 : 0 ≤ w (x n) := le_trans (by positivity) (hx n)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ((mul_le_mul_of_nonneg_left (mul_le_mul hn1 (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hn2 hq0)) (exp_pos _).le (exp_pos _).le)
          (exp_pos _).le).trans ?_) (exp_pos _).le
      rw [← exp_add, ← exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hqε hw0]
    refine (ENNReal.tsum_le_tsum fun n ↦ ?_).trans_lt hsum.tsum_ofReal_lt_top
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- **Narrow intervals keep the tail index up to `1 + c`.** For positive atoms with
`w (x n) ≥ n + 1`, let the scale be nondecreasing and nonnegative on `(0, ∞)` and gain only a
vanishing fraction of its height over each interval, and let the widths be, for every `ε > 0`,
eventually at most `exp (−(c − ε) · w (x n))`. Then the tail index of the spread law is at least
the smaller of the tail index of the atoms and `1 + c`: below both, the tail integral of the
atoms is finite (`lintegral_tail_lt_top_of_lt_tailExpMomentIndex`), and so is that of the spread
law (`lintegral_tail_expSpreadLaw_lt_top`). -/
theorem min_le_tailExpMomentIndex_expSpreadLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) {c : ℝ}
    (hnarrow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, δ n ≤ rexp (-(c - ε) * w (x n))) :
    min (tailExpMomentIndex (expAtomLaw w x) w) (ENNReal.ofReal (1 + c))
      ≤ tailExpMomentIndex (expSpreadLaw w x δ) w :=
  le_tailExpMomentIndex fun q hq ↦ by
    have hqc : (q : ℝ) < 1 + c := by
      simpa using (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 (lt_min_iff.1 hq).2
    exact lintegral_tail_expSpreadLaw_lt_top hx hx0 hmono hratio
      (hnarrow ((1 + c - q) / 2) (by linarith)) q.coe_nonneg (by linarith)
      (lintegral_tail_lt_top_of_lt_tailExpMomentIndex hpos (lt_min_iff.1 hq).1)

/-! ### The tail index: wide intervals -/

/-- **The call struck at an atom is worth at least a quarter of the width times the mass of the
atom**, under the spread law: the call struck at `x n` pays at least `δ n / 2` on the upper half
of the `n`-th interval. The price is a lower integral: no finite mean is assumed. -/
lemma mul_le_lintegral_call_expSpreadLaw {n : ℕ} (hδn : 0 < δ n) :
    (expAtoms w x univ)⁻¹ * (ENNReal.ofReal (rexp (-w (x n))) * ENNReal.ofReal (δ n / 4))
      ≤ ∫⁻ y, ENNReal.ofReal (max (y - x n) 0) ∂expSpreadLaw w x δ :=
  calc (expAtoms w x univ)⁻¹ * (ENNReal.ofReal (rexp (-w (x n))) * ENNReal.ofReal (δ n / 4))
      ≤ (expAtoms w x univ)⁻¹ * (ENNReal.ofReal (rexp (-w (x n)))
          * ∫⁻ y, ENNReal.ofReal (max (y - x n) 0) ∂volume[|Ioc (x n) (x n + δ n)]) := by
        gcongr
        calc ENNReal.ofReal (δ n / 4)
            = (volume (Ioc (x n) (x n + δ n)))⁻¹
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

/-- **Intervals that are frequently wide make the tail integrals above `1 + c` infinite.** For
positive atoms with `w (x n) ≥ n + 1` and a scale that is nondecreasing on `(0, ∞)`, if
`δ n ≥ exp (−c · w (x n))` for infinitely many `n`, the tail integral of the spread law at every
`q > 1 + c` with `q ≥ 0` is infinite. The call struck at `x n` is worth at least a multiple of
`δ n · exp (−w (x n)) ≥ exp (−(1 + c) · w (x n))` (`mul_le_lintegral_call_expSpreadLaw`), and
`w (x n)` tends to infinity
(`lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call`). -/
theorem lintegral_tail_expSpreadLaw_eq_top (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0)) {c : ℝ}
    (hwide : ∃ᶠ n in atTop, rexp (-c * w (x n)) ≤ δ n) {q : ℝ} (hq0 : 0 ≤ q)
    (hcq : 1 + c < q) :
    tailExpIntegral (expSpreadLaw w x δ) w q = ∞ := by
  refine lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call (K := x) hmono
    (tendsto_atTop_of_natCast_add_one_le hx) (a := (expAtoms w x univ)⁻¹.toReal / 4)
    (div_pos (toReal_inv_expAtoms_univ_pos hx) (by norm_num)) hq0 hcq
    (hwide.mono fun n hn ↦ ⟨hx0 n, ?_⟩)
  calc ENNReal.ofReal ((expAtoms w x univ)⁻¹.toReal / 4 * rexp (-(1 + c) * w (x n)))
      ≤ ENNReal.ofReal ((expAtoms w x univ)⁻¹.toReal * (rexp (-w (x n)) * (δ n / 4))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : rexp (-(1 + c) * w (x n)) = rexp (-w (x n)) * rexp (-c * w (x n)) := by
          rw [← exp_add]
          congr 1
          ring
        rw [h1]
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn
          (exp_pos (-w (x n))).le) (toReal_inv_expAtoms_univ_pos hx).le]
    _ = (expAtoms w x univ)⁻¹
          * (ENNReal.ofReal (rexp (-w (x n))) * ENNReal.ofReal (δ n / 4)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (exp_pos _).le,
          ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 expAtoms_univ_ne_zero)]
    _ ≤ _ := mul_le_lintegral_call_expSpreadLaw ((exp_pos _).trans_le hn)

/-- **Intervals that are frequently wide bring the tail index down to `1 + c`.** For positive
atoms with `w (x n) ≥ n + 1` and a scale that is nondecreasing on `(0, ∞)`, if for every `ε > 0`
the width `δ n` is at least `exp (−(c + ε) · w (x n))` for infinitely many `n`, the tail index of
the spread law is at most `1 + c` (`lintegral_tail_expSpreadLaw_eq_top`). -/
theorem tailExpMomentIndex_expSpreadLaw_le_ofReal (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0)) {c : ℝ}
    (hwide : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, rexp (-(c + ε) * w (x n)) ≤ δ n) :
    tailExpMomentIndex (expSpreadLaw w x δ) w ≤ ENNReal.ofReal (1 + c) := by
  refine tailExpMomentIndex_le fun p hp ↦ ?_
  have hp' : 1 + c < p := by
    by_contra h
    exact hp.not_ge (by simpa using ENNReal.ofReal_le_ofReal (not_lt.1 h))
  exact lintegral_tail_expSpreadLaw_eq_top hx hx0 hmono
    (hwide ((p - (1 + c)) / 2) (by linarith)) p.coe_nonneg (by linarith)

/-- Widths frequently above a positive multiple of `exp (−c · w (x n))` are frequently above
`exp (−(c + ε) · w (x n))`, for every `ε > 0`, because `w (x n)` tends to infinity. -/
lemma frequently_exp_le_of_frequently_mul_exp_le (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    {a c : ℝ} (ha : 0 < a) (h : ∃ᶠ n in atTop, a * rexp (-c * w (x n)) ≤ δ n) (ε : ℝ)
    (hε : 0 < ε) : ∃ᶠ n in atTop, rexp (-(c + ε) * w (x n)) ≤ δ n := by
  refine (h.and_eventually (eventually_le_exp_mul_of_tendsto_atTop
    (tendsto_atTop_of_natCast_add_one_le hx) a⁻¹ hε)).mono fun n hn ↦ le_trans ?_ hn.1
  calc rexp (-(c + ε) * w (x n)) = (rexp (ε * w (x n)))⁻¹ * rexp (-c * w (x n)) := by
        rw [← Real.exp_neg, ← exp_add]
        congr 1
        ring
    _ ≤ a * rexp (-c * w (x n)) :=
        mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ ha hn.2) (exp_pos _).le

/-- A rate bound: if `-log δ n / w (x n)` exceeds `a ≥ 0`, the width is at most
`exp (−a · w (x n))`. -/
private lemma le_exp_of_lt_log_div {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hδn : 0 < δ n)
    (hw : 0 < w (x n))
    (h : ENNReal.ofReal a < ENNReal.ofReal (Real.log (δ n)⁻¹) / ENNReal.ofReal (w (x n))) :
    δ n ≤ rexp (-a * w (x n)) := by
  have h' : ENNReal.ofReal a * ENNReal.ofReal (w (x n))
      < ENNReal.ofReal (Real.log (δ n)⁻¹) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl ENNReal.ofReal_ne_top)).1 h
  rw [← ENNReal.ofReal_mul ha] at h'
  have h'' : a * w (x n) < Real.log (δ n)⁻¹ :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg ha hw.le)).1 h'
  have h3 : rexp (a * w (x n)) < (δ n)⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 hδn)]
    exact Real.exp_lt_exp.2 h''
  rw [neg_mul, Real.exp_neg]
  have h4 := (inv_lt_inv₀ (inv_pos.2 hδn) (exp_pos _)).2 h3
  rw [inv_inv] at h4
  exact le_of_lt h4

/-- The converse rate bound: if `-log δ n / w (x n)` is below `a > 0`, the width is at least
`exp (−a · w (x n))`. -/
private lemma exp_le_of_gt_log_div {n : ℕ} {a : ℝ} (ha : 0 < a) (hδn : 0 < δ n)
    (hw : 0 < w (x n))
    (h : ENNReal.ofReal (Real.log (δ n)⁻¹) / ENNReal.ofReal (w (x n)) < ENNReal.ofReal a) :
    rexp (-a * w (x n)) ≤ δ n := by
  have h' : ENNReal.ofReal (Real.log (δ n)⁻¹)
      ≤ ENNReal.ofReal a * ENNReal.ofReal (w (x n)) :=
    (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl ENNReal.ofReal_ne_top)).1 (le_of_lt h)
  rw [← ENNReal.ofReal_mul ha.le] at h'
  have h'' : Real.log (δ n)⁻¹ ≤ a * w (x n) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'
  have h3 : (δ n)⁻¹ ≤ rexp (a * w (x n)) := by
    rw [← Real.exp_log (inv_pos.2 hδn)]
    exact Real.exp_le_exp.2 h''
  have h4 := inv_anti₀ (inv_pos.2 hδn) h3
  rw [inv_inv] at h4
  rw [neg_mul, Real.exp_neg]
  exact h4

/-- **The tail index of the spread law, at the exponential rate of the widths.** For positive
atoms with `w (x n) ≥ n + 1` and positive widths eventually at most `1`, on a scale that is
nondecreasing and nonnegative on `(0, ∞)` and gains a vanishing fraction of its height over each
interval, the tail index of the spread law is the smaller of the tail index `p̂` of the atoms and
`1 + λ`, where `λ` is the `liminf` in `[0, ∞]` of `−log (δ n) / w (x n)`, the exponential rate at
which the widths decay along the atoms. The statements
`tailExpMomentIndex_expSpreadLaw_eq_min` and
`tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp` are the cases of an exact rate
`λ = c` with `c > 0` and of `λ = ∞`. -/
theorem tailExpMomentIndex_expSpreadLaw_eq_liminf (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hδ : ∀ n, 0 < δ n) (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n))
    (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1) :
    tailExpMomentIndex (expSpreadLaw w x δ) w
      = min (tailExpMomentIndex (expAtomLaw w x) w)
          (1 + Filter.liminf (fun n : ℕ ↦
            ENNReal.ofReal (Real.log (δ n)⁻¹) / ENNReal.ofReal (w (x n))) atTop) := by
  set rate : ℝ≥0∞ := Filter.liminf (fun n : ℕ ↦
    ENNReal.ofReal (Real.log (δ n)⁻¹) / ENNReal.ofReal (w (x n))) atTop with hratelim
  have hw0 : ∀ n : ℕ, 0 < w (x n) := fun n ↦
    lt_of_lt_of_le (show (0 : ℝ) < (n : ℝ) + 1 by positivity) (hx n)
  refine le_antisymm (le_min (tailExpMomentIndex_expSpreadLaw_le hδ) ?_) ?_
  · -- above `1 + rate`: apply `tailExpMomentIndex_expSpreadLaw_le_ofReal` at `c = rate.toReal`
    rcases eq_or_ne rate ⊤ with hratetop | hratene
    · rw [hratetop, add_top]
      exact le_top
    · have hratefin : ENNReal.ofReal (1 + rate.toReal) = (1 : ℝ≥0∞) + rate := by
        rw [ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hratene]
      refine le_trans (tailExpMomentIndex_expSpreadLaw_le_ofReal hx hx0 hmono (c := rate.toReal)
        fun ε hε ↦ ?_) (le_of_eq hratefin)
      -- the liminf is below `rate + ε`, so `-log δ n / w (x n)` is frequently below it and the
      -- widths are frequently above `exp (−(rate + ε) · w (x n))`
      have hf : ∃ᶠ n in atTop,
          ENNReal.ofReal (Real.log (δ n)⁻¹) / ENNReal.ofReal (w (x n))
            < ENNReal.ofReal (rate.toReal + ε) := by
        by_contra hcon
        push Not at hcon
        have hge : ENNReal.ofReal (rate.toReal + ε) ≤ rate :=
          (le_liminf_of_le (by isBoundedDefault) hcon).trans
            (le_of_eq hratelim.symm)
        have hlt : rate < ENNReal.ofReal (rate.toReal + ε) := by
          calc rate = ENNReal.ofReal rate.toReal := (ENNReal.ofReal_toReal hratene).symm
            _ < ENNReal.ofReal (rate.toReal + ε) :=
              (ENNReal.ofReal_lt_ofReal_iff (by
                linarith [hε, ENNReal.toReal_nonneg (a := rate)])).2
                (by linarith [hε, ENNReal.toReal_nonneg (a := rate)])
        exact absurd (lt_of_lt_of_le hlt hge) (lt_irrefl rate)
      refine hf.mono fun n hn ↦
        exp_le_of_gt_log_div (by linarith [hε, ENNReal.toReal_nonneg (a := rate)]) (hδ n) (hw0 n) hn
  · -- below the minimum: `q − 1 < rate` gives a rate `c` with `q < 1 + c` and narrow widths
    refine le_tailExpMomentIndex fun q hq ↦ ?_
    obtain ⟨hqp, hqrate⟩ := lt_min_iff.1 hq
    rcases lt_or_ge (q : ℝ) 1 with hq1 | hq1
    · -- `q < 1`: the widths being eventually at most `1` is a narrow rate `c = 0`
      refine lintegral_tail_expSpreadLaw_lt_top hx hx0 hmono hratio (c := 0)
        (hq0 := q.coe_nonneg) (hqc := by linarith) (hδc := ?_)
        (hfin := lintegral_tail_lt_top_of_lt_tailExpMomentIndex hpos hqp)
      refine hδ1.mono fun n hn1 ↦ ?_
      simpa using hn1
    · -- `q ≥ 1`: `ofReal (q − 1) < rate` gives a rate strictly between `q − 1` and `rate`
      have hqrate' : ENNReal.ofReal ((q : ℝ) - 1) < rate := by
        by_contra h
        push Not at h
        have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal ((q : ℝ) - 1) = (q : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
            (sub_nonneg.2 hq1),
            show ((1 : ℝ) + ((q : ℝ) - 1)) = (q : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
        have hle : (1 : ℝ≥0∞) + rate ≤ (q : ℝ≥0∞) := by
          rw [← h1]
          exact add_le_add (le_refl 1) h
        exact not_le.2 hqrate hle
      -- below `1 + rate`: pick the rate first, then the widths follow
      rcases eq_or_ne rate ⊤ with hratetop | hratene
      · -- `rate = ⊤`: every finite rate `q` has `q < 1 + q`, and the widths are eventually
        -- below `exp (−q · w (x n))`
        refine lintegral_tail_expSpreadLaw_lt_top hx hx0 hmono hratio (c := (q : ℝ))
          (hq0 := q.coe_nonneg) (hqc := by linarith)
          (hfin := lintegral_tail_lt_top_of_lt_tailExpMomentIndex hpos hqp)
          (hδc := (eventually_lt_of_lt_liminf (by
            rw [← hratelim, hratetop]
            exact ENNReal.ofReal_lt_top)).mono fun n hn ↦
            le_exp_of_lt_log_div q.coe_nonneg (hδ n) (hw0 n) hn)
      · -- `rate < ⊤`: the rate `((q − 1) + rate.toReal) / 2` sits strictly between
        -- `q − 1` and `rate`, so `q < 1 + c` and the widths are narrow at it
        have hqrater : (q : ℝ) - 1 < rate.toReal := by
          have h2 : ENNReal.ofReal ((q : ℝ) - 1) < ENNReal.ofReal rate.toReal :=
            hqrate'.trans_eq (ENNReal.ofReal_toReal hratene).symm
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.2 hq1)).1 h2
        have hc1 : (q : ℝ) - 1 < ((q : ℝ) - 1 + rate.toReal) / 2 := by linarith
        have hc2 : ((q : ℝ) - 1 + rate.toReal) / 2 < rate.toReal := by linarith
        have hmid : ENNReal.ofReal (((q : ℝ) - 1 + rate.toReal) / 2) < rate := by
          have h5 : ENNReal.ofReal (((q : ℝ) - 1 + rate.toReal) / 2)
              < ENNReal.ofReal rate.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).2 hc2
          rwa [ENNReal.ofReal_toReal hratene] at h5
        refine lintegral_tail_expSpreadLaw_lt_top hx hx0 hmono hratio
          (c := ((q : ℝ) - 1 + rate.toReal) / 2) (hq0 := q.coe_nonneg)
          (hqc := by linarith)
          (hfin := lintegral_tail_lt_top_of_lt_tailExpMomentIndex hpos hqp)
          (hδc := (eventually_lt_of_lt_liminf (by
            rw [← hratelim]
            exact hmid)).mono
          fun n hn ↦ le_exp_of_lt_log_div
            (le_trans (show (0 : ℝ) ≤ (q : ℝ) - 1 by linarith) hc1.le)
            (hδ n) (hw0 n) hn)

/-- **The tail index of the spread law is `min (p̂, 1 + c)`** when the widths decay at the
exponential rate `c` along the atoms. For positive atoms with `w (x n) ≥ n + 1` and positive
widths, let the scale be nondecreasing and nonnegative on `(0, ∞)` and gain only a vanishing
fraction of its height over each interval, and let the widths be, for every `ε > 0`, eventually
at most `exp (−(c − ε) · w (x n))` and frequently at least `exp (−(c + ε) · w (x n))`. Then the
tail index of the spread law is the smaller of the tail index `p̂` of the atoms and `1 + c`
(`tailExpMomentIndex_expSpreadLaw_le`, `tailExpMomentIndex_expSpreadLaw_le_ofReal`,
`min_le_tailExpMomentIndex_expSpreadLaw`). -/
theorem tailExpMomentIndex_expSpreadLaw_eq_min (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hδ : ∀ n, 0 < δ n) (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) {c : ℝ}
    (hnarrow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, δ n ≤ rexp (-(c - ε) * w (x n)))
    (hwide : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, rexp (-(c + ε) * w (x n)) ≤ δ n) :
    tailExpMomentIndex (expSpreadLaw w x δ) w
      = min (tailExpMomentIndex (expAtomLaw w x) w) (ENNReal.ofReal (1 + c)) :=
  le_antisymm (le_min (tailExpMomentIndex_expSpreadLaw_le hδ)
      (tailExpMomentIndex_expSpreadLaw_le_ofReal hx hx0 hmono hwide))
    (min_le_tailExpMomentIndex_expSpreadLaw hx hx0 hmono hpos hratio hnarrow)

/-- **Widths below every exponential keep the tail index of the atoms.** For positive atoms with
`w (x n) ≥ n + 1` and positive widths, let the scale be nondecreasing and nonnegative on `(0, ∞)`
and gain only a vanishing fraction of its height over each interval. If for every real `c` the
widths are eventually at most `exp (−c · w (x n))`, the tail index of the spread law is the tail
index `p̂` of the atoms: it is at least `min (p̂, 1 + c)` for every `c`
(`min_le_tailExpMomentIndex_expSpreadLaw`) and at most `p̂`
(`tailExpMomentIndex_expSpreadLaw_le`). -/
theorem tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp
    (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (hx0 : ∀ n, 0 < x n) (hδ : ∀ n, 0 < δ n)
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n))
    (hnarrow : ∀ c : ℝ, ∀ᶠ n in atTop, δ n ≤ rexp (-c * w (x n))) :
    tailExpMomentIndex (expSpreadLaw w x δ) w = tailExpMomentIndex (expAtomLaw w x) w := by
  refine le_antisymm (tailExpMomentIndex_expSpreadLaw_le hδ) (le_of_forall_lt fun q hq ↦ ?_)
  exact (lt_min hq ((ENNReal.lt_ofReal_iff_toReal_lt hq.ne_top).2 (lt_one_add _))).trans_le
    (min_le_tailExpMomentIndex_expSpreadLaw hx hx0 hmono hpos hratio (c := q.toReal)
      fun ε _ ↦ hnarrow (q.toReal - ε))

/-- **Intervals that are frequently wider than a positive constant bring the tail index down to
`1`.** For positive atoms with `w (x n) ≥ n + 1` and a scale that is nondecreasing on `(0, ∞)`,
if `δ n ≥ d > 0` for infinitely many `n`, the tail index of the spread law is at most `1`:
`tailExpMomentIndex_expSpreadLaw_le_ofReal` at `c = 0`. -/
theorem tailExpMomentIndex_expSpreadLaw_le_one (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx0 : ∀ n, 0 < x n) (hmono : MonotoneOn w (Ioi 0)) {d : ℝ} (hd : 0 < d)
    (hδ : ∃ᶠ n in atTop, d ≤ δ n) : tailExpMomentIndex (expSpreadLaw w x δ) w ≤ 1 := by
  simpa using tailExpMomentIndex_expSpreadLaw_le_ofReal hx hx0 hmono
    (frequently_exp_le_of_frequently_mul_exp_le hx hd (c := 0)
      (hδ.mono fun n hn ↦ by simpa using hn))

/-- **For intervals of a width bounded below by a positive constant the two indices agree.**
Under the hypotheses of `expMomentIndex_expSpreadLaw`, for a scale that dominates the logarithm
and widths `δ n ≥ d > 0`, the tail index of the spread law is its exponential-moment index, which
is `1` (`tailExpMomentIndex_expSpreadLaw_le_one`, `expMomentIndex_expSpreadLaw`). -/
theorem tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex
    (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (hx0 : ∀ n, 0 < x n)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun y ↦ w y / Real.log y) atTop atTop)
    (hratio : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n)) {d : ℝ}
    (hd : 0 < d) (hδ : ∀ n, d ≤ δ n) :
    tailExpMomentIndex (expSpreadLaw w x δ) w = expMomentIndex (expSpreadLaw w x δ) w := by
  have hδ0 (n : ℕ) : 0 < δ n := hd.trans_le (hδ n)
  have := isProbabilityMeasure_expSpreadLaw hx hδ0
  exact le_antisymm
    ((tailExpMomentIndex_expSpreadLaw_le_one hx hx0 hmono hd (.of_forall hδ)).trans_eq
      (expMomentIndex_expSpreadLaw hx hx0 hδ0 hmono hratio).symm)
    (expMomentIndex_le_tailExpMomentIndex hmono hw)

end Spread

/-! ### Sharp rises: the law that separates the indices -/

variable {w : ℝ → ℝ}

/-- **A law with a density separates the two indices of a scale with sharp rises.** Let `w` be
nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. If `w` has sharp rises,
there is a probability law with a density, carried by `(0, ∞)`, with all moments finite and
unbounded support, whose exponential-moment index is `1` and whose tail index is greater than
`1`. In the proof the law is a spread law (`expSpreadLaw`): atoms at sharp rises after which the
scale gains at most `1` over a short stretch
(`frequently_lintegral_exp_lt_and_exists_le_add_one`, `exists_atoms_tailExpMomentIndex_ge`), each
spread over an interval within that stretch of width at most `exp (−ε · w (x n))`, which keeps
the tail index above `1` (`min_le_tailExpMomentIndex_expSpreadLaw`). The statement asserts that
such a law exists, not its form. -/
theorem exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) (h : ¬HasNoSharpRises w) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ ≪ volume ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      expMomentIndex ρ w = 1 ∧ 1 < tailExpMomentIndex ρ w := by
  obtain ⟨ε₀, hε₀, hfreq₀⟩ := not_hasNoSharpRises_iff.1 h
  -- a sharp rise for `ε₀` is one for `ε = min ε₀ 1`
  obtain ⟨ε, hε, hε1, hεε₀⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε₀ :=
    ⟨min ε₀ 1, lt_min hε₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  have hfreq : ∃ᶠ x in atTop, ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))
      < ENNReal.ofReal (rexp ((1 - ε) * w x)) :=
    (hfreq₀.and_eventually (eventually_gt_atTop 0)).mono fun x hx ↦ hx.1.trans_le
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith) (hpos x hx.2))))
  -- atoms at sharp rises, each followed by a stretch of width `δ' n` over which `w` gains `≤ 1`
  obtain ⟨x, hgain, hxw, hx1, -, htail⟩ := exists_atoms_tailExpMomentIndex_ge hmono hpos hw hε
    (frequently_lintegral_exp_lt_and_exists_le_add_one hmono hε1 hfreq)
  choose δ' hδ'0 hδ' using hgain
  have hx0 (n : ℕ) : 0 < x n := (by positivity : (0 : ℝ) < n + 1).trans_le (hx1 n)
  -- the widths: within that stretch, and at most `exp (−ε · w (x n))`
  obtain ⟨δ, hδ0, hδδ', hδexp⟩ : ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ (∀ n, δ n ≤ δ' n) ∧
      ∀ n, δ n ≤ rexp (-ε * w (x n)) :=
    ⟨fun n ↦ min (δ' n) (rexp (-ε * w (x n))), fun n ↦ lt_min (hδ'0 n) (exp_pos _),
      fun n ↦ min_le_left _ _, fun n ↦ min_le_right _ _⟩
  have hratio := eventually_le_one_add_mul_of_le_add (δ := δ) hxw (G := 1)
    (.of_forall fun n ↦ (hmono (mem_Ioi.2 (by linarith [hx0 n, hδ0 n]))
      (mem_Ioi.2 (by linarith [hx0 n, hδ'0 n])) (add_le_add le_rfl (hδδ' n))).trans (hδ' n))
  have := isProbabilityMeasure_expSpreadLaw hxw hδ0
  refine ⟨expSpreadLaw w x δ, this, expSpreadLaw_absolutelyContinuous, ae_expSpreadLaw_pos hx0,
    integrable_pow_of_integrable_exp_mul_of_tendsto_div_log hw
      ((ae_expSpreadLaw_pos hx0).mono fun _ h ↦ h.le) (half_pos one_pos)
      ((integrable_exp_expSpreadLaw_iff hxw hx0 hδ0 hmono hratio).2 (by norm_num)),
    expSpreadLaw_Ioi_ne_zero hxw hδ0 hx1,
    expMomentIndex_expSpreadLaw hxw hx0 hδ0 hmono hratio, ?_⟩
  -- the tail index is at least `min (p̂, 1 + ε)`, and the tail index `p̂` of the atoms is `≥ 1 + ε`
  refine lt_of_lt_of_le ?_ (min_le_tailExpMomentIndex_expSpreadLaw hxw hx0 hmono hpos hratio
    (c := ε) (eventually_le_exp_of_eventually_le_mul_exp hxw (A := 1)
      (.of_forall fun n ↦ (hδexp n).trans_eq (one_mul _).symm)))
  rw [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one, min_eq_right htail]
  exact ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε).ne'

/-- **The two indices agree for every law exactly when the scale has no sharp rises.** For a
scale that is nondecreasing and nonnegative on `(0, ∞)` and dominates the logarithm,
`tailExpMomentIndex ρ w = expMomentIndex ρ w` for every probability law `ρ` on the nonnegative
reals with all moments finite and unbounded support, `ρ (K, ∞) ≠ 0` for every `K`, if and only if
`w` satisfies Gulisashvili's condition. These are the laws of the conjecture: an asset price at
the maturity that is nonnegative, has all moments and makes every call worth something. Under the
condition the indices agree without the moments and without the support
(`tailExpMomentIndex_le_expMomentIndex`, `expMomentIndex_le_tailExpMomentIndex`); the statement
keeps both so that the law which separates the indices of a scale with sharp rises
(`exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`) is of the class the
equivalence is about. -/
theorem forall_tailExpMomentIndex_eq_expMomentIndex_iff (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) :
    (∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → (∀ᵐ x ∂ρ, 0 ≤ x) →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) → (∀ K, ρ (Ioi K) ≠ 0) →
      tailExpMomentIndex ρ w = expMomentIndex ρ w) ↔ HasNoSharpRises w := by
  refine ⟨fun h ↦ ?_,
    fun h ρ _ hρ _ _ ↦ le_antisymm ?_ (expMomentIndex_le_tailExpMomentIndex hmono hw)⟩
  · by_contra hns
    obtain ⟨ρ, hρ, -, hρ0, hmom, hsupp, hidx, htail⟩ :=
      exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises hmono hpos hw hns
    exact htail.ne' ((h ρ hρ (hρ0.mono fun _ h ↦ h.le) hmom hsupp).trans hidx)
  · exact tailExpMomentIndex_le_expMomentIndex hmono hw hρ h

end MathFinLib
