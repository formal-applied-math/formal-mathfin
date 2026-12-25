/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Sharpe ratio and Kelly criterion

Two classical performance and money-management identities:

* **Sharpe ratio** `S(μ, r_f, σ) = (μ - r_f) / σ` measures excess return per unit
  of risk. If the mean and risk-free benchmark scale by `T` and the standard
  deviation by `√T`, the ratio scales by `√T`. The moment scaling occurs, for
  example, when summing iid returns with a finite variance and adding the
  one-period risk-free benchmark across periods.
* **Kelly fraction** `f*(p, b) = (p·b - q) / b` (with `q = 1 - p`) is the
  *critical point* (`g'(f*) = 0`, the first-order condition — what is proved
  here as `kellyGrowth_deriv_at_kelly`) of the expected log-growth
  `g(f) = p · log(1 + f·b) + q · log(1 - f)` under a binary bet with
  win-probability `p` and payoff ratio `b`. The winning and losing wealths
  at this fraction reduce to `p(b + 1)` and `(1 − p)(b + 1)/b`. The global
  growth bound `kelly_log_le` is proved in `Choice/Performance/KellyNumeraire.lean`.

## Main definitions

* `sharpeRatio`: the Sharpe ratio `(μ − r_f) / σ`.
* `kellyFraction`: the Kelly fraction `f* = (p·b − (1 − p)) / b`.
* `kellyGrowth`: the expected log-growth of a binary bet at fraction `f`,
  `p · log(1 + f·b) + (1 − p) · log(1 − f)`.

## Main results

* `sharpeRatio_scale_invariant`: `S(λμ, λr_f, λσ) = S(μ, r_f, σ)` for `λ ≠ 0`.
* `sharpeRatio_translation_invariant`: shift cancels in the excess return.
* `sharpeRatio_affine_invariant`: full affine invariance, scale + shift.
* `sharpeRatio_affine_signed`: with `|c|`-volatility convention, the Sharpe
  ratio picks up `sign(c)` under `X ↦ c·X + d`.
* `sharpeRatio_scaleT`: `S_T = √T · S_1` for mean scaling by T and volatility scaling by √T.
* `kellyGOPWealth_win`, `kellyGOPWealth_lose`: wealth in the two outcomes at the Kelly fraction.
* `kellyFraction_lt_one`: the Kelly fraction leaves positive wealth in the losing state.
* `kellyGrowth_deriv_at_kelly`: first-order optimality `g'(f*) = 0`.

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], Ch 10; Ch 5.5
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], Ch 14
* [J. L. Kelly, *A new interpretation of information rate*][Kelly1956]
* [Sharpe (1966)][Sharpe1966]
* [Thorp (2006)][Thorp2006]

## Tags

Sharpe ratio, Kelly criterion, excess return per risk, time aggregation, money management,
log-growth, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Real

/-- **The "ratio scale invariance" algebraic master**: `(c·a − c·b) / (c·d) =
(a − b) / d` for `c ≠ 0`.

The same identity drives the scale invariance of every "difference-over-stdev"
performance ratio: `Sharpe`, `Sortino`, `Treynor`, `Information ratio` are
all instances. Naming the algebraic fact factors the work — each ratio's
`*_scale_invariant` lemma is a one-line application. -/
lemma diff_div_scale_invariant {c : ℝ} (hc : c ≠ 0) (a b d : ℝ) :
    (c * a - c * b) / (c * d) = (a - b) / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · field_simp

/-- Sharpe ratio `(μ - r_f) / σ`. -/
noncomputable def sharpeRatio (μ r_f σ : ℝ) : ℝ := (μ - r_f) / σ

/-- **Scale invariance**: the Sharpe ratio is invariant under uniform scaling
of mean, risk-free rate, and volatility. One-line consequence of the
`diff_div_scale_invariant` master. -/
lemma sharpeRatio_scale_invariant {c : ℝ} (hc : c ≠ 0) (μ r_f σ : ℝ) :
    sharpeRatio (c * μ) (c * r_f) (c * σ) = sharpeRatio μ r_f σ := by
  unfold sharpeRatio
  exact diff_div_scale_invariant hc μ r_f σ

/-- **The "affine ratio invariance" algebraic master**: the ratio
`(c·a + d − (c·b + d)) / (c·e)` collapses to `(a − b) / e` for `c ≠ 0`.
The shift `d` cancels in the numerator; the scale `c` cancels between
numerator and denominator. -/
lemma diff_div_affine_invariant {c : ℝ} (hc : c ≠ 0) (a b d e : ℝ) :
    (c * a + d - (c * b + d)) / (c * e) = (a - b) / e := by
  rw [show c * a + d - (c * b + d) = c * a - c * b from by ring]
  exact diff_div_scale_invariant hc a b e

/-- **Signed affine invariance algebraic master**: when the denominator
scales as `|c|` (the natural scaling of a standard deviation under
`X ↦ c·X + d`, since `Var(cX + d) = c² · Var(X)`), the ratio picks up
`sign(c)`. -/
lemma diff_div_affine_signed {c : ℝ} (hc : c ≠ 0) (a b d e : ℝ) :
    (c * a + d - (c * b + d)) / (|c| * e) = Real.sign c * ((a - b) / e) := by
  rw [show c * a + d - (c * b + d) = c * (a - b) from by ring]
  by_cases he : e = 0
  · subst he; simp
  · rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
    · rw [abs_of_neg hc_neg, Real.sign_of_neg hc_neg]
      field_simp
    · exact absurd hc_zero hc
    · rw [abs_of_pos hc_pos, Real.sign_of_pos hc_pos]
      field_simp

/-- **Translation invariance of the Sharpe ratio**: shifting the mean and
risk-free rate by the same additive constant preserves `S = (μ − r_f)/σ`,
since the shift cancels in the excess return. -/
lemma sharpeRatio_translation_invariant (μ r_f σ b : ℝ) :
    sharpeRatio (μ + b) (r_f + b) σ = sharpeRatio μ r_f σ := by
  unfold sharpeRatio; ring_nf

/-- **Full affine invariance of the Sharpe ratio (signed-σ convention)**:
under the joint substitution `μ → c·μ + d`, `r_f → c·r_f + d`, `σ → c·σ`,
the Sharpe ratio is invariant for any `c ≠ 0`. The shift cancels in the
excess, and the scale cancels in the ratio. -/
lemma sharpeRatio_affine_invariant {c : ℝ} (hc : c ≠ 0) (μ r_f σ d : ℝ) :
    sharpeRatio (c * μ + d) (c * r_f + d) (c * σ) = sharpeRatio μ r_f σ := by
  unfold sharpeRatio
  exact diff_div_affine_invariant hc μ r_f d σ

/-- **Sign-aware affine invariance** (natural `|c|`-volatility convention):
since `StDev(cX + d) = |c| · StDev(X)`, the Sharpe ratio under the joint
substitution flips sign when `c < 0`. -/
lemma sharpeRatio_affine_signed {c : ℝ} (hc : c ≠ 0) (μ r_f σ d : ℝ) :
    sharpeRatio (c * μ + d) (c * r_f + d) (|c| * σ) =
      Real.sign c * sharpeRatio μ r_f σ := by
  unfold sharpeRatio
  exact diff_div_affine_signed hc μ r_f d σ

/-- **Sharpe `√T`-scaling**: multiplying the mean and risk-free benchmark by `T > 0`
and the volatility by `√T` multiplies the Sharpe ratio by `√T`. -/
lemma sharpeRatio_scaleT {μ r_f σ T : ℝ} (hT : 0 < T) (hσ : σ ≠ 0) :
    sharpeRatio (T * μ) (T * r_f) (σ * Real.sqrt T) =
      Real.sqrt T * sharpeRatio μ r_f σ := by
  unfold sharpeRatio
  have h_sqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have h_sqrtT_ne : Real.sqrt T ≠ 0 := h_sqrtT_pos.ne'
  have h_T_eq : T = Real.sqrt T * Real.sqrt T := by
    rw [← Real.sqrt_mul hT.le, Real.sqrt_mul_self hT.le]
  -- Rewrite the LHS numerator using T = √T · √T
  rw [show T * μ - T * r_f =
      Real.sqrt T * Real.sqrt T * (μ - r_f) from by rw [← h_T_eq]; ring]
  field_simp

/-- Kelly fraction `f* = (p·b - q) / b`, where `q = 1 - p`. -/
noncomputable def kellyFraction (p b : ℝ) : ℝ := (p * b - (1 - p)) / b

/-- Expected log-growth of a binary bet at fraction `f`:
`p · log(1 + f·b) + (1 - p) · log(1 - f)`. -/
noncomputable def kellyGrowth (p b f : ℝ) : ℝ :=
  p * Real.log (1 + f * b) + (1 - p) * Real.log (1 - f)

/-- The winning wealth at the Kelly fraction is `p(b + 1)`. -/
lemma kellyGOPWealth_win {p b : ℝ} (hb : b ≠ 0) :
    1 + kellyFraction p b * b = p * (b + 1) := by
  rw [kellyFraction, div_mul_cancel₀ _ hb]
  ring

/-- The losing wealth at the Kelly fraction is `(1 − p)(b + 1)/b`. -/
lemma kellyGOPWealth_lose {p b : ℝ} (hb : b ≠ 0) :
    1 - kellyFraction p b = (1 - p) * (b + 1) / b := by
  apply (eq_div_iff hb).2
  calc
    (1 - kellyFraction p b) * b = (b + 1) - (1 + kellyFraction p b * b) := by ring
    _ = (1 - p) * (b + 1) := by rw [kellyGOPWealth_win hb]; ring

/-- For `p < 1` and positive odds, the Kelly fraction is strictly less than one. -/
lemma kellyFraction_lt_one {p b : ℝ} (hp : p < 1) (hb : 0 < b) :
    kellyFraction p b < 1 := by
  apply sub_pos.mp
  rw [kellyGOPWealth_lose hb.ne']
  exact div_pos (mul_pos (sub_pos.mpr hp) (by positivity)) hb

/-- The Kelly winning wealth is positive when `p` and `b` are positive. -/
lemma kellyWealth_win_pos {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    0 < 1 + kellyFraction p b * b := by
  rw [kellyGOPWealth_win hb.ne']
  positivity

/-- The Kelly losing wealth is positive when `p < 1` and the odds are positive. -/
lemma kellyWealth_lose_pos {p b : ℝ} (hp1 : p < 1) (hb : 0 < b) :
    0 < 1 - kellyFraction p b :=
  sub_pos.mpr (kellyFraction_lt_one hp1 hb)

/-- The derivative of the real logarithm formula at nonzero multipliers. The growth
interpretation requires both multipliers to be positive. -/
lemma hasDerivAt_kellyGrowth {p b f : ℝ} (hwin : 1 + f * b ≠ 0) (hlose : 1 - f ≠ 0) :
    HasDerivAt (kellyGrowth p b)
      (p * (b / (1 + f * b)) + (1 - p) * (-1 / (1 - f))) f := by
  have h₁ := (((hasDerivAt_id' f).mul_const b).const_add 1).log hwin
  have h₂ := ((hasDerivAt_id' f).const_sub 1).log hlose
  simp only [one_mul] at h₁
  exact (h₁.const_mul p).add (h₂.const_mul (1 - p))

/-- **Kelly first-order condition**: at the Kelly fraction `f* = (p·b − q)/b`,
the derivative of the expected log-growth vanishes. -/
lemma kellyGrowth_deriv_at_kelly {p b : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    HasDerivAt (fun f ↦ kellyGrowth p b f) 0 (kellyFraction p b) := by
  have hwin := kellyWealth_win_pos hp hb
  have hlose := kellyWealth_lose_pos hp1 hb
  refine (hasDerivAt_kellyGrowth (p := p) hwin.ne' hlose.ne').congr_deriv ?_
  rw [kellyGOPWealth_win hb.ne', kellyGOPWealth_lose hb.ne']
  field_simp [hp.ne', (sub_pos.mpr hp1).ne', hb.ne', show b + 1 ≠ 0 by positivity]
  ring

end MathFinLib
