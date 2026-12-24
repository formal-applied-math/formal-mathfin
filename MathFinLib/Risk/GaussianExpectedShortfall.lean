/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ExpectedShortfall
public import MathFinLib.Risk.GaussianValueAtRisk
public import MathFinLib.Risk.RockafellarUryasev
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Expected shortfall of a Gaussian loss

`Risk/RockafellarUryasev.lean` minimizes the Rockafellar–Uryasev objective of the Gaussian
loss `L = m + σ Z`, written against the standard normal density. It finds the closed form
`gaussianCVaR m σ z α = m + σ ϕ(z)/(1 − α)` at `Φ(z) = α`. The general Rockafellar–Uryasev theorem
(`Risk/ExpectedShortfall.lean`) shows that the minimum of the same objective, written
against the law, is the expected shortfall.

The two objectives are the same function of the threshold
(`rockafellarUryasev_of_hasLaw_gaussianReal`), so the two minima agree. The Gaussian closed form is
therefore the expected shortfall of the normal law (`expectedShortfall_of_hasLaw_gaussianReal`). No
new integral is computed here. The Gaussian file supplies the value and the general theorem
supplies its meaning.

## Main results

* `rockafellarUryasev_of_hasLaw_gaussianReal`: the law-side objective equals `ruObjective`.
* `expectedShortfall_of_hasLaw_gaussianReal`: `ES_α(X) = m + σ ϕ(Φ⁻¹(α))/(1 − α)` for
  `X ~ N(m, σ²)` with `σ > 0`.
* `expectedShortfall_of_hasGaussianLaw`: the same for any Gaussian `X` (degenerate included), in
  terms of `E X` and `Var X`.
* `expectedShortfall_of_hasLaw_stdNormal`, `expectedShortfall_affine_of_hasGaussianLaw`: the
  standard normal value, and the value of `a X + b` for `a ≥ 0`.
* `expectedShortfall_sub_valueAtRisk_of_hasGaussianLaw`: the gap to value-at-risk is a multiple of
  the standard deviation that depends on `α` only.
* `expectedShortfall_le_iff_of_hasGaussianLaw`: among equal-mean Gaussian losses, expected
  shortfall at every interior level gives the same ordering as variance.
* `expectedShortfall_add_of_covariance_eq`: expected shortfall is additive on a jointly Gaussian
  pair with correlation one.
* `riskReport_of_hasLaw_gaussianReal`: the report for `L ~ N(m, s²)`: VaR and ES in closed form
  at `z = Φ⁻¹(α)`, the tail `{L > VaR_α(L)}` of mass `1 − α`, and ES as the average of `L` over it.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Example 2.14
* [*QRM Exercise Book*][QRMExerciseBook], Ex. 2.17

## Tags

Gaussian expected shortfall, normal loss, Rockafellar-Uryasev, CVaR closed form, normal law,
MSC 91G70, MSC 60E05, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {α : ℝ}

omit [IsProbabilityMeasure P] in
/-- The Rockafellar–Uryasev objective of a Gaussian loss, written against its law, is the objective
`ruObjective` of `Risk/RockafellarUryasev.lean`, written against the standard normal
density. -/
theorem rockafellarUryasev_of_hasLaw_gaussianReal {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) (c : ℝ) :
    rockafellarUryasev X P α c = ruObjective m √(v : ℝ) α c := by
  have hlaw : ∫ ω, max (X ω - c) 0 ∂P =
      ∫ x, max (m + √(v : ℝ) * x - c) 0 * gaussianPDFReal 0 1 x := by
    calc ∫ ω, max (X ω - c) 0 ∂P = ∫ y, max (y - c) 0 ∂gaussianReal m v :=
          hX.integral_comp (f := fun y ↦ max (y - c) 0) (by fun_prop)
      _ = ∫ x, max (√(v : ℝ) * x + m - c) 0 ∂gaussianReal 0 1 := by
          rw [gaussianReal_eq_map_standard, integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ x, max (m + √(v : ℝ) * x - c) 0 * gaussianPDFReal 0 1 x := by
          rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
          congr with x
          rw [smul_eq_mul, mul_comm, add_comm (√(v : ℝ) * x)]
  rw [rockafellarUryasev, ruObjective, hlaw, div_eq_inv_mul]

/-- **The expected shortfall of a Gaussian loss**: for `X ~ N(m, σ²)` with `σ > 0`,
`ES_α(X) = m + σ ϕ(Φ⁻¹(α))/(1 − α)`, the closed form `gaussianCVaR` of
`Risk/Gaussian.lean` at the normal quantile. -/
theorem expectedShortfall_of_hasLaw_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal m v) P) (hα : α ∈ Ioo 0 1) :
    expectedShortfall X P α = gaussianCVaR m √(v : ℝ) (PhiInv α) α := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h := isLeast_rockafellarUryasev hX.hasGaussianLaw.integrable hα
  rw [show rockafellarUryasev X P α = ruObjective m √(v : ℝ) α from
    funext (rockafellarUryasev_of_hasLaw_gaussianReal hX)] at h
  exact h.unique (gaussianCVaR_isLeast_ruObjective m _ _ α hσ (Phi_PhiInv hα) hα.2)

omit [IsProbabilityMeasure P] in
/-- **The expected shortfall of a Gaussian random variable** in terms of its mean and variance:
`ES_α(X) = E X + sd(X) ϕ(Φ⁻¹(α))/(1 − α)`. A degenerate (`Var X = 0`) Gaussian is almost surely
constant, its own expected shortfall (`expectedShortfall_const`). -/
theorem expectedShortfall_of_hasGaussianLaw (hX : HasGaussianLaw X P) (hα : α ∈ Ioo 0 1) :
    expectedShortfall X P α = gaussianCVaR P[X] √Var[X; P] (PhiInv α) α := by
  have := hX.isProbabilityMeasure
  rcases (variance_nonneg X P).eq_or_lt with hv | hv
  · rw [← hv, Real.sqrt_zero, gaussianCVaR, zero_mul, add_zero]
    exact (expectedShortfall_eq_integral_iff hX.integrable hα).2
      (ae_eq_integral_of_variance_eq_zero hX.memLp_two hv.symm)
  · rw [expectedShortfall_of_hasLaw_gaussianReal (Real.toNNReal_pos.2 hv).ne'
      ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩ hα, Real.coe_toNNReal _ (variance_nonneg X P)]

/-- **The expected shortfall of a standard normal loss** is the density at the quantile over the
tail probability. -/
theorem expectedShortfall_of_hasLaw_stdNormal (hX : HasLaw X (gaussianReal 0 1) P)
    (hα : α ∈ Ioo 0 1) :
    expectedShortfall X P α = gaussianPDFReal 0 1 (PhiInv α) / (1 - α) := by
  rw [expectedShortfall_of_hasLaw_gaussianReal one_ne_zero hX hα, gaussianCVaR, NNReal.coe_one,
    Real.sqrt_one, one_mul, zero_add]

/-- The standard normal expected shortfall is the upper-tail density ratio. -/
lemma expectedShortfall_id_gaussianReal (hα : α ∈ Ioo 0 1) :
    expectedShortfall id (gaussianReal 0 1) α = gaussianPDFReal 0 1 (PhiInv α) / (1 - α) :=
  expectedShortfall_of_hasLaw_stdNormal ⟨measurable_id.aemeasurable, Measure.map_id⟩ hα

omit [IsProbabilityMeasure P] in
/-- **The expected shortfall of an affine position in a Gaussian loss**:
`ES_α(a X + b) = a (E X + sd(X) ϕ(Φ⁻¹(α))/(1 − α)) + b` for `a ≥ 0`. -/
theorem expectedShortfall_affine_of_hasGaussianLaw (hX : HasGaussianLaw X P) (hα : α ∈ Ioo 0 1)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    expectedShortfall (fun ω ↦ a * X ω + b) P α =
      a * gaussianCVaR P[X] √Var[X; P] (PhiInv α) α + b := by
  have := hX.isProbabilityMeasure
  rw [expectedShortfall_add_const (hX.integrable.const_mul a) hα,
    expectedShortfall_const_mul hX.integrable hα ha, expectedShortfall_of_hasGaussianLaw hX hα]

omit [IsProbabilityMeasure P] in
/-- **The gap between expected shortfall and value-at-risk** of a Gaussian loss is proportional to
its standard deviation: `ES_α(X) − VaR_α(X) = sd(X) (ϕ(z)/(1 − α) − z)` at `z = Φ⁻¹(α)`. -/
theorem expectedShortfall_sub_valueAtRisk_of_hasGaussianLaw (hX : HasGaussianLaw X P)
    (hα : α ∈ Ioo 0 1) :
    expectedShortfall X P α - valueAtRisk X P α =
      √Var[X; P] * (gaussianPDFReal 0 1 (PhiInv α) / (1 - α) - PhiInv α) := by
  rw [expectedShortfall_of_hasGaussianLaw hX hα, valueAtRisk_of_hasGaussianLaw hX hα, gaussianCVaR]
  ring

/-- The standard normal expected shortfall is positive at every interior level. -/
lemma zero_lt_expectedShortfall_id_gaussianReal (hα : α ∈ Ioo 0 1) :
    0 < expectedShortfall id (gaussianReal 0 1) α := by
  rw [expectedShortfall_id_gaussianReal hα]
  exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sub_pos.2 hα.2)

omit [IsProbabilityMeasure P] in
/-- For two Gaussian losses with the same mean, expected shortfall at any interior level
orders the losses exactly as variance does. The two marginal laws suffice. -/
theorem expectedShortfall_le_iff_of_hasGaussianLaw {Y : Ω → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (hmean : P[X] = P[Y])
    (hα : α ∈ Ioo 0 1) :
    expectedShortfall X P α ≤ expectedShortfall Y P α ↔ Var[X; P] ≤ Var[Y; P] := by
  rw [expectedShortfall_of_hasGaussianLaw hX hα, expectedShortfall_of_hasGaussianLaw hY hα,
    hmean, gaussianCVaR, gaussianCVaR, add_le_add_iff_left, ← expectedShortfall_id_gaussianReal hα,
    mul_le_mul_iff_left₀ (zero_lt_expectedShortfall_id_gaussianReal hα),
    Real.sqrt_le_sqrt_iff (variance_nonneg Y P)]

omit [IsProbabilityMeasure P] in
/-- **Perfect correlation gives no diversification**: for a jointly Gaussian pair with
`cov[X, Y] = σ_X σ_Y` (correlation one, or one of the two is constant),
`ES_α(X + Y) = ES_α(X) + ES_α(Y)` at every level. -/
theorem expectedShortfall_add_of_covariance_eq {Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hcorr : cov[X, Y; P] = √Var[X; P] * √Var[Y; P])
    (hα : α ∈ Ioo 0 1) :
    expectedShortfall (fun ω ↦ X ω + Y ω) P α =
      expectedShortfall X P α + expectedShortfall Y P α := by
  have := h.isProbabilityMeasure
  rw [expectedShortfall_of_hasGaussianLaw h.fun_add hα,
    expectedShortfall_of_hasGaussianLaw h.fst hα,
    expectedShortfall_of_hasGaussianLaw h.snd hα, integral_add h.fst.integrable h.snd.integrable,
    sqrt_variance_add_of_covariance_eq h.fst.memLp_two h.snd.memLp_two hcorr, gaussianCVaR,
    gaussianCVaR, gaussianCVaR]
  ring

/-- **The risk report for one Gaussian loss** `L ~ N(m, s²)` with `s > 0`, at a level `α ∈ (0, 1)`:
- `VaR_α(L) = m + s z` and `ES_α(L) = m + s ϕ(z)/(1 − α)`, at `z = Φ⁻¹(α)`;
- the tail `{L > VaR_α(L)}` has mass `1 − α`;
- `ES_α(L)` is the average of `L` over that tail. -/
theorem riskReport_of_hasLaw_gaussianReal {L : Ω → ℝ} {m s : ℝ}
    (hL : HasLaw L (gaussianReal m (s ^ 2).toNNReal) P) (hs : 0 < s) (hα : α ∈ Ioo 0 1) :
    valueAtRisk L P α = gaussianVaR m s (PhiInv α) ∧
      expectedShortfall L P α = gaussianCVaR m s (PhiInv α) α ∧
      P.real {ω | valueAtRisk L P α < L ω} = 1 - α ∧
      expectedShortfall L P α = ⨍ ω in {ω | valueAtRisk L P α < L ω}, L ω ∂P := by
  have hv : (s ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hσ : √((s ^ 2).toNNReal : ℝ) = s := by
    rw [Real.coe_toNNReal _ (sq_nonneg s), Real.sqrt_sq hs.le]
  have := nullSingletonClass_gaussianReal (μ := m) hv
  have hF : Continuous (cdf (P.map L)) := hL.map_eq ▸ continuous_cdf
  have htail := measureReal_valueAtRisk_lt hL.aemeasurable hF hα
  refine ⟨?_, ?_, htail, ?_⟩
  · rw [valueAtRisk_of_hasLaw_gaussianReal hL hα, hσ]
  · rw [expectedShortfall_of_hasLaw_gaussianReal hv hL hα, hσ]
  · rw [setAverage_eq, htail, smul_eq_mul]
    exact expectedShortfall_eq_setIntegral_tail hL.hasGaussianLaw.integrable hF hα

end MathFinLib
