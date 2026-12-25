/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.Cox
public import MathFinLib.Probability.Dependence.GaussianCopula
public import MathFinLib.Probability.Laws.Quantile

/-!
# Li's copula model of default times

Each name `i` has a hazard rate `hᵢ`, read from its own credit curve, with survival function
`Sᵢ(t) = exp(−∫₀ᵗ hᵢ)` (`survivalFromIntensity`). Li's model joins the names through a Gaussian
latent
vector `X`: the default time of name `i` is the time at which its default probability reaches the
percentile of `Xᵢ`, that is `τᵢ = Fᵢ⁻¹(Φ(Xᵢ))` with `Fᵢ = 1 − Sᵢ`.

The definition here is the library's Cox default time (`coxDefaultTime`) driven by the clock
`−log(1 − Φ(Xᵢ))`, which is `Exp(1)` because `Φ(Xᵢ)` is uniform. So each default time keeps the law
of its own credit curve, whatever the dependence. The percentile reading is `liDefaultTime_le_iff`:
`τᵢ ≤ t` exactly when `Φ(Xᵢ) ≤ 1 − Sᵢ(t)`. With the one-factor latent vector the joint law is
`P(τᵢ ≤ tᵢ for all i) = C_ρ(1 − S₁(t₁), …, 1 − Sₙ(tₙ))`.

## Main definitions

* `liDefaultTime h x`: the default time at hazard rate `h` and latent value `x`.

## Main results

* `liDefaultTime_le_iff`: the percentile-to-percentile transformation.
* `strictMono_liDefaultTime`: the default time is strictly increasing in the latent value.
* `map_neg_log_one_sub_Phi`: the clock `−log(1 − Φ(X))` of a standard normal `X` is `Exp(1)`.
* `measure_lt_liDefaultTime`: at a standard normal latent value the default time has survival
  function `survivalFromIntensity h`.
* `measure_lt_liDefaultTime_gaussianFactorVec`: so does each default time of the one-factor model.
* `copulaOf_liDefaultTime`: the default times have the one-factor Gaussian copula.
* `measureReal_liDefaultTime_le`: their joint distribution function.

The hazard rates are deterministic, continuous and positive, with infinite total hazard, so every
name defaults at some finite time.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*, lecture slides][HullOFOD11eSlides],
  ch. 24, slides 43 and 44: the percentile-to-percentile transformation of the Gaussian copula model
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, §18.2 (a strictly
  increasing map leaves the copula unchanged)

The model is due to [Li (2000)][Li2000], which was not opened.

## Tags

Li model, Gaussian copula, default time, hazard rate, percentile transformation,
credit portfolio, MSC 91G40, MSC 62H05, JEL G12, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open MathFinLib.Cox

variable {n : ℕ} {ρ : ℝ}

/-- **Li's default time** at hazard rate `h` and latent value `x`: the Cox default time
`Λ⁻¹(−log(1 − Φ(x)))` with `Λ = cumHazard h`. The value is junk when the clock value is outside
the range of `Λ`, for example when the total hazard is finite and the clock exceeds it. -/
noncomputable def liDefaultTime (h : ℝ → ℝ) : ℝ → ℝ :=
  coxDefaultTime h fun x ↦ -Real.log (1 - Phi x)

private lemma neg_log_one_sub_Phi_nonneg (x : ℝ) : 0 ≤ -Real.log (1 - Phi x) := by
  have hx := Phi_mem_Ioo x
  exact neg_nonneg.2 (Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1]))

section OneName

variable {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s)
  (hdiv : Tendsto (cumHazard h) atTop atTop)

include hh hpos hdiv

/-- The cumulative hazard at the default time is the clock. -/
private lemma cumHazard_liDefaultTime (x : ℝ) :
    cumHazard h (liDefaultTime h x) = -Real.log (1 - Phi x) :=
  cumHazard_coxDefaultTime hh hpos hdiv (neg_log_one_sub_Phi_nonneg x)

/-- **The percentile-to-percentile transformation**: the name has defaulted by `t` exactly when the
percentile `Φ(x)` of its latent value is at most the default probability `1 − S(t)`. -/
theorem liDefaultTime_le_iff (x t : ℝ) :
    liDefaultTime h x ≤ t ↔ Phi x ≤ 1 - survivalFromIntensity h t := by
  have hx : 0 < 1 - Phi x := by linarith [(Phi_mem_Ioo x).2]
  refine (coxDefaultTime_le_iff hh hpos hdiv (neg_log_one_sub_Phi_nonneg x) t).trans ?_
  rw [neg_le, Real.le_log_iff_exp_le hx, le_sub_comm]
  rfl

/-- The default time is strictly increasing in the latent value. -/
theorem strictMono_liDefaultTime : StrictMono (liDefaultTime h) := fun x y hxy ↦ by
  rw [← (cumHazard_strictMono hh hpos).lt_iff_lt, cumHazard_liDefaultTime hh hpos hdiv,
    cumHazard_liDefaultTime hh hpos hdiv, neg_lt_neg_iff]
  exact Real.log_lt_log (by linarith [(Phi_mem_Ioo y).2]) (by linarith [strictMono_Phi hxy])

omit hh hpos hdiv in
/-- **The clock is unit exponential**: `−log(1 − Φ(X)) ∼ Exp(1)` for `X` standard normal. `Φ(X)` is
uniform and `p ↦ −log(1 − p)` is the quantile function of `Exp(1)`. -/
theorem map_neg_log_one_sub_Phi :
    (gaussianReal 0 1).map (fun x ↦ -Real.log (1 - Phi x)) = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [show (fun x ↦ -Real.log (1 - Phi x)) = (fun p ↦ -Real.log (1 - p)) ∘ Phi from rfl,
    ← Measure.map_map (by fun_prop) measurable_Phi, map_Phi_gaussianReal,
    ← (hasLaw_quantile (expMeasure 1)).map_eq]
  refine Measure.map_congr (eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo) fun p hp ↦ ?_)
  rw [quantile_expMeasure one_pos hp, div_one]

/-- At a standard normal latent value the default time has survival function `S`:
`P(τ > t) = exp(−∫₀ᵗ h)` for `t ≥ 0`. -/
theorem measure_lt_liDefaultTime {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 {x | t < liDefaultTime h x} = ENNReal.ofReal (survivalFromIntensity h t) :=
  cox_survival_timeVarying hh hpos hdiv (by fun_prop) map_neg_log_one_sub_Phi ht

/-- **Each default time keeps its own credit curve**: in the one-factor model with `ρ ∈ [−1, 1]`,
name `i` with hazard rate `h` has `P(τᵢ > t) = exp(−∫₀ᵗ h)` for `t ≥ 0`, whatever the loading. -/
theorem measure_lt_liDefaultTime_gaussianFactorVec (hρ : ρ ∈ Icc (-1) 1) (i : Fin n) {t : ℝ}
    (ht : 0 ≤ t) :
    stdNormalFactors n {z | t < liDefaultTime h (gaussianFactorVec ρ z i)} =
      ENNReal.ofReal (survivalFromIntensity h t) := by
  rw [← measure_lt_liDefaultTime hh hpos hdiv ht, ← map_gaussianFactorVec hρ i]
  exact (Measure.map_apply (by fun_prop)
    ((strictMono_liDefaultTime hh hpos hdiv).monotone.measurable measurableSet_Ioi)).symm

end OneName

variable {h : Fin n → ℝ → ℝ} (hh : ∀ i, Continuous (h i)) (hpos : ∀ i s, 0 < h i s)
  (hdiv : ∀ i, Tendsto (cumHazard (h i)) atTop atTop)

include hh hpos hdiv

/-- **Li's default times have the one-factor Gaussian copula**: each is a strictly increasing
function of its latent variable, which leaves the copula unchanged (`copulaOf_comp_strictMono`). -/
theorem copulaOf_liDefaultTime (ρ : ℝ) :
    copulaOf (fun z i ↦ liDefaultTime (h i) (gaussianFactorVec ρ z i)) (stdNormalFactors n) =
      gaussianFactorCopula n ρ :=
  copulaOf_comp_strictMono (measurable_gaussianFactorVec ρ).aemeasurable
    fun i ↦ strictMono_liDefaultTime (hh i) (hpos i) (hdiv i)

/-- **The joint law of the default times**: for `ρ ∈ [−1, 1]`, the probability that every name `i`
has defaulted by its date `tᵢ` is the copula at the names' own default probabilities,
`P(τᵢ ≤ tᵢ for all i) = C_ρ(1 − S₁(t₁), …, 1 − Sₙ(tₙ))`. -/
theorem measureReal_liDefaultTime_le (hρ : ρ ∈ Icc (-1) 1) (t : Fin n → ℝ) :
    (stdNormalFactors n).real {z | ∀ i, liDefaultTime (h i) (gaussianFactorVec ρ z i) ≤ t i} =
      (gaussianFactorCopula n ρ).real (Iic fun i ↦ 1 - survivalFromIntensity (h i) (t i)) := by
  rw [gaussianFactorCopula_eq_map hρ, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext z
  exact forall_congr' fun i ↦ liDefaultTime_le_iff (hh i) (hpos i) (hdiv i) _ _

end MathFinLib
