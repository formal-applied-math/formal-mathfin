/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.GammaPoissonMixturePgf
public import MathFinLib.Probability.Jumps.CompoundPoissonLaw

/-!
# The CreditRisk+ sector loss MGF

In CreditRisk+ (Credit Suisse First Boston, *CreditRisk+: A Credit Risk Management Framework*,
1997) the number of defaults in a sector is Poisson with a random intensity `Λ ∼ Gamma(a, r)`,
and each default causes a loss drawn independently from a common severity law. The sector loss
`L = ∑_{i < N} Xᵢ` is then a compound Poisson sum whose Poisson intensity is mixed against the
Gamma law.

This file mixes the library's compound-Poisson law against the Gamma law. Given `Λ = λ` the
sector loss has the law `compoundPoissonMeasure λ ν`, `ν` the severity law, with moment-generating
function `exp(λ (M_ν(t) − 1))` (`integral_exp_mul_compoundPoissonMeasure`,
`Probability/Jumps/CompoundPoissonLaw.lean`). Its integral against `Gamma(a, r)` is the Gamma
moment-generating function at `M_ν(t) − 1` (`mgf_id_gammaMeasure`,
`Probability/Laws/GammaPoissonMixturePgf.lean`). For `M_ν(t) < r + 1`,

  `∫ λ, (∫ y, exp(t y) dCP(λ, ν)) dGamma(a, r) = (r / (r − (M_ν(t) − 1)))^a`,

where `M_ν(t) = ∫ x, exp(t x) dν`.

Scope: the statement is the iterated (mixture) integral. The mixed law of the sector loss, the
portfolio across independent sectors and CreditRisk+'s loss-banding recursion are not constructed.

## Main results

* `integral_exp_mul_compoundPoissonMeasure_gammaMeasure`: the moment-generating function of the
  compound-Poisson law with Gamma-mixed intensity.

## References

* [Credit Suisse First Boston, *CreditRisk+: A Credit Risk Management Framework*][CSFB1997]

## Tags

CreditRisk+, Poisson-Gamma mixture, compound Poisson, sector loss, moment generating function,
actuarial credit risk model, MSC 91G40, MSC 60E10, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

/-- **The CreditRisk+ sector loss MGF** (mixture form). For a severity law `ν`, `a, r > 0` and
`M_ν(t) = ∫ exp(t x) dν(x) < r + 1`, the moment-generating function of the compound-Poisson law
`compoundPoissonMeasure λ ν`, integrated against `Gamma(a, r)` in the intensity `λ`, is
`(r / (r − (M_ν(t) − 1)))^a`. -/
theorem integral_exp_mul_compoundPoissonMeasure_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (ht : Integrable (fun x ↦ Real.exp (t * x)) ν)
    (hM : ∫ x, Real.exp (t * x) ∂ν < r + 1) :
    ∫ lam, (∫ y, Real.exp (t * y) ∂compoundPoissonMeasure lam.toNNReal ν) ∂gammaMeasure a r =
      (r / (r - (∫ x, Real.exp (t * x) ∂ν - 1))) ^ a := by
  have hmeasf : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hpos : ∀ᵐ lam ∂gammaMeasure a r, 0 ≤ lam := by
    rw [gammaMeasure, ae_withDensity_iff hmeasf]
    exact ae_of_all _ fun lam hlam ↦ not_lt.1 fun hneg ↦ hlam (gammaPDF_of_neg hneg)
  rw [← GammaPoissonMixturePgf.mgf_id_gammaMeasure ha hr
    (show ∫ x, Real.exp (t * x) ∂ν - 1 < r by linarith)]
  unfold mgf
  refine integral_congr_ae ?_
  filter_upwards [hpos] with lam hlam
  rw [integral_exp_mul_compoundPoissonMeasure _ ν ht, Real.coe_toNNReal _ hlam, id_eq, mul_comm lam]

end MathFinLib
