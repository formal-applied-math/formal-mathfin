/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Credit.Cox
public import MathFin.Probability.Dependence.GaussianCopula
public import MathFin.Probability.Gaussian.NormalQuantile
public import MathFin.Probability.Laws.Quantile
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Li's default times carry the one-factor Gaussian copula

Li's copula model of default: each name `i` carries a deterministic hazard rate `h i`, and its
default time is the hazard quantile of the unit-exponential clock read off the latent factor,
`τᵢ = Λᵢ⁻¹(−log(1 − Φ(Xᵢ)))` with `Λᵢ = cumHazard (h i)` and `X` the latent vector of
`GaussianCopula`. The clock is genuine: `−log(1 − Φ(Xᵢ))` is `Exp(1)` because `Φ` turns each
standard normal coordinate into the uniform law (`map_Phi_gaussianReal`, the probability
integral transform) and `−log(1 − ·)` is the exponential quantile. Since the quantile transform
`u ↦ Λᵢ⁻¹(−log(1 − Φ(u)))` is strictly increasing, the copula of the default-time vector is the
copula of the latent vector (`copulaOf_comp_strictMono`; the rank-invariance remark of
`BagariaFIDP` ch. 18 §18.2), i.e. the one-factor Gaussian copula (`Hull`, OFOD 11th ed.,
ch. 24 lecture slides, slides 43 and 44, the percentile-to-percentile transformation). The
margins are Cox: each default time has survival `hazardSurvival (h i)`.

## Main definitions

* `liDefaultTime`: the default time of name `i` at latent level `u`, the hazard quantile
  `Λᵢ⁻¹(−log(1 − Φ(u)))`.

## Main results

* `strictMono_liDefaultTime`: the quantile transform is strictly increasing.
* `map_expClock_stdNormalFactor`: each name's clock `−log(1 − Φ(Xᵢ))` is `Exp(1)`, so the
  default times are genuine Cox default times.
* `liDefaultTime_survival`, `liDefaultTime_cdf`: the Cox margins.
* `copulaOf_liDefaultTime_eq_gaussianFactorCopula`: the default-time vector carries the
  one-factor Gaussian copula.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18 §18.2 (the
  remark that a strictly increasing map leaves the copula unchanged)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], OFOD 11th ed., ch. 24 lecture
  slides, slides 43 and 44 (the percentile-to-percentile transformation)
* [D. X. Li, *On Default Correlation: A Copula Function Approach*][Li2000] (the construction
  follows Hull's statement of the model; the paper itself was not consulted)

## Tags

Li model, Gaussian copula, default time, hazard quantile, reduced-form credit, factor loading,
MSC 62H05, MSC 91G40, JEL G32
-/
@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter
open MathFin.Cox

variable {n : ℕ} {ρ : ℝ} {h : Fin n → ℝ → ℝ}

/-- Li's default time of name `i` at latent level `u`: the hazard quantile
`Λᵢ⁻¹(−log(1 − Φ(u)))`, the inverse cumulative hazard read at the unit-exponential clock value
of `u`. This is `coxDefaultTime` for the clock `ξ u = −log(1 − Φ(u))` read at `u` itself. -/
noncomputable def liDefaultTime (h : Fin n → ℝ → ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  Function.invFun (cumHazard (h i)) (-Real.log (1 - Phi u))

/-- The quantile transform `u ↦ Λᵢ⁻¹(−log(1 − Φ(u)))` is strictly increasing: `Φ` is strictly
increasing, `−log(1 − ·)` is strictly increasing on `(0, 1)`, and the cumulative hazard inverts
strictly on `[0, ∞)`, where `cumHazard_surjOn_Ici` places the inversion. -/
theorem strictMono_liDefaultTime {i : Fin n} (hh : Continuous (h i))
    (hpos : ∀ s : ℝ, 0 < h i s)
    (hdiv : Filter.Tendsto (cumHazard (h i)) Filter.atTop Filter.atTop) :
    StrictMono (liDefaultTime h i) := by
  have hmono : StrictMono (cumHazard (h i)) := cumHazard_strictMono hh hpos
  have hsurj : ∀ y ∈ Set.Ici 0, ∃ s, cumHazard (h i) s = y := fun y hy ↦
    (cumHazard_surjOn_Ici hh hpos hdiv y hy).imp fun _ hs ↦ hs.2
  have hclock : StrictMono (fun u : ℝ ↦ -Real.log (1 - Phi u)) := by
    intro x y hxy
    have hΦxy : Phi x < Phi y := strictMono_Phi hxy
    have hpx : 0 < 1 - Phi x := by linarith [(Phi_mem_Ioo x).2]
    have hpy : 0 < 1 - Phi y := by linarith [(Phi_mem_Ioo y).2]
    have hlog : Real.log (1 - Phi y) < Real.log (1 - Phi x) :=
      Real.log_lt_log hpy (by linarith [hΦxy])
    linarith
  intro a b hab
  have hΦa : Phi a ∈ Ioo 0 1 := Phi_mem_Ioo a
  have hΦb : Phi b ∈ Ioo 0 1 := Phi_mem_Ioo b
  have hpa : 0 < 1 - Phi a := by linarith [hΦa.2]
  have hpb : 0 < 1 - Phi b := by linarith [hΦb.2]
  have hξab : -Real.log (1 - Phi a) < -Real.log (1 - Phi b) := hclock hab
  have h0a : 0 ≤ -Real.log (1 - Phi a) := by
    have hneg : Real.log (1 - Phi a) < 0 := Real.log_neg hpa (by linarith [hΦa.1])
    linarith
  have h0b : 0 ≤ -Real.log (1 - Phi b) := by
    have hneg : Real.log (1 - Phi b) < 0 := Real.log_neg hpb (by linarith [hΦb.1])
    linarith
  by_contra hcon
  have hge : Function.invFun (cumHazard (h i)) (-Real.log (1 - Phi b))
      ≤ Function.invFun (cumHazard (h i)) (-Real.log (1 - Phi a)) := by
    simpa [liDefaultTime] using le_of_not_gt hcon
  have hinvB : cumHazard (h i) (Function.invFun (cumHazard (h i)) (-Real.log (1 - Phi b)))
      = -Real.log (1 - Phi b) := Function.invFun_eq (hsurj _ h0b)
  have hinvA : cumHazard (h i) (Function.invFun (cumHazard (h i)) (-Real.log (1 - Phi a)))
      = -Real.log (1 - Phi a) := Function.invFun_eq (hsurj _ h0a)
  have hle : -Real.log (1 - Phi b) ≤ -Real.log (1 - Phi a) := by
    rw [← hinvB, ← hinvA]
    exact hmono.monotone hge
  linarith

/-- Each latent coordinate is uniform after `Φ`: the probability integral transform applied to
the standard normal factor, through `map_Phi_gaussianReal`. -/
private lemma map_Phi_stdNormalFactor (hρ : ρ ∈ Icc (-1) 1) (i : Fin n) :
    (stdNormalFactors n).map (fun z ↦ Phi (gaussianFactorVec ρ z i))
      = volume.restrict (Ioo (0 : ℝ) 1) := by
  have hcomp : (fun z ↦ Phi (gaussianFactorVec ρ z i))
      = Phi ∘ (fun z ↦ gaussianFactorVec ρ z i) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_gaussianFactorVec hρ i,
    map_Phi_gaussianReal]

/-- Each name's clock `−log(1 − Φ(Xᵢ))` is `Exp(1)`: `Φ` turns the standard normal coordinate
into the uniform law (`map_Phi_gaussianReal`) and `−log(1 − ·)` is the `Exp(1)` quantile
function (`hasLaw_quantile`, `quantile_expMeasure`). -/
lemma map_expClock_stdNormalFactor (hρ : ρ ∈ Icc (-1) 1) (i : Fin n) :
    (stdNormalFactors n).map (fun z ↦ -Real.log (1 - Phi (gaussianFactorVec ρ z i)))
      = expMeasure 1 := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hΦ : (stdNormalFactors n).map (fun z ↦ Phi (gaussianFactorVec ρ z i))
      = volume.restrict (Ioo (0 : ℝ) 1) := map_Phi_stdNormalFactor hρ i
  have hae : quantile (expMeasure 1)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun p : ℝ ↦ -Real.log (1 - p)) :=
    Filter.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo)
      fun p hp ↦ by rw [quantile_expMeasure one_pos hp, div_one]
  have hlog : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun p : ℝ ↦ -Real.log (1 - p))
      = expMeasure 1 := by
    rw [← Measure.map_congr hae, (hasLaw_quantile (expMeasure 1)).map_eq]
  have hcomp : (fun z ↦ -Real.log (1 - Phi (gaussianFactorVec ρ z i)))
      = (fun p : ℝ ↦ -Real.log (1 - p)) ∘ (fun z ↦ Phi (gaussianFactorVec ρ z i)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hΦ]
  exact hlog

/-- **Li's survival margin**: name `i`'s default time has the Cox survival law
`P(τᵢ > t) = e^{−Λᵢ(t)}` for `t ≥ 0`, at the deterministic intensity `h i`. -/
theorem liDefaultTime_survival {i : Fin n} (hh : Continuous (h i))
    (hpos : ∀ s : ℝ, 0 < h i s)
    (hdiv : Filter.Tendsto (cumHazard (h i)) Filter.atTop Filter.atTop)
    (hρ : ρ ∈ Icc (-1) 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdNormalFactors n) {z | liDefaultTime h i (gaussianFactorVec ρ z i) > t}
      = ENNReal.ofReal (hazardSurvival (h i) t) :=
  cox_survival_timeVarying hh hpos hdiv (by fun_prop)
    (map_expClock_stdNormalFactor hρ i) ht

/-- **Li's CDF margin**: name `i`'s default time has the Cox default law
`P(τᵢ ≤ t) = 1 − e^{−Λᵢ(t)}` for `t ≥ 0`. -/
theorem liDefaultTime_cdf {i : Fin n} (hh : Continuous (h i))
    (hpos : ∀ s : ℝ, 0 < h i s)
    (hdiv : Filter.Tendsto (cumHazard (h i)) Filter.atTop Filter.atTop)
    (hρ : ρ ∈ Icc (-1) 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdNormalFactors n) {z | liDefaultTime h i (gaussianFactorVec ρ z i) ≤ t}
      = 1 - ENNReal.ofReal (hazardSurvival (h i) t) :=
  cox_cdf_timeVarying hh hpos hdiv (by fun_prop)
    (map_expClock_stdNormalFactor hρ i) ht

/-- **Li's default times carry the one-factor Gaussian copula**: the copula of the default-time
vector equals the copula of the latent vector, because each quantile transform
`u ↦ Λᵢ⁻¹(−log(1 − Φ(u)))` is strictly increasing. The identity is restriction-free: it only
uses monotone recomposition of the copula. -/
theorem copulaOf_liDefaultTime_eq_gaussianFactorCopula (hh : ∀ i, Continuous (h i))
    (hpos : ∀ (i : Fin n) (s : ℝ), 0 < h i s)
    (hdiv : ∀ i, Filter.Tendsto (cumHazard (h i)) Filter.atTop Filter.atTop) :
    copulaOf (fun z i ↦ liDefaultTime h i (gaussianFactorVec ρ z i)) (stdNormalFactors n)
      = gaussianFactorCopula n ρ := by
  rw [copulaOf_comp_strictMono
      (hX := (measurable_gaussianFactorVec ρ).aemeasurable)
      (fun i ↦ strictMono_liDefaultTime (hh i) (hpos i) (hdiv i))]
  rfl

end MathFin
