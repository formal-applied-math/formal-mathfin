/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Rates.HullWhiteCalibration
public import MathFin.Pricing.ForwardMeasure

/-!
# The time-dependent-level log price calibrated to the futures curve

The commodity model of Hull's energy-and-commodities chapter: the log spot price is an
Ornstein–Uhlenbeck process around a deterministic, time-dependent drift forcing `q(t)`
(the reversion level is `q(t) / a`),

  `d ln S = [q(t) − a·ln S] dt + s dz`,

with mean-reversion speed `a` and vol `s`, calibrated to the quoted futures curve by the
principle of the companion slide: the expected commodity price equals the futures price.
In continuous time this is the Hull–White repricing argument of
`MathFin/Models/Rates/HullWhiteCalibration.lean` with the log spot in place of the short
rate (`κ ↔ a`, `σ ↔ s`, `θ ↔ q`) and an exponential where that proof has a minus one: the
futures price is the mean of `exp`, so the calibrated level sits *below* the log futures
curve by half the Gaussian variance. Writing `L` for the log futures curve (the futures
price is `exp(L T)`, automatically positive), the calibrated level is

  `α(t) = L(t) − (s²/(4a))·(1 − e^{−2at})`,

half the Vasicek variance `s²(1 − e^{−2at})/(2a)` of the log spot at `t`, and the drift
that produces it is `q(t) = L'(t) + a·L(t) − (s²/4)·(1 + e^{−2at})`. The log spot is
`HullWhite.shortRate` at `κ = a`, `σ = s`, started at `L 0` under this drift: the same
Wiener-representation discipline as `MathFin/Models/Forwards/SchwartzOneFactor.lean`
(that it solves the SDE is the modelling bridge, cited, not proven).

The headline `futures_repriced_by_forwardMeasure` states the futures price as the
`T`-forward-measure mean of the spot,
`∫ S_T ∂(forwardMeasure μ (fun _ ↦ e^{ρT})) = exp(L T)`, proved through
`forwardMeasure_price` from the Gaussian mean and variance. At the constant bank account
`e^{ρT}` the `T`-forward measure coincides with the pricing measure (the density is `1`),
which is also the reading of the slide's calibration — Hull's tree lives in a risk-neutral
world with a deterministic bank account. The stochastic-rate version of the same identity
needs the joint Gaussian law of the spot and the bank account and is not formalized here.

## Main definitions

* `calibLevel`: the calibrated level `α(t) = L(t) − (s²/(4a))·(1 − e^{−2at})` (junk at
  `a = 0`, where the division is `0`; the statements carry `a ≠ 0` or `0 < a`).
* `levelTheta`: the calibrated drift `q(t) = L'(t) + a·L(t) − (s²/4)·(1 + e^{−2at})`.

## Main results

* `calibLevel_solves_ODE`: for `L` of class `C¹` and `a ≠ 0`, the closed-form level
  satisfies `α'(t) = q(t) − a·α(t)` pointwise — the ODE verification that makes the
  level formula a calibration.
* `level_mean_eq_logFutures`: for `a ≠ 0`, the deterministic part of the log spot under
  `levelTheta`, started at `L 0`, is exactly `calibLevel L a s` (ODE uniqueness).
* `expectedSpot_eq_futures`: for `a > 0`, `𝔼[S_T] = exp(L T)` — with `F₀ = exp ∘ L`,
  the model's expected spot is the quoted futures price (the slide's calibration).
* `futures_repriced_by_forwardMeasure`: the `T`-forward-measure mean of the spot equals
  `exp(L T)` at the constant bank account `e^{ρT}`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 35 (the mean-reverting
  process for the log price and the calibration to the futures curve).
* [J. C. Hull, *Options, Futures, and Other Derivatives*, 11th edition, lecture
  slides][HullOFOD11eSlides], ch. 35 slides "The Process for the Commodity Price" and
  "Determining q(t)": the slide text runs carry the process
  `d ln(S) = [q(t) − a·ln(S)] dt + s·dz` and the calibration sentence as text.
* [E. S. Schwartz, *The Stochastic Behavior of Commodity Prices: Implications for Valuation
  and Hedging*][Schwartz1997] — the constant-level (`q ≡ const`) one-factor precedent of
  the process and the Gaussian futures formula. Not read for this module: the reachable
  copy is an image-only scan; nothing here transcribes from it.

## Tags

commodity futures, futures curve calibration, time-dependent level, mean-reverting spot,
Ornstein-Uhlenbeck log price, forward measure, MSC 91G20, MSC 60J60, JEL Q02
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The calibrated level** of the log spot — Hull's inversion of the futures curve read
at the deterministic part: `α(t) = L(t) − (s²/(4a))·(1 − e^{−2at})` for the log futures
curve `L` (the futures price at `t` is `exp(L t)`), mean-reversion speed `a` and vol `s`.
The correction subtracts half the Vasicek variance `s²(1 − e^{−2at})/(2a)` of the log
spot at `t`, because the futures price is the mean of `exp`. Junk at `a = 0`, where the
division is `0` (the value there is `L t`, not the `a → 0` limit `L t − s²·t/2`); every
statement below carries `a ≠ 0` or `0 < a`. -/
noncomputable def calibLevel (L : ℝ → ℝ) (a s t : ℝ) : ℝ :=
  L t - s ^ 2 / (4 * a) * (1 - Real.exp (-(2 * a * t)))

/-- **The calibrated drift** `q(t)` — the ODE forcing whose particular solution is the
calibrated level: `q(t) = L'(t) + a·L(t) − (s²/4)·(1 + e^{−2at})`. The convexity term has
the sign opposite to the Hull–White short-rate drift `theta f0 κ σ`: repricing the bond
curve pushes the mean *up*, repricing the futures curve pulls the level *down*. Defined
with `deriv` (total, junk off-curve); every theorem below binds `hL : ContDiff ℝ 1 L`. -/
noncomputable def levelTheta (L : ℝ → ℝ) (a s : ℝ) (t : ℝ) : ℝ :=
  deriv L t + a * L t - s ^ 2 / 4 * (1 + Real.exp (-(2 * a * t)))

/-- `levelTheta` is continuous for a `C¹` curve — `deriv L` is continuous by
`contDiff_one_iff_deriv`. -/
private lemma levelTheta_continuous (L : ℝ → ℝ) (hL : ContDiff ℝ 1 L) (a s : ℝ) :
    Continuous (levelTheta L a s) := by
  obtain ⟨_, hdd⟩ := contDiff_one_iff_deriv.mp hL
  exact ((hdd.add (hL.continuous.const_mul a))).sub
    (by fun_prop : Continuous fun t : ℝ ↦ s ^ 2 / 4 * (1 + Real.exp (-(2 * a * t))))

/-- **The calibrated level solves the level ODE** (verified by differentiation): with `L`
a `C¹` curve and `a ≠ 0`, `α(t) = L(t) − (s²/(4a))(1 − e^{−2at})` satisfies
`α'(t) = q(t) − a·α(t)` pointwise for `q = levelTheta L a s` — what makes the level
formula a calibration (sufficient for exact repricing,
`futures_repriced_by_forwardMeasure`; uniqueness of `q` is not proved). -/
theorem calibLevel_solves_ODE (L : ℝ → ℝ) (hL : ContDiff ℝ 1 L) (a s : ℝ)
    (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (calibLevel L a s) (levelTheta L a s t - a * calibLevel L a s t) t := by
  have hLd : HasDerivAt L (deriv L t) t := (hL.differentiable_one t).hasDerivAt
  have hk : HasDerivAt (fun x : ℝ ↦ 2 * a * x) (2 * a) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(2 * a * x)))
      (Real.exp (-(2 * a * t)) * (-(2 * a))) t := hk.neg.exp
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(2 * a * x)))
      (2 * a * Real.exp (-(2 * a * t))) t := by
    have h0 := (hasDerivAt_const t 1).sub hexp
    rwa [show (0 : ℝ) - Real.exp (-(2 * a * t)) * (-(2 * a))
        = 2 * a * Real.exp (-(2 * a * t)) from by ring] at h0
  have hcm : HasDerivAt
      (fun x : ℝ ↦ s ^ 2 / (4 * a) * (1 - Real.exp (-(2 * a * x))))
      (s ^ 2 / (4 * a) * (2 * a * Real.exp (-(2 * a * t)))) t :=
    hsub.const_mul (s ^ 2 / (4 * a))
  rw [show levelTheta L a s t - a * calibLevel L a s t
      = deriv L t - s ^ 2 / (4 * a) * (2 * a * Real.exp (-(2 * a * t))) from by
      simp only [levelTheta, calibLevel]; field_simp; ring]
  exact hLd.sub hcm

/-- **The calibrated deterministic part**: the particular solution driven by `levelTheta`
and started at the log futures curve's origin `L 0` is exactly the calibrated level
`calibLevel L a s` (`calibLevel_solves_ODE` + ODE uniqueness
`deterministic_eq_of_solves_ODE`; note `calibLevel L a s 0 = L 0` automatically, since
`1 − e^{−2a·0} = 0`). Only `a ≠ 0` is needed — the level formula divides by `a`. -/
theorem level_mean_eq_logFutures (L : ℝ → ℝ) (hL : ContDiff ℝ 1 L) (a s : ℝ)
    (ha : a ≠ 0) (t : ℝ) :
    HullWhite.deterministic (levelTheta L a s) a (L 0) t = calibLevel L a s t := by
  have h := HullWhite.deterministic_eq_of_solves_ODE (levelTheta L a s)
    (levelTheta_continuous L hL a s) a (calibLevel L a s)
    (fun x ↦ calibLevel_solves_ODE L hL a s ha x) t
  rwa [show calibLevel L a s 0 = L 0 from by simp [calibLevel]] at h

/-- **The expected spot is the futures curve** — the calibration principle of the
companion slide ("the expected commodity price equals the futures price"), in the
continuous Gaussian model: with the level calibrated (`level_mean_eq_logFutures`) and
`a > 0`, the log spot at `T` is Gaussian with mean `calibLevel L a s T` and the Vasicek
variance, and the exponential moment cancels the convexity correction exactly:
`𝔼[S_T] = exp(L T)`. Read with `F₀ = exp ∘ L` this is `𝔼[S_T] = F₀(T)`, the quoted
futures curve repriced. -/
theorem expectedSpot_eq_futures (hB : IsPreBrownianReal B μ) (L : ℝ → ℝ)
    (hL : ContDiff ℝ 1 L) (a s : ℝ) (ha : 0 < a) (𝕋 : ℝ≥0) :
    ∫ ω, Real.exp (HullWhite.shortRate hB (levelTheta L a s) a s (L 0) ha 𝕋 ω) ∂μ
      = Real.exp (L 𝕋) := by
  have hlaw := HullWhite.shortRate_hasLaw_gaussian hB (levelTheta L a s) a s (L 0) ha 𝕋
  have hmom := integral_exp_mul_of_hasLaw_gaussianReal hlaw 1
  simp only [one_mul, mul_one, one_pow] at hmom
  rw [hmom, level_mean_eq_logFutures L hL a s ha.ne',
    Real.coe_toNNReal (vasicekSDEVariance s a (𝕋 : ℝ))
      (vasicekSDEVariance_nonneg s ha 𝕋.coe_nonneg)]
  congr 1
  simp only [calibLevel, vasicekSDEVariance]
  field_simp
  ring

/-- **The futures price is the `T`-forward-measure mean of the spot** (the headline): at
the constant bank account `e^{ρT}` the calibrated model reprices the log futures curve in
the forward-measure form, `∫ S_T ∂(forwardMeasure μ (fun _ ↦ e^{ρT})) = exp(L T)`.
Route: `forwardMeasure_price` (`P(0,T)·𝔼^{Q^T}[S_T] = 𝔼[S_T/B_T]`) with the bank account
deterministic, plus the Gaussian moment of `expectedSpot_eq_futures`. For a deterministic
bank account the `T`-forward measure coincides with the pricing measure (its density is
`1`), so this is `expectedSpot_eq_futures` in the numéraire form; the stochastic-rate
version of the identity needs the joint law of the spot and the bank account and is not
formalized here. -/
theorem futures_repriced_by_forwardMeasure (hB : IsPreBrownianReal B μ) (L : ℝ → ℝ)
    (hL : ContDiff ℝ 1 L) (a s ρ : ℝ) (ha : 0 < a) (𝕋 : ℝ≥0) :
    ∫ ω, Real.exp (HullWhite.shortRate hB (levelTheta L a s) a s (L 0) ha 𝕋 ω)
        ∂(forwardMeasure μ (fun _ ↦ Real.exp (ρ * (𝕋 : ℝ))))
      = Real.exp (L 𝕋) := by
  have hM := expectedSpot_eq_futures hB L hL a s ha 𝕋
  have hP0 : 0 < ∫ ω, 1 / Real.exp (ρ * (𝕋 : ℝ)) ∂μ := by
    simp only [integral_const, probReal_univ, one_smul]
    positivity
  have hp := forwardMeasure_price (B := fun _ ↦ Real.exp (ρ * (𝕋 : ℝ)))
    (fun ω ↦ Real.exp (HullWhite.shortRate hB (levelTheta L a s) a s (L 0) ha 𝕋 ω))
    measurable_const (fun _ ↦ Real.exp_pos _) hP0
  simp only [integral_const, probReal_univ, one_smul] at hp
  have hdiv : (fun ω : Ω ↦ Real.exp (HullWhite.shortRate hB (levelTheta L a s) a s
        (L 0) ha 𝕋 ω) / Real.exp (ρ * (𝕋 : ℝ)))
      = fun ω ↦ 1 / Real.exp (ρ * (𝕋 : ℝ)) *
        Real.exp (HullWhite.shortRate hB (levelTheta L a s) a s (L 0) ha 𝕋 ω) := by
    funext ω
    rw [div_eq_mul_inv, one_div]
    ring
  rw [hdiv, integral_const_mul, hM] at hp
  exact mul_left_cancel₀ (one_div_ne_zero (Real.exp_ne_zero _)) hp

end MathFin
