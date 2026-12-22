/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.GirsanovConstantTheta
public import MathFinLib.Probability.Brownian.Ito.IntegralBase
public import MathFinLib.Models.Rates.JarrowYildirimDynamics

/-!
# The real-rate Brownian driver under the index tilt

Write the terminal index shock as a projection on the real-rate Brownian motion
plus an independent Gaussian residual. The residual exponential integrates to one
against every variable in the rate filtration. Constant Girsanov on that filtration
then identifies the shifted driver on the whole interval.

## Main definitions

* `jyIndexTilt`: the terminal density tilt with correlated and independent index components.

## Main results

* `jyRealDriver_brownian`: the real-measure driver is Brownian up to the horizon.
* `jyRealRate_drift`: a real-measure Hull–White equation gains the negative
  covariance drift when written with the nominal driver.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §17.4, eq. 17.9

## Tags

inflation, Jarrow–Yildirim, Girsanov, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib.ItoIntegralL2
open scoped NNReal

namespace MathFinLib.Inflation.JarrowYildirim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Index tilt in a two-factor representation. `R` is the independent Brownian
coordinate at the horizon, and `ρ` is the correlation with the real-rate driver. -/
noncomputable def jyIndexTilt (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (R : Ω → ℝ) (ρ σ : ℝ) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp
    (σ * (ρ * X T ω + Real.sqrt (1 - ρ ^ 2) * R ω) - σ ^ 2 * (T : ℝ) / 2))

open scoped InnerProductSpace

/-- If the exchange shock has this two-factor decomposition, the tilt is exactly
the real-measure account of the library's terminal index model. -/
theorem jyIndexTilt_eq_forwardMeasure {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (g : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))) (R : Ω → ℝ) (ρ σ : ℝ)
    (hv : ⟪g, g⟫_ℝ = σ ^ 2 * (T : ℝ))
    (hg : ⇑(WienerIntegralL2.wienerIntegralLp B hB T g) =ᵐ[P]
      fun ω ↦ σ * (ρ * X T ω + Real.sqrt (1 - ρ ^ 2) * R ω)) :
    jyIndexTilt P X T R ρ σ = forwardMeasure P (jyRealMeasureAccount hB T g) := by
  have he (ω : Ω) : 1 / jyRealMeasureAccount hB T g ω =
      Real.exp (WienerIntegralL2.wienerIntegralLp B hB T g ω - ⟪g, g⟫_ℝ / 2) := by
    rw [jyRealMeasureAccount, one_div, ← Real.exp_neg, neg_sub]
  have hi : (∫ ω, 1 / jyRealMeasureAccount hB T g ω ∂P) = 1 := by
    simp_rw [he]
    exact integral_jyExchangeDensity_eq_one hB T g
  rw [forwardMeasure, numeraireMeasure, hi]
  apply withDensity_congr_ae
  filter_upwards [hg] with ω hw
  simp only [numeraireDensity, one_mul, he, hv, hw]

variable [hX : IsFilteredPreBrownian X 𝓕 P] {R : Ω → ℝ} {ρ : ℝ}
  (hρ : ρ ^ 2 ≤ 1) (hRm : Measurable R) (hR : HasLaw R (gaussianReal 0 T) P)
  (hind : ∀ Y : Ω → ℝ, Measurable[𝓕 T] Y → IndepFun R Y P) (σ : ℝ)

include hX hρ hRm hR hind

omit [IsProbabilityMeasure P] in
private theorem tilt_integral (Y : Ω → ℝ) (hY : Measurable[𝓕 T] Y) :
    ∫ ω, Y ω ∂(jyIndexTilt P X T R ρ σ) =
      ∫ ω, Y ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp
        (-(-(ρ * σ)) * X T ω - (-(ρ * σ)) ^ 2 * (T : ℝ) / 2))) := by
  let c := σ * Real.sqrt (1 - ρ ^ 2)
  let U := fun z : ℝ ↦ Real.exp (c * z - (T : ℝ) * c ^ 2 / 2)
  let V := fun ω ↦ Real.exp (-(-(ρ * σ)) * X T ω - (-(ρ * σ)) ^ 2 * (T : ℝ) / 2)
  have hu : Measurable U := by unfold U; fun_prop
  have hv : Measurable[𝓕 T] V := by
    have hx := (hX.stronglyAdapted T).measurable
    exact (((measurable_const.mul hx).sub measurable_const).exp)
  have hmean : (∫ ω, U (R ω) ∂P) = 1 := by
    simp only [U, Real.exp_sub, integral_div]
    have e := mgf_gaussianReal hR c
    simp only [mgf, zero_mul, zero_add] at e
    rw [e, div_self (Real.exp_pos _).ne']
  have hi := (hind _ (hv.mul hY)).comp hu measurable_id
  have he := hi.integral_mul_eq_mul_integral (hu.comp hRm).aestronglyMeasurable
    ((hv.mul hY).mono (𝓕.le T) le_rfl).aestronglyMeasurable
  simp only [Function.comp_def, id_eq, Pi.mul_apply, hmean, one_mul] at he
  have hd : (fun ω ↦ Real.exp (σ * (ρ * X T ω + Real.sqrt (1 - ρ ^ 2) * R ω) -
      σ ^ 2 * (T : ℝ) / 2)) = fun ω ↦ U (R ω) * V ω := by
    funext ω
    unfold U V c
    rw [← Real.exp_add, mul_pow σ, Real.sq_sqrt (sub_nonneg.mpr hρ)]
    congr 1
    ring
  have hm := hv.mono (𝓕.le T) le_rfl
  unfold jyIndexTilt
  simp_rw [show ∀ ω, Real.exp (σ * (ρ * X T ω + Real.sqrt (1 - ρ ^ 2) * R ω) -
    σ ^ 2 * (T : ℝ) / 2) = U (R ω) * V ω from congrFun hd]
  rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun ω ↦ U (R ω) * V ω) from (hu.comp hRm).mul hm).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hu0 (ω : Ω) : 0 ≤ U (R ω) * V ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hv0 (ω : Ω) : 0 ≤ V ω := (Real.exp_pos _).le
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hu0 _),
    ENNReal.toReal_ofReal (hv0 _), mul_assoc] using he

/-- The tilt has unit mass and shifts the real-rate Brownian motion by `−ρ σ t`.
Independence concerns the residual coordinate and the rate filtration only. -/
theorem jyRealDriver_brownian :
    IsProbabilityMeasure (jyIndexTilt P X T R ρ σ) ∧
    IsBrownianOn (jyIndexTilt P X T R ρ σ) T (fun t ω ↦ X t ω + -(ρ * σ) * (t : ℝ)) := by
  let Y := fun t ω ↦ X t ω + -(ρ * σ) * (t : ℝ)
  let Q := jyIndexTilt P X T R ρ σ
  let Q₀ := P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp
    (-(-(ρ * σ)) * X T ω - (-(ρ * σ)) ^ 2 * (T : ℝ) / 2))
  have : IsProbabilityMeasure Q₀ :=
    girsanovMeasure_isProbabilityMeasure (𝓕 := 𝓕) (X := X) (-(ρ * σ)) T
  have hQ : IsProbabilityMeasure Q := by
    have h := tilt_integral (X := X) hρ hRm hR hind σ (fun _ ↦ 1) measurable_const
    change (∫ _ : Ω, (1 : ℝ) ∂Q) = ∫ _ : Ω, (1 : ℝ) ∂Q₀ at h
    exact isProbabilityMeasure_iff_real.mpr (by simpa using h)
  refine ⟨hQ, isBrownianOn_of_expMartingale (𝓕 := 𝓕) ?_⟩
  have had : StronglyAdapted 𝓕 Y := fun t ↦ (hX.stronglyAdapted t).add_const _
  refine ⟨had, ?_, ?_⟩
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hzero := (hX.hasLaw_eval 0).map_eq
    rw [gaussianReal_zero_var] at hzero
    have h0 : X 0 =ᵐ[P] 0 := by
      have hm := ((hX.stronglyAdapted 0).mono (𝓕.le 0)).measurable
      have he := Measure.map_apply (μ := P) hm (measurableSet_singleton (0 : ℝ)).compl
      rw [hzero, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl] at he
      rw [Filter.EventuallyEq, ae_iff]
      change P (X 0 ⁻¹' {(0 : ℝ)}ᶜ) = 0
      simpa using he.symm
    filter_upwards [hac.ae_le h0] with ω hw
    simp [hw]
  · intro a s t hst ht A ha
    have hA := 𝓕.mono (hst.trans ht) A ha
    have hm : MeasurableSet A := 𝓕.le T A hA
    have e (u : ℝ≥0) (hu : u ≤ T) :
        ∫ ω in A, Real.exp (a * Y u ω - a ^ 2 * (u : ℝ) / 2) ∂Q =
        ∫ ω in A, Real.exp (a * Y u ω - a ^ 2 * (u : ℝ) / 2) ∂Q₀ := by
      rw [← integral_indicator hm, ← integral_indicator hm]
      apply tilt_integral (X := X) hρ hRm hR hind σ
      have hy := ((had u).mono (𝓕.mono hu)).measurable
      exact (((measurable_const.mul hy).sub measurable_const).exp).indicator hA
    exact (e t ht).trans ((expBtheta_isQMartingale (𝓕 := 𝓕) (X := X) (-(ρ * σ)) a T
      hst ht ha).trans (e s (hst.trans ht)).symm)

/-- For any solution of the real-measure Hull–White equation driven by the shifted
Brownian motion above, the nominal drift has the correction `−ρ σr σ` at every time.
The SDE is assumed under the real measure and transported across equivalent measures. -/
theorem jyRealRate_drift (r : ℝ≥0 → Ω → ℝ) (θ : ℝ → ℝ) (κ σr r₀ : ℝ)
    (hsde : ∀ᵐ ω ∂jyIndexTilt P X T R ρ σ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      IntegrableOn (fun s : ℝ≥0 ↦ θ s - κ * r s ω) (Ioc 0 t) timeMeasure ∧
      r t ω = r₀ + (∫ s in Ioc 0 t, θ s - κ * r s ω ∂timeMeasure)
        + σr * (X t ω + -(ρ * σ) * (t : ℝ))) :
    IsBrownianOn (jyIndexTilt P X T R ρ σ) T (fun t ω ↦ X t ω + -(ρ * σ) * (t : ℝ)) ∧
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T,
      r t ω = r₀ + (∫ s in Ioc 0 t, θ s - κ * r s ω - ρ * σr * σ ∂timeMeasure)
        + σr * X t ω := by
  refine ⟨(jyRealDriver_brownian (X := X) hρ hRm hR hind σ).2, ?_⟩
  have hx := ((hX.stronglyAdapted T).mono (𝓕.le T)).measurable
  have hac : P ≪ jyIndexTilt P X T R ρ σ := by
    unfold jyIndexTilt
    apply withDensity_absolutelyContinuous' (by fun_prop)
    exact ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  filter_upwards [hac.ae_le hsde] with ω hw
  intro t ht
  obtain ⟨hi, he⟩ := hw t ht
  have hc : IntegrableOn (fun _ ↦ ρ * σr * σ) (Ioc 0 t) timeMeasure :=
    integrableOn_const (C := ρ * σr * σ) (by rw [timeMeasure_Ioc]; simp)
  rw [he, integral_sub hi hc, setIntegral_const, Measure.real_def, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (by simp), smul_eq_mul]
  simp only [NNReal.coe_zero, sub_zero]
  ring

end MathFinLib.Inflation.JarrowYildirim
