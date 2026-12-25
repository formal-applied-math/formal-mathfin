/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Huishu Xue
-/
module

public import MathFinLib.Models.Rates.HJMDeterministicVol
public import MathFinLib.Models.Rates.HJMDriftCondition
public import MathFinLib.Models.Rates.HoLeeBondPrice

/-!
# The Ho–Lee model as an HJM model

Constant forward-rate volatility `σ(t,u) = σ` is the Ho–Lee model. With the HJM drift
`α(t,u) = σ² (u − t)` (`HJMModel.drift_of_const_vol`) and an initial forward curve `f₀`, the
forward curve is

  `f(t,u) = f₀(u) + σ² t (u − t/2) + σ (B_t − B_0)`.

`hoLee` is this curve as an `HJMModel` over a Brownian motion with continuous paths: every field
of the bundle is discharged, among them the Itô dynamics `fwd_ito`, whose stochastic integral is
the Itô integral of the constant `σ`, `(σ ● B)_t = σ (B_t − B_0)` almost surely
(`itoProcessCLM_detEmbed_constKernel`). The bundle therefore has instances, and the hypotheses
of `integral_discount_eq` are satisfiable together:

* the drift condition holds in pointwise and integrated form (`hoLee_drift_condition`,
  `hoLee_starDrift_eq`);
* the expected discount factor is the initial bond price,
  `𝔼[D(t)] = exp(−∫₀ᵗ f₀)` (`hoLee_integral_discount`), with **no** integrability hypothesis
  (the volatility is deterministic and bounded, `integral_discount_eq_of_detVol`), and a coupon
  bond is worth `∑ P(0,tᵢ) cᵢ` (`hoLee_value_fixedFlows`);
* the seam with the short-rate Ho–Lee model: for the initial curve the short-rate model induces,
  `f₀(u) = r₀ + ∫₀ᵘ θ − σ² u²/2`, the HJM bond price at time `0` is the short-rate bond price of
  `Models/Rates/HoLeeBondPrice.lean` (`hoLee_integral_discount_eq_shortRate`), which is stated
  through `HoLee.bondRate`, the Wiener representation of the integrated short rate.

For this induced curve, `hoLee_bond_affine` gives the bond at any `t ≤ T` on every path.
Restarting the drift at `t` makes the forward curve over the remaining maturity a Ho–Lee
curve with initial rate `f(t,t)`. The result concerns the bond defined by integrating that
curve. It does not identify the bond with a conditional expectation or establish the
short-rate SDE for an arbitrary initial curve.

## Main definitions

* `constKernel`: the constant `σ` as an element of `L²((0,H])`.
* `hoLeeFwd`: the Ho–Lee forward curve.
* `hoLee`: the Ho–Lee `HJMModel`.
* `hoLeeCurve`: the initial curve induced by a Ho–Lee short-rate drift `θ`.

## Main results

* `itoProcessCLM_detEmbed_constKernel`: `(σ ● B)_t = σ (B_t − B_0)` almost surely.
* `hoLee_drift_condition`: `α(s,u) = σ(s,u) σ*(s,u)`.
* `hoLee_integral_discount`: `𝔼[D(t)] = exp(−∫₀ᵗ f₀)`.
* `hoLee_value_fixedFlows`: the coupon bond value.
* `hoLee_integral_discount_eq_shortRate`: the initial HJM and short-rate bond prices agree.
* `hoLee_bond_affine`: the bond at time `t` uses `HoLee.bondA` with drift `s ↦ θ(t+s)`.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.2

## Tags

Heath–Jarrow–Morton, Ho–Lee model, constant volatility, forward rate, discount factor,
JEL E43, MSC 91G30
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable
  (trimMeasureT timeMeasureT ae_fst_mem_Ioc_trimMeasureT)
open MathFinLib.FilteredIto.CommonLocality (restrictAfterCLM coeFn_restrictAfterCLM)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 WienerIntegralL2 WienerIntegralIto
open FilteredIto.CommonProcessGeneral (itoProcessCLM)
open FilteredIto.CommonIntegral (itoIntegralCLM)
open FilteredIto.CommonLocality (itoIntegralCLM_restrictAfterCLM)

section Constant

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The constant `σ` as an element of `L²((0,H])`.** -/
noncomputable def constKernel (H : ℝ≥0) (σ : ℝ) : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)) :=
  (memLp_const σ : MemLp (fun _ : ℝ ↦ σ) 2 (volume.restrict (Ioc (0 : ℝ) H))).toLp fun _ ↦ σ

lemma coeFn_constKernel (H : ℝ≥0) (σ : ℝ) :
    ⇑(constKernel H σ) =ᵐ[volume.restrict (Ioc (0 : ℝ) H)] fun _ ↦ σ :=
  MemLp.coeFn_toLp _

/-- **The Itô integral process of a constant** is `σ (B_t − B_0)` almost surely, for `t ≤ H`.
The deterministic embedding of `σ 𝟙_{(0,H]}` agrees up to `t` with that of the step `σ 𝟙_{(0,t]}`
(`itoProcessCLM` is the terminal integral of the integrand truncated at `t`,
`itoIntegralCLM_restrictAfterCLM`), whose Wiener integral is the Brownian increment. -/
theorem itoProcessCLM_detEmbed_constKernel (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0) (σ : ℝ) {t : ℝ≥0} (ht : t ≤ H) :
    itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t
        (detEmbed (μ := μ) H hBmeas (constKernel H σ))
      =ᵐ[μ] fun ω ↦ σ * (B t ω - B 0 ω) := by
  obtain ⟨i, hi⟩ : ∃ i : WienerIntegralL2.StepIndex H, i.1 = ((0 : ℝ≥0), t) :=
    ⟨⟨(0, t), zero_le, ht⟩, rfl⟩
  have e1 : i.1.1 = 0 := by rw [hi]
  have e2 : i.1.2 = t := by rw [hi]
  set φ := detEmbed (μ := μ) H hBmeas (constKernel H σ) with hφ
  set g : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)) := σ • stepIndicatorLp H i with hg
  have hproc : itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t φ
      = itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) H
        (φ - restrictAfterCLM H t φ) := by
    erw [map_sub, itoIntegralCLM_restrictAfterCLM (hB.isFilteredPreBrownian hBmeas) H t ht
        φ, sub_sub_cancel]
  -- `φ - 𝟙_{(t,H]} φ` is the embedding of the step `σ 𝟙_{(0,t]}`
  have hgc : ⇑g =ᵐ[volume.restrict (Ioc (0 : ℝ) H)]
      fun x ↦ σ * i.interval.indicator (fun _ ↦ (1 : ℝ)) x := by
    have h2 : (stepIndicatorLp H i : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) H)]
        (i.interval).indicator fun _ ↦ (1 : ℝ) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul σ (stepIndicatorLp H i), h2] with x h1 h3
    rw [hg, h1, Pi.smul_apply, h3, smul_eq_mul]
  have hDg := coeFn_detEmbed (μ := μ) H hBmeas hgc
  have hDφ := coeFn_detEmbed (μ := μ) H hBmeas (coeFn_constKernel H σ)
  have hsub : φ - restrictAfterCLM H t φ = detEmbed (μ := μ) H hBmeas g := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub φ (restrictAfterCLM H t φ),
      coeFn_restrictAfterCLM H t φ, hDφ, hDg,
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) H (natFiltration hBmeas)] with p h1 h2 h3 h4 h5
    have h3' : φ p = σ := h3
    rw [h1, Pi.sub_apply, h2, h3', h4]
    have hint : i.interval = Ioc 0 (t : ℝ) := by
      simp only [WienerIntegralL2.StepIndex.interval, WienerIntegralL2.StepIndex.lo,
        WienerIntegralL2.StepIndex.hi, e1, e2, NNReal.coe_zero]
    by_cases hpt : t < p.1
    · have hn : (p.1 : ℝ) ∉ i.interval := by
        rw [hint]
        exact fun h ↦ absurd h.2 (not_le.2 (NNReal.coe_lt_coe.2 hpt))
      rw [if_pos hpt, Set.indicator_of_notMem hn]
      ring
    · have hm : (p.1 : ℝ) ∈ i.interval := by
        rw [hint]
        exact ⟨NNReal.coe_pos.2 h5.1, NNReal.coe_le_coe.2 (not_lt.1 hpt)⟩
      rw [if_neg hpt, Set.indicator_of_mem hm]
      ring
  have hW : itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) H (detEmbed (μ := μ) H hBmeas g)
      = σ • wienerIncrementLp B hB i :=
    calc itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) H (detEmbed (μ := μ) H hBmeas g)
        = wienerIntegralLp B hB H g :=
          (DFunLike.congr_fun (wienerIntegralLp_eq_itoIntegralCLM hB H hBmeas) g).symm
      _ = σ • wienerIncrementLp B hB i := by
          rw [hg, map_smul, wienerIntegralLp_stepIndicator]
  rw [hproc, hsub, hW]
  have h2 : (wienerIncrementLp B hB i : Ω → ℝ) =ᵐ[μ] fun ω ↦ B i.1.2 ω - B i.1.1 ω :=
    (memLp_increment hB i.1.1 i.1.2).coeFn_toLp
  filter_upwards [Lp.coeFn_smul σ (wienerIncrementLp B hB i), h2] with ω h1 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h3, e1, e2]

end Constant

/-- **The Ho–Lee forward curve** `f(t,u) = f₀(u) + σ² t (u − t/2) + σ (B_t − B_0)`. -/
noncomputable def hoLeeFwd {Ω : Type*} (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t u : ℝ≥0) (ω : Ω) : ℝ :=
  f₀ u + σ ^ 2 * (t : ℝ) * ((u : ℝ) - t / 2) + σ * (B t ω - B 0 ω)

private lemma integral_hoLeeDrift (σ : ℝ) (T t : ℝ≥0) :
    ∫ s in Ioc 0 t, σ ^ 2 * ((T : ℝ) - s) ∂timeMeasure = σ ^ 2 * (T * t - t ^ 2 / 2) := by
  rw [ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
    (fun x ↦ σ ^ 2 * ((T : ℝ) - x))]
  have hd (x : ℝ) : HasDerivAt (fun x ↦ σ ^ 2 * ((T : ℝ) * x - x * x / 2))
      (σ ^ 2 * ((T : ℝ) - x)) x :=
    ((((hasDerivAt_id' x).const_mul (T : ℝ)).sub
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)).const_mul (σ ^ 2)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦ σ ^ 2 * ((T : ℝ) - x)).intervalIntegrable _ _)]
  simp only [NNReal.coe_zero, mul_zero, zero_div, sub_zero]
  ring

section Model

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ)
  (hf₀ : Continuous f₀)

include hBc hf₀ in
/-- **The Ho–Lee model as an `HJMModel`**: constant volatility `σ`, the HJM drift
`σ² (u − s)` and the forward curve `hoLeeFwd`, over a Brownian motion with continuous paths and
for a continuous initial curve `f₀`. The volatility is realized in `L²(trim_H)` by the constant
`σ`, the embedding of `constKernel`. -/
noncomputable def hoLee : HJMModel μ hB hBmeas H where
  fwd := hoLeeFwd σ f₀ B
  drift := fun s u _ ↦ σ ^ 2 * ((u : ℝ) - s)
  vol := fun _ _ _ ↦ σ
  volLp := fun _ ↦ detEmbed (μ := μ) H hBmeas (constKernel H σ)
  volLp_ae := fun _ ↦ coeFn_detEmbed (μ := μ) H hBmeas (coeFn_constKernel H σ)
  fwd_ito := fun T t _ htH ↦ by
    filter_upwards [itoProcessCLM_detEmbed_constKernel hB hBmeas H σ htH] with ω h
    rw [h, integral_hoLeeDrift]
    simp only [hoLeeFwd, NNReal.coe_zero]
    ring
  fwd_adapted := fun t T ↦ by
    have hBt := stronglyAdapted_natFiltration hBmeas t
    have hB0 := (stronglyAdapted_natFiltration hBmeas 0).mono
      ((natFiltration hBmeas).mono (zero_le (a := t)))
    exact stronglyMeasurable_const.add ((hBt.sub hB0).const_mul σ)
  drift_meas := fun _ ↦ (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
    σ ^ 2 * ((p.2 : ℝ) - p.1)).measurable
  vol_meas := fun _ ↦ measurable_const
  drift_integrable := fun T _ ↦
    ((by fun_prop : Continuous fun s : ℝ≥0 ↦ σ ^ 2 * ((T : ℝ) - s)).integrableOn_Icc
      (a := 0) (b := H)).mono_set Set.Ioc_subset_Icc_self
  fwd_integrable := fun t ω ↦
    ((by unfold hoLeeFwd; fun_prop :
      Continuous fun u : ℝ≥0 ↦ hoLeeFwd σ f₀ B t u ω).integrableOn_Icc
      (a := t) (b := H)).mono_set Set.Ioc_subset_Icc_self
  shortRate_integrable := fun ω ↦ by
    have := hBc ω
    exact ((by unfold hoLeeFwd; fun_prop : Continuous fun s : ℝ≥0 ↦ hoLeeFwd σ f₀ B s s ω
      ).integrableOn_Icc (a := 0) (b := H)).mono_set Set.Ioc_subset_Icc_self

private lemma integral_hoLeeStarDrift (σ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ u in Ioc s t, σ ^ 2 * ((u : ℝ) - s) ∂timeMeasure = σ ^ 2 * ((t : ℝ) - s) ^ 2 / 2 := by
  rw [ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral hst
      (fun x ↦ σ ^ 2 * (x - s)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) (s : ℝ), integral_id]
  simp only [sub_self]
  ring

private lemma measure_Ioc_sq_ne_top (t : ℝ≥0) :
    (timeMeasure.prod timeMeasure) (Ioc 0 t ×ˢ Ioc 0 t) ≠ ∞ := by
  rw [Measure.prod_prod, timeMeasure_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- **The Ho–Lee model satisfies the HJM drift condition**, pointwise: for `s ≤ u`,
`α(s,u) = σ(s,u) σ*(s,u)`. -/
theorem hoLee_drift_condition {s u : ℝ≥0} (hsu : s ≤ u) (ω : Ω) :
    (hoLee hB hBmeas hBc H σ f₀ hf₀).drift s u ω
      = (hoLee hB hBmeas hBc H σ f₀ hf₀).vol s u ω
        * (hoLee hB hBmeas hBc H σ f₀ hf₀).starVol s u ω := by
  rw [(hoLee hB hBmeas hBc H σ f₀ hf₀).starVol_of_const hsu (σ := σ) fun _ _ ↦ rfl]
  change σ ^ 2 * ((u : ℝ) - s) = σ * (σ * ((u : ℝ) - s))
  ring

/-- **The drift condition in its integrated form** `α*(s,t) = ½ σ*(s,t)²`, for `s ≤ t`. -/
theorem hoLee_starDrift_eq {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    (hoLee hB hBmeas hBc H σ f₀ hf₀).starDrift s t ω
      = (hoLee hB hBmeas hBc H σ f₀ hf₀).starVol s t ω ^ 2 / 2 := by
  rw [(hoLee hB hBmeas hBc H σ f₀ hf₀).starVol_of_const hst (σ := σ) fun _ _ ↦ rfl]
  exact (integral_hoLeeStarDrift σ hst).trans (by ring)

private lemma hoLee_drift_integrableOn (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ ^ 2 * ((p.2 : ℝ) - p.1)) (Ioc 0 t ×ˢ Ioc 0 t)
      (timeMeasure.prod timeMeasure) := by
  refine Measure.integrableOn_of_bounded (measure_Ioc_sq_ne_top t)
    (M := σ ^ 2 * t) (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
      σ ^ 2 * ((p.2 : ℝ) - p.1)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
  have h1 : (p.1 : ℝ) ≤ t := NNReal.coe_le_coe.2 hp.1.2
  have h2 : (p.2 : ℝ) ≤ t := NNReal.coe_le_coe.2 hp.2.2
  have h3 : (0 : ℝ) ≤ p.1 := p.1.coe_nonneg
  have h4 : (0 : ℝ) ≤ p.2 := p.2.coe_nonneg
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg σ) (sub_nonneg.2 h1),
    mul_nonneg (sq_nonneg σ) (sub_nonneg.2 h2), mul_nonneg (sq_nonneg σ) h3,
    mul_nonneg (sq_nonneg σ) h4]

include hBc hf₀ in
private lemma hoLee_measurable_stochTerm :
    Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦
      (hoLee hB hBmeas hBc H σ f₀ hf₀).stochTerm q.1 q.2.1 q.2.2 := by
  have hBm : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hBc hBmeas
  have hfwd : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ hoLeeFwd σ f₀ B q.1 q.2.1 q.2.2 := by
    unfold hoLeeFwd
    have h1 : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ B q.1 q.2.2 :=
      hBm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h2 : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ B 0 q.2.2 :=
      (hBmeas 0).comp (measurable_snd.comp measurable_snd)
    have h3 : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ f₀ q.2.1 :=
      hf₀.measurable.comp (measurable_fst.comp measurable_snd)
    fun_prop
  have hdrift : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ σ ^ 2 * ((q.2.1 : ℝ) - q.1) :=
    by fun_prop
  exact (hoLee hB hBmeas hBc H σ f₀ hf₀).measurable_stochTerm hfwd hdrift

/-- **The initial bond price of the Ho–Lee model**: `P(0,t) = exp(−∫₀ᵗ f₀)` on every path, since
the forward curve at time `0` is `f₀`. -/
theorem hoLee_bond_zero (t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBmeas hBc H σ f₀ hf₀).bond 0 t ω
      = Real.exp (-∫ u in Ioc 0 t, f₀ u ∂timeMeasure) := by
  change Real.exp (-∫ u in Ioc 0 t, hoLeeFwd σ f₀ B 0 u ω ∂timeMeasure) = _
  simp [hoLeeFwd]

/-- **Ho–Lee in the HJM framework: the expected discount factor is the initial bond price.**
`𝔼[exp(−∫₀ᵗ f(s,s) ds)] = exp(−∫₀ᵗ f₀)` for `t ≤ H`, with no integrability hypothesis: the
volatility is the constant `σ` (`integral_discount_eq_of_detVol`), the drift condition holds
(`hoLee_starDrift_eq`) and the stochastic term is jointly measurable because the Brownian paths
are continuous. -/
theorem hoLee_integral_discount {t : ℝ≥0} (htH : t ≤ H) :
    ∫ ω, (hoLee hB hBmeas hBc H σ f₀ hf₀).discount t ω ∂μ
      = Real.exp (-∫ u in Ioc 0 t, f₀ u ∂timeMeasure) :=
  (hoLee hB hBmeas hBc H σ f₀ hf₀).integral_discount_eq_of_detVol htH
    (σ := fun _ _ ↦ σ) (hoLee_bond_zero hB hBmeas hBc H σ f₀ hf₀ t)
    (ae_of_all _ fun _ ↦ hoLee_drift_integrableOn σ t) (fun _ _ _ ↦ rfl)
    (integrableOn_const (measure_Ioc_sq_ne_top t))
    (hoLee_measurable_stochTerm hB hBmeas hBc H σ f₀ hf₀)
    (ae_of_all _ fun ω s hs ↦ hoLee_starDrift_eq hB hBmeas hBc H σ f₀ hf₀ hs.2 ω)

end Model

section Seam

open MathFinLib.HoLee

/-- **The initial forward curve induced by a Ho–Lee short rate**: `f₀(u) = r₀ + ∫₀ᵘ θ − σ² u²/2`,
the curve whose integral `∫₀ᵀ f₀` is the mean `M(T)` of the integrated short rate less the
convexity term `σ² T³/6`. -/
noncomputable def hoLeeCurve (θ : ℝ → ℝ) (σ r₀ : ℝ) (u : ℝ≥0) : ℝ :=
  r₀ + (∫ s in (0 : ℝ)..u, θ s) - σ ^ 2 * (u : ℝ) ^ 2 / 2

lemma continuous_hoLeeCurve {θ : ℝ → ℝ} (hθ : Continuous θ) (σ r₀ : ℝ) :
    Continuous (hoLeeCurve θ σ r₀) :=
  ((continuous_const.add ((intervalIntegral.continuous_primitive
    (fun a b ↦ hθ.intervalIntegrable a b) 0).comp NNReal.continuous_coe)).sub
    (by fun_prop))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) {θ : ℝ → ℝ} (hθ : Continuous θ) (σ r₀ : ℝ)

private lemma integral_hoLeeCurve {θ : ℝ → ℝ} (hθ : Continuous θ) (σ r₀ T : ℝ) :
    (∫ x in (0 : ℝ)..T, r₀ + (∫ s in (0 : ℝ)..x, θ s) - σ ^ 2 * x ^ 2 / 2)
      = integratedMean θ r₀ T - σ ^ 2 * T ^ 3 / 6 := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ r₀ + ∫ s in (0 : ℝ)..x, θ s) volume 0 T :=
    (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hθ.intervalIntegrable a b) 0)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ σ ^ 2 * x ^ 2 / 2) volume 0 T :=
    (by fun_prop : Continuous fun x : ℝ ↦ σ ^ 2 * x ^ 2 / 2).intervalIntegrable _ _
  have h2 : ∫ x in (0 : ℝ)..T, σ ^ 2 * x ^ 2 / 2 = σ ^ 2 * (T : ℝ) ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  rw [intervalIntegral.integral_sub hint1 hint2, h2]
  rfl

/-- **The Ho–Lee bond at any observation time** on the induced curve. The affine coefficient
uses the drift clock restarted at `t`, and the rate loading is the remaining maturity. -/
theorem hoLee_bond_affine {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    let M := hoLee hB hBmeas hBc H σ (hoLeeCurve θ σ r₀) (continuous_hoLeeCurve hθ σ r₀)
    M.bond t T ω = bondA (fun s ↦ θ (t + s)) σ (T - (t : ℝ)) *
      Real.exp (-((T - (t : ℝ)) * M.shortRate t ω)) := by
  let r := hoLeeFwd σ (hoLeeCurve θ σ r₀) B t t ω
  let f := fun u : ℝ ↦ r₀ + (∫ s in (0 : ℝ)..u, θ s) - σ ^ 2 * u ^ 2 / 2 +
    σ ^ 2 * (t : ℝ) * (u - t / 2) + σ * (B t ω - B 0 ω)
  have shift (x : ℝ) : f (t + x) =
      r + (∫ s in (0 : ℝ)..x, θ (t + s)) - σ ^ 2 * x ^ 2 / 2 := by
    dsimp [f, r, hoLeeFwd, hoLeeCurve]
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (hθ.intervalIntegrable 0 t)
        (hθ.intervalIntegrable t (t + x))]
    ring
  have trans := intervalIntegral.integral_comp_add_left (a := 0) (b := (T : ℝ) - t) f (t : ℝ)
  rw [add_zero, add_sub_cancel] at trans
  have hc : Continuous (fun s : ℝ ↦ θ (t + s)) := by fun_prop
  change Real.exp (-∫ u in Ioc t T, f u ∂timeMeasure) = _ * Real.exp (-(((T : ℝ) - t) * r))
  rw [ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral ht f, ← trans]
  simp_rw [shift]
  rw [integral_hoLeeCurve hc, integratedMean_eq hc, bondA, ← Real.exp_add]
  congr 1
  ring

/-- **The seam with the short-rate Ho–Lee model.** For the initial curve `hoLeeCurve θ σ r₀` that
the short-rate model `dr = θ dt + σ dB` induces, the expected HJM discount factor of the Ho–Lee
HJM model is the short-rate bond price `𝔼[exp(−bondRate)]` of `HoLee.bondPrice_eq`
(`exp(−M(T) + σ² T³/6)`), where `HoLee.bondRate` is the Wiener representation of `∫₀ᵀ r`. The two
bond prices at time `0` agree; that the HJM short rate `f(t,t)` is the Ho–Lee short rate is not
proved. -/
theorem hoLee_integral_discount_eq_shortRate {T : ℝ≥0} (hT : T ≤ H) :
    ∫ ω, (hoLee hB hBmeas hBc H σ (hoLeeCurve θ σ r₀) (continuous_hoLeeCurve hθ σ r₀)).discount
        T ω ∂μ
      = ∫ ω, Real.exp (-(bondRate hB θ σ r₀ T ω)) ∂μ := by
  have h1 : ∫ u in Ioc 0 T, hoLeeCurve θ σ r₀ u ∂timeMeasure
      = integratedMean θ r₀ T - σ ^ 2 * (T : ℝ) ^ 3 / 6 := by
    unfold hoLeeCurve
    rw [ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := T))
      (fun x ↦ r₀ + (∫ s in (0 : ℝ)..x, θ s) - σ ^ 2 * x ^ 2 / 2), NNReal.coe_zero,
      integral_hoLeeCurve hθ]
  rw [hoLee_integral_discount hB hBmeas hBc H σ _ _ hT, bondPrice_eq hB θ σ r₀ T, h1]
  congr 1
  ring

end Seam

end HJM

namespace Contracts

open HJM ItoIntegralL2

variable {ι : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
  (hBmeas : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (σ : ℝ)
  (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀)

/-- **Coupon bond in the Ho–Lee HJM model**: a fixed schedule with payment dates `tᵢ ≤ H` is worth
`∑ᵢ exp(−∫₀^{tᵢ} f₀) cᵢ`, with no pricing and no integrability hypothesis. -/
theorem value_fixedFlows_hoLee (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ)
    (htH : ∀ i < n, t i ≤ H) :
    (fixedFlows t c n : Contract ι).value μ (hoLee hB hBmeas hBc H σ f₀ hf₀).discount X
      = ∑ i ∈ Finset.range n,
          Real.exp (-∫ u in Ioc 0 (t i), f₀ u ∂timeMeasure) * c i :=
  value_fixedFlows_hjm_of_detVol (hoLee hB hBmeas hBc H σ f₀ hf₀) X t c n
    (P := fun u ↦ Real.exp (-∫ v in Ioc 0 u, f₀ v ∂timeMeasure)) (σ := fun _ _ ↦ σ) htH
    (fun i _ ω ↦ hoLee_bond_zero hB hBmeas hBc H σ f₀ hf₀ (t i) ω)
    (fun i _ ↦ ae_of_all _ fun _ ↦ hoLee_drift_integrableOn σ (t i)) (fun _ _ _ ↦ rfl)
    (fun i _ ↦ integrableOn_const (measure_Ioc_sq_ne_top (t i)))
    (hoLee_measurable_stochTerm hB hBmeas hBc H σ f₀ hf₀)
    (fun i hi ↦ ae_of_all _ fun ω s hs ↦ hoLee_starDrift_eq hB hBmeas hBc H σ f₀ hf₀ hs.2 ω)

end Contracts
end MathFinLib
