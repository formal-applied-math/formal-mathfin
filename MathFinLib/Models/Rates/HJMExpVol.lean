/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMDriftCondition
public import MathFinLib.Models.Rates.HJMTrading

/-!
# The Heath–Jarrow–Morton model with exponentially decaying volatility

The forward volatility is `σ e^{-κ(u-t)}`, `κ ≠ 0`, and the drift is the one of the drift
condition. The forward curve is built over a Brownian motion with continuous paths from a
continuous initial curve, with the stochastic term integrated by parts so that it is defined path
by path. The model is regular (`HJMModel.IsRegular`), it satisfies `α* = ½σ*²`, and for the initial
curve induced by a forcing function `θ` it is an exponential-volatility model in the sense of
`HJMModel.HasExponentialVol`, so the Vasicek and Hull–White bond formulas apply to it. The measure
under which `B` is a Brownian motion is the one given; no change of measure is made.

## Main definitions

* `expVolFwd`, `expVol`: the HJM model with forward volatility `σ e^{-κ(u-t)}`.

## Main results

* `expVol_isRegular`: the model is regular.
* `expVol_starDrift_eq`: `α*(s,T) = ½σ*(s,T)²`.
* `expVol_isPricingMeasure`: the measure given prices the market of a bond and the bank account.
* `expVol_hasExponentialVol`: the bond formulas of `HasExponentialVol` apply.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1

## Tags

Heath–Jarrow–Morton, exponential volatility, Vasicek, Hull–White, forward curve, JEL E43,
MSC 91G30
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2
  StochasticFubini WienerByParts AdaptedDrift WienerIntegralL2
open FilteredIto.CommonProcessGeneral (itoProcessCLM)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0)

/-- **The forward curve with volatility `σ e^{-κ(u-t)}`**: the initial curve, the HJM drift
integrated in closed form, and the stochastic term `σ e^{-κu} ∫₀ᵗ e^{κs} dB_s` written by parts,
so that it is defined path by path. -/
noncomputable def expVolFwd (κ σ : ℝ) (f₀ : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0)
    (ω : Ω) : ℝ :=
  f₀ u + σ ^ 2 / (2 * κ ^ 2) * ((1 - Real.exp (-(κ * u))) ^ 2
      - (1 - Real.exp (-(κ * ((u : ℝ) - t)))) ^ 2)
    + σ * Real.exp (-(κ * u)) * (Real.exp (κ * t) * (B t ω - B 0 ω)
      - ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω))

private lemma integral_expVolDrift {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (t u : ℝ≥0) :
    ∫ s in Ioc 0 t, σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s)))
        * (1 - Real.exp (-(κ * ((u : ℝ) - s)))) ∂timeMeasure
      = σ ^ 2 / (2 * κ ^ 2) * ((1 - Real.exp (-(κ * u))) ^ 2
        - (1 - Real.exp (-(κ * ((u : ℝ) - t)))) ^ 2) := by
  rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
    (fun x ↦ σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - x))) * (1 - Real.exp (-(κ * ((u : ℝ) - x)))))]
  have hd (x : ℝ) : HasDerivAt
      (fun x ↦ -(σ ^ 2 / (2 * κ ^ 2)) * (1 - Real.exp (-(κ * ((u : ℝ) - x)))) ^ 2)
      (σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - x)))
        * (1 - Real.exp (-(κ * ((u : ℝ) - x))))) x := by
    have he : HasDerivAt (fun x ↦ -(κ * ((u : ℝ) - x))) κ x := by
      exact ((((hasDerivAt_id' x).const_sub (u : ℝ)).const_mul κ).fun_neg).congr_deriv (by ring)
    refine (((he.exp.const_sub 1).pow 2).const_mul _).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), NNReal.coe_zero, sub_zero]
  ring

/-- Along a continuous path the forward curve is continuous in date and maturity together. -/
theorem continuous_expVolFwd (κ σ : ℝ) {f₀ : ℝ≥0 → ℝ} (hf₀ : Continuous f₀) {ω : Ω}
    (hω : Continuous fun t ↦ B t ω) :
    Continuous fun p : ℝ≥0 × ℝ≥0 ↦ expVolFwd κ σ f₀ B p.1 p.2 ω := by
  have hI : Continuous fun t : ℝ≥0 ↦
      ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ Continuous.intervalIntegrable
      (by fun_prop) a b) 0).comp NNReal.continuous_coe
  unfold expVolFwd
  fun_prop

/-- **The HJM model with volatility `σ e^{-κ(u-t)}`** under its drift condition, over a
Brownian motion with continuous paths and for a continuous initial curve `f₀`. -/
noncomputable def expVol {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀) :
    HJMModel μ hB hBm H where
  fwd := expVolFwd κ σ f₀ B
  drift := fun s u _ ↦ σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s)))
    * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
  vol := fun s u _ ↦ σ * Real.exp (-(κ * ((u : ℝ) - s)))
  volLp := fun u ↦ WienerIntegralIto.detEmbed (μ := μ) H hBm
    ((σ * Real.exp (-(κ * u))) • kernelLp (g := fun s ↦ Real.exp (κ * s)) (by fun_prop) H)
  volLp_ae := fun u ↦ by
    refine WienerIntegralIto.coeFn_detEmbed (μ := μ) H hBm
      (F := fun s ↦ σ * Real.exp (-(κ * ((u : ℝ) - s)))) ?_
    filter_upwards [Lp.coeFn_smul (σ * Real.exp (-(κ * u)))
        (kernelLp (g := fun s ↦ Real.exp (κ * s)) (by fun_prop) H),
      (memLp_kernel (g := fun s ↦ Real.exp (κ * s)) (by fun_prop) H).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, kernelLp, h2, mul_assoc, ← Real.exp_add]
    ring_nf
  fwd_ito := fun u t _ htH ↦ by
    have hgc : Continuous fun s : ℝ ↦ Real.exp (κ * s) := by fun_prop
    have hI : itoProcessCLM (hB.isFilteredPreBrownian hBm) H t
        (WienerIntegralIto.detEmbed (μ := μ) H hBm
          ((σ * Real.exp (-(κ * u))) • kernelLp hgc H))
        = wienerIntegralLp B hB t ((σ * Real.exp (-(κ * u))) • kernelLp hgc t) := by
      refine WienerIntegralIto.itoProcessCLM_eq_wiener_of_det hB hBm htH _ _
        (fun s ↦ σ * Real.exp (-(κ * u)) * Real.exp (κ * s)) ?_ ?_
      · filter_upwards [Lp.coeFn_smul (σ * Real.exp (-(κ * u))) (kernelLp hgc t),
          (memLp_kernel hgc t).coeFn_toLp] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, kernelLp, h2]
      · have hc : ⇑((σ * Real.exp (-(κ * u))) • kernelLp hgc H)
            =ᵐ[volume.restrict (Ioc (0 : ℝ) H)]
              fun s ↦ σ * Real.exp (-(κ * u)) * Real.exp (κ * s) := by
          filter_upwards [Lp.coeFn_smul (σ * Real.exp (-(κ * u))) (kernelLp hgc H),
            (memLp_kernel hgc H).coeFn_toLp] with x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, kernelLp, h2]
        filter_upwards [WienerIntegralIto.coeFn_detEmbed (μ := μ) H hBm hc] with p hp _
        exact hp
    filter_upwards [wienerIntegralLp_kernelLp_ae_eq hB hBm hBc hgc (g' := fun s ↦
          κ * Real.exp (κ * s))
        (fun x ↦ (((hasDerivAt_id' x).const_mul κ).exp).congr_deriv (by ring)) (by fun_prop) t,
      Lp.coeFn_smul (σ * Real.exp (-(κ * u))) (wienerIntegralLp B hB t (kernelLp hgc t)),
      hB.eval_zero_ae_eq_zero] with ω h1 h2 h0
    rw [hI, map_smul, h2, Pi.smul_apply, smul_eq_mul, h1, integral_expVolDrift hκ]
    simp only [expVolFwd, h0, sub_zero, NNReal.coe_zero, sub_self, mul_zero,
      intervalIntegral.integral_same, add_zero]
  fwd_adapted := fun t u ↦ by
    have hBt (s : ℝ≥0) (hs : s ≤ t) :
        StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (B s) :=
      (stronglyAdapted_natFiltration hBm s).mono ((natFiltration hBm).mono hs)
    have hint : StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] fun ω ↦
        ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω) := by
      let : MeasurableSpace Ω := natFiltration hBm t
      have hm : StronglyMeasurable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
          κ * Real.exp (κ * s) * (B (min s.toNNReal t) ω - B 0 ω)) := by
        refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (u := fun (s : ℝ) (ω : Ω) ↦
            κ * Real.exp (κ * s) * (B (min s.toNNReal t) ω - B 0 ω)) (fun ω ↦ ?_) fun s ↦ ?_
        · have := hBc ω
          fun_prop
        · exact ((hBt _ (min_le_right _ _)).sub (hBt 0 zero_le)).const_mul _
      have e : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
            κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω))
          = fun ω ↦ ∫ s in Ioc (0 : ℝ) t,
              κ * Real.exp (κ * s) * (B (min s.toNNReal t) ω - B 0 ω) := by
        funext ω
        rw [intervalIntegral.integral_of_le t.coe_nonneg]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
      rw [e]
      exact hm.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) t))
    exact stronglyMeasurable_const.add
      (((stronglyMeasurable_const.mul ((hBt t le_rfl).sub (hBt 0 zero_le))).sub
        hint).const_mul _)
  drift_meas := fun _ ↦ (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
    σ ^ 2 / κ * Real.exp (-(κ * ((p.2 : ℝ) - p.1)))
      * (1 - Real.exp (-(κ * ((p.2 : ℝ) - p.1))))).measurable
  vol_meas := fun _ ↦ (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
    σ * Real.exp (-(κ * ((p.2 : ℝ) - p.1)))).measurable
  drift_integrable := fun u _ ↦ integrableOn_Ioc_of_continuousOn
    (Continuous.continuousOn (by fun_prop))
  fwd_integrable := fun t ω ↦ (((continuous_expVolFwd κ σ hf₀ (hBc ω)).comp
    (Continuous.prodMk_right t)).integrableOn_Icc (a := t) (b := H)).mono_set Ioc_subset_Icc_self
  shortRate_integrable := fun ω ↦ integrableOn_Ioc_of_continuousOn
    ((continuous_expVolFwd κ σ hf₀ (hBc ω)).comp (continuous_id.prodMk continuous_id)).continuousOn

variable {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀)

/-- **The model with exponentially decaying volatility is regular.** -/
theorem expVol_isRegular : (expVol hB hBm hBc H hκ σ f₀ hf₀).IsRegular := by
  refine HJMModel.IsRegular.of_detVol _ hBc (fun ω ↦ continuous_expVolFwd κ σ hf₀ (hBc ω))
    (fun u ω ω' ↦ ?_)
    (α := fun s u ↦ σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s)))
      * (1 - Real.exp (-(κ * ((u : ℝ) - s)))))
    (σ := fun s u ↦ σ * Real.exp (-(κ * ((u : ℝ) - s)))) (by fun_prop) (by fun_prop)
    (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  change expVolFwd κ σ f₀ B 0 u ω = expVolFwd κ σ f₀ B 0 u ω'
  simp [expVolFwd]

/-- **The drift condition of the exponential-volatility model**, `α*(s,T) = ½σ*(s,T)²`. -/
theorem expVol_starDrift_eq (s T : ℝ≥0) (ω : Ω) :
    (expVol hB hBm hBc H hκ σ f₀ hf₀).starDrift s T ω
      = (expVol hB hBm hBc H hκ σ f₀ hf₀).starVol s T ω ^ 2 / 2 := by
  set M := expVol hB hBm hBc H hκ σ f₀ hf₀ with hM
  rcases le_total T s with hTs | hsT
  · rw [M.starDrift_of_ge hTs, M.starVol_of_ge hTs]
    simp
  have hv (u : ℝ≥0) (hu : s ≤ u) : M.starVol s u ω = σ * vasicekBondB κ ((u : ℝ) - s) :=
    M.starVol_of_exp_vol hu hκ fun _ _ ↦ rfl
  refine (timeIntegral_eq_half_sq_iff (t := s) (a := fun u ↦ M.drift s u ω)
    (s := fun u ↦ M.vol s u ω) ?_ ?_).2 (fun u hu ↦ ?_) T hsT
  · exact Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
      σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s))) * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
      by fun_prop)
  · exact Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
      σ * Real.exp (-(κ * ((u : ℝ) - s))) by fun_prop)
  · change _ = _ * M.starVol s u ω
    rw [hv u hu]
    change σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s))) * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
      = σ * Real.exp (-(κ * ((u : ℝ) - s))) * (σ * vasicekBondB κ ((u : ℝ) - s))
    rw [vasicekBondB]
    field_simp

/-- **The measure given is a pricing measure of the bond market**: with volatility
`σ e^{-κ(u-t)}` the discounted `T`-bond is a martingale up to `T`. -/
theorem expVol_isPricingMeasure {T : ℝ≥0} (hT : T ≤ H) :
    ((expVol_isRegular hB hBm hBc H hκ σ f₀ hf₀).bondMarket T).IsPricingMeasure T μ := by
  refine (expVol_isRegular hB hBm hBc H hκ σ f₀ hf₀).isPricingMeasure_bondMarket hT
    (ae_of_all _ fun ω s _ ↦ expVol_starDrift_eq hB hBm hBc H hκ σ f₀ hf₀ s T ω)
    (C := |σ| * ((1 + Real.exp (|κ| * T)) / |κ|)) fun s ω ↦ ?_
  rcases le_total T s with hTs | hsT
  · rw [HJMModel.starVol_of_ge _ hTs, abs_zero]
    positivity
  rw [HJMModel.starVol_of_exp_vol _ hsT hκ fun _ _ ↦ rfl, abs_mul, vasicekBondB, abs_div]
  have h1 : Real.exp (-(κ * ((T : ℝ) - s))) ≤ Real.exp (|κ| * T) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsT))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ s.coe_nonneg) (abs_nonneg κ)
  gcongr
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_of_pos (Real.exp_pos _)]
  gcongr

/-- **The model is an exponential-volatility model in the sense of `HasExponentialVol`** when its
initial curve is the one induced by the forcing `θ`, so the Vasicek and Hull–White bond formulas
apply to it. -/
theorem expVol_hasExponentialVol (θ : ℝ → ℝ) (r₀ : ℝ)
    (hf : ∀ u : ℝ≥0, f₀ u = HullWhite.deterministic θ κ r₀ u
      - σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * u))) ^ 2) :
    (expVol hB hBm hBc H hκ σ f₀ hf₀).HasExponentialVol θ κ σ r₀ where
  vol _ _ _ _ := rfl
  continuous s _ := Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
    σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s))) * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
    by fun_prop)
  drift s ω u _ := expVol_starDrift_eq hB hBm hBc H hκ σ f₀ hf₀ s u ω
  initial u ω := by
    change expVolFwd κ σ f₀ B 0 u ω = _
    simp [expVolFwd, hf]

end HJM
end MathFinLib
