/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.Rates.ShortRate
public import MathFin.Models.Rates.VasicekMarket
public import MathFin.Models.Rates.HullWhiteBondPriceAt
public import MathFin.Models.Rates.GSRBondPriceAt

/-!
# The market of a short-rate model

A short-rate model with integrated rate `R t = ∫₀ᵗ r` is a market once it is read as one:
the bank account `N t = exp (R t)` is the numéraire and the zero-coupon bonds are the traded
assets (`Market.ofShortRate`). The reference measure `μ` is read as the pricing measure, as in
`Models/Rates/ShortRate.lean`. The Wiener integrals that define the Gaussian models are
`𝓕_t`-measurable only almost surely, whereas a `Market` asks for exact adaptedness, so the
market takes the `𝓕_t`-measurable representative `μ[R t | 𝓕 t]` of the integrated rate, as
`vasicekMarket` does, and the bond is worth the conditional expectation of its discount factor,
held in the bank account after maturity: `N_t · 𝔼[exp(−R τ) | 𝓕_{t ∧ τ}]`.

Nothing about the rate is needed for the market to be priced by `μ`: the deflated bond frozen at the
horizon is the Doob martingale of the discount factor (`isPricingMeasure_ofShortRate`). When the
integrated rate is integrable, almost surely `𝓕_t`-measurable and starts at `0`, the price of a
schedule of fixed cash flows is the schedule on the zero curve `𝔼_μ[exp(−R tᵢ)]`
(`price_fixedFlows_ofShortRate`), which is `value_fixedFlows_vasicek`,
`value_fixedFlows_hullWhite` and `value_fixedFlows_gsr` read as prices
(`price_fixedFlows_vasicek`, `price_fixedFlows_hullWhite`, `price_fixedFlows_gsr`).

## Main definitions

* `MathFin.Market.ofShortRate`: the market of an integrated short rate, with the bank account as
  numéraire and the zero-coupon bonds of given maturities as assets.

## Main results

* `MathFin.Market.isPricingMeasure_ofShortRate`: `μ` prices the market at every horizon.
* `MathFin.Market.price_fixedFlows_ofShortRate`: a schedule of fixed cash flows is worth its flows
  on the zero curve of the integrated rate.
* `MathFin.Rates.price_fixedFlows_vasicek`, `MathFin.Rates.price_fixedFlows_hullWhite`,
  `MathFin.Rates.price_fixedFlows_gsr`: the coupon bond of the Vasicek, Hull–White and two-piece GSR
  models as a market price.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  sec. 1.2; sec. 3.2.1; sec. 3.3
* [J. Hull and A. White, *Pricing interest-rate-derivative securities*][HullWhite1990]
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]

## Tags

short-rate model, bank account, bond market, pricing measure, coupon bond, Vasicek model,
Hull–White model, MSC 91G30, JEL E43, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real MathFin MathFin.Contracts
open scoped NNReal
open ItoIntegralL2

namespace MathFin.Market

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **The market of a short-rate model**: with integrated short rate `R`, the numéraire is the bank
account `exp (R t)`, through the `𝓕_t`-measurable representative `μ[R t | 𝓕 t]`, and the asset `i`
is the zero-coupon bond of maturity `τ i`, worth `N_t · μ[exp(−R (τ i)) | 𝓕_{t ∧ τ i}]`: before
`τ i` the conditional expectation of its discount factor, after it its proceeds held in the bank
account. The reference measure `μ` is read as the pricing measure. -/
noncomputable def ofShortRate (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (R : ℝ≥0 → Ω → ℝ)
    (τ : ι → ℝ≥0) : Market ι Ω where
  P := μ
  𝓕 := 𝓕
  asset i t ω := Real.exp (μ[R t | 𝓕 t] ω)
    * (μ[fun ω' ↦ Real.exp (-R (τ i) ω') | 𝓕 (min t (τ i))]) ω
  numeraire t ω := Real.exp (μ[R t | 𝓕 t] ω)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted i t :=
    (Real.continuous_exp.comp_stronglyMeasurable stronglyMeasurable_condExp).mul
      (stronglyMeasurable_condExp.mono (𝓕.mono (min_le_left t (τ i))))
  numeraire_adapted _ := Real.continuous_exp.comp_stronglyMeasurable stronglyMeasurable_condExp

/-- **The reference measure prices the market of a short-rate model.** The deflated bond frozen at
the horizon `T` is `μ[exp(−R (τ i)) | 𝓕_{t ∧ T ∧ τ i}]`, the Doob martingale of its discount
factor. -/
theorem isPricingMeasure_ofShortRate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℝ≥0 mΩ) (R : ℝ≥0 → Ω → ℝ) (τ : ι → ℝ≥0) (T : ℝ≥0) :
    (ofShortRate μ 𝓕 R τ).IsPricingMeasure T μ := by
  refine .of_isEquivProbMeasure ⟨inferInstance, .rfl, .rfl⟩ fun i ↦ ?_
  have h : (fun t ↦ (ofShortRate μ 𝓕 R τ).deflated i (min t T))
      = fun t ↦ μ[fun ω' ↦ Real.exp (-R (τ i) ω') | 𝓕 (min t (min T (τ i)))] := by
    funext t ω
    simp only [Market.deflated, ofShortRate, min_assoc]
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  rw [h]
  exact martingale_min_of_martingale
    (martingale_condExp (fun ω' ↦ Real.exp (-R (τ i) ω')) 𝓕 μ) (min T (τ i))

/-- **A schedule of fixed cash flows is worth its flows on the zero curve of the integrated
rate**: in the market of a short-rate model whose integrated rate is integrable, almost surely
`𝓕_t`-measurable and starts at `0`, a schedule paying `cᵢ` at `tᵢ` is worth `∑ P(tᵢ) cᵢ` as soon as
`𝔼_μ[exp(−R tᵢ)] = P(tᵢ) ≠ 0`. -/
theorem price_fixedFlows_ofShortRate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℝ≥0 mΩ) (R : ℝ≥0 → Ω → ℝ) (τ : ι → ℝ≥0)
    (hR : ∀ s, AEStronglyMeasurable[𝓕 s] (R s) μ) (hRi : ∀ s, Integrable (R s) μ)
    (h0 : R 0 =ᵐ[μ] 0) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) {P : ℝ≥0 → ℝ}
    (hP : ∀ i < n, zeroCurve μ (shortRateDiscount R) (t i) = P (t i))
    (hP0 : ∀ i < n, P (t i) ≠ 0) :
    (ofShortRate μ 𝓕 R τ).price μ (fixedFlows t c n) = ∑ i ∈ Finset.range n, P (t i) * c i := by
  have hae (s : ℝ≥0) : μ[R s | 𝓕 s] =ᵐ[μ] R s :=
    condExp_of_aestronglyMeasurable' (𝓕.le s) (hR s) (hRi s)
  rw [Market.price]
  refine value_fixedFlows_of_zeroCurve_eq _ t c n (fun i hi ↦ ?_) hP0
  rw [← hP i hi, zeroCurve, zeroCurve]
  refine integral_congr_ae ?_
  filter_upwards [hae 0, hae (t i), h0] with ω h₀ h₁ h₂
  simp [Market.deflator, ofShortRate, shortRateDiscount, h₀, h₁, h₂, Real.exp_neg]

end MathFin.Market

namespace MathFin.Rates

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))

/-- The Wiener integral of a kernel on `(0, T]` is almost surely `𝓕_T`-measurable, for the natural
filtration of `B`. -/
lemma aestronglyMeasurable_wienerIntegralLp {T : ℝ≥0}
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    AEStronglyMeasurable[natFiltration hBm T] (WienerIntegralL2.wienerIntegralLp B hB T f) μ :=
  mem_lpMeas_iff_aestronglyMeasurable.1 (wienerIntegralLp_mem_lpMeas hB hBm (t := T) f)

/-- The Wiener integral of a kernel is integrable: it is an element of `L²(μ)` on a probability
space. -/
lemma integrable_wienerIntegralLp {T : ℝ≥0}
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    Integrable (WienerIntegralL2.wienerIntegralLp B hB T f) μ :=
  (Lp.memLp _).integrable one_le_two

omit [IsProbabilityMeasure μ] in
/-- The Wiener integral of the zero kernel on `(0, 0]` vanishes almost surely. -/
lemma wienerIntegralLp_zero_ae
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) ((0 : ℝ≥0) : ℝ)))) :
    ∀ᵐ ω ∂μ, WienerIntegralL2.wienerIntegralLp B hB 0 f ω = 0 := by
  have hf : f = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mpr (by
      simp only [NNReal.coe_zero, lt_self_iff_false, not_false_eq_true, Set.Ioc_eq_empty,
        Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot)
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
  rw [hf, map_zero]
  exact hω

/-- **A coupon bond in the Vasicek model is a market price**: in the market of the Vasicek short
rate, the schedule paying `cᵢ` at `tᵢ` is worth `∑ A(tᵢ) e^{−B(tᵢ) r₀} cᵢ`
(`Contracts.value_fixedFlows_vasicek`, read as a price). -/
theorem price_fixedFlows_vasicek (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (τ : ι → ℝ≥0)
    (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (Market.ofShortRate μ (natFiltration hBm) (vasicekIntegratedRate hB r₀ θ σ hκ) τ).price μ
        (fixedFlows t c n)
      = ∑ i ∈ Finset.range n, vasicekBondFormula θ σ κ (t i) r₀ * c i :=
  Market.price_fixedFlows_ofShortRate μ (natFiltration hBm) _ τ
    (aestronglyMeasurable_vasicekIntegratedRate hB hBm r₀ θ σ hκ)
    (integrable_vasicekIntegratedRate hB r₀ θ σ hκ) (vasicekIntegratedRate_zero_ae hB r₀ θ σ hκ)
    t c n (P := fun s ↦ vasicekBondFormula θ σ κ s r₀)
    (fun i _ ↦ vasicekBondPrice_affine hB r₀ θ σ hκ (t i))
    fun _ _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

/-- **A coupon bond in the Hull–White model is a market price**: in the market of the
Hull–White short rate with continuous forcing `θ`, the schedule paying `cᵢ` at `tᵢ` is worth
`∑ A(tᵢ) e^{−B(tᵢ) r₀} cᵢ` (`Contracts.value_fixedFlows_hullWhite`, read as a price). -/
theorem price_fixedFlows_hullWhite {θ : ℝ → ℝ} (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ)
    (τ : ι → ℝ≥0) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (Market.ofShortRate μ (natFiltration hBm) (HullWhite.integratedRate hB θ κ σ r₀ hκ) τ).price μ
        (fixedFlows t c n)
      = ∑ i ∈ Finset.range n,
          HullWhite.bondA θ σ κ (t i) * Real.exp (-(vasicekBondB κ (t i) * r₀)) * c i :=
  Market.price_fixedFlows_ofShortRate μ (natFiltration hBm) _ τ
    (fun s ↦ ((aestronglyMeasurable_wienerIntegralLp hB hBm
      (vasicekIntegratedKernelLp hκ s)).const_mul σ).const_add _)
    (fun s ↦ (integrable_const _).add
      ((integrable_wienerIntegralLp hB (vasicekIntegratedKernelLp hκ s)).const_mul σ))
    (by
      filter_upwards [wienerIntegralLp_zero_ae hB (vasicekIntegratedKernelLp hκ 0)] with ω hω
      simp [HullWhite.integratedMean]
      exact Or.inr hω)
    t c n (P := fun s ↦ HullWhite.bondA θ σ κ s * Real.exp (-(vasicekBondB κ s * r₀)))
    (fun i _ ↦ HullWhite.bondPrice_affine hB θ κ σ r₀ hθ hκ (t i))
    fun _ _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

/-- **A coupon bond in the two-piece GSR model is a market price**: in the market of the GSR short
rate with volatility `σ₁` before `T*` and `σ₂` after, the schedule paying `cᵢ` at dates `tᵢ ≥ T*` is
worth `∑ exp(−M(tᵢ) + V(tᵢ)/2) cᵢ` (`Contracts.value_fixedFlows_gsr`, read as a price). -/
theorem price_fixedFlows_gsr (r₀ θ σ1 σ2 : ℝ) {κ : ℝ} (hκ : 0 < κ) (Tstar : ℝ≥0)
    (τ : ι → ℝ≥0) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) (ht : ∀ i < n, Tstar ≤ t i) :
    (Market.ofShortRate μ (natFiltration hBm) (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar) τ).price μ
        (fixedFlows t c n)
      = ∑ i ∈ Finset.range n, Real.exp (-(vasicekIntegratedMean r₀ θ κ (t i))
          + gsrBondV κ σ1 σ2 (Tstar : ℝ) (t i) / 2) * c i :=
  Market.price_fixedFlows_ofShortRate μ (natFiltration hBm) _ τ
    (fun s ↦ (aestronglyMeasurable_wienerIntegralLp hB hBm
      (gsrKernelLp hκ σ1 σ2 (Tstar : ℝ) s)).const_add _)
    (fun s ↦ (integrable_const _).add
      (integrable_wienerIntegralLp hB (gsrKernelLp hκ σ1 σ2 (Tstar : ℝ) s)))
    (by
      filter_upwards [wienerIntegralLp_zero_ae hB (gsrKernelLp hκ σ1 σ2 (Tstar : ℝ) 0)] with ω hω
      simp [gsrIntegratedRate, vasicekIntegratedMean, vasicekBondB]
      exact hω)
    t c n (P := fun s ↦ Real.exp (-(vasicekIntegratedMean r₀ θ κ s)
      + gsrBondV κ σ1 σ2 (Tstar : ℝ) s / 2))
    (fun i hi ↦ gsrBondPrice_eq hB r₀ θ σ1 σ2 hκ Tstar (t i) (ht i hi))
    fun _ _ ↦ (Real.exp_pos _).ne'

end MathFin.Rates
