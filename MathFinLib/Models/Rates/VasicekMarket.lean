/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.ShortRateMarket
public import MathFinLib.Models.Rates.VasicekBondPriceAt
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.Ito.IntegralBase

/-!
# The Vasicek bond market

The first `Market` of the library with a stochastic numéraire: the Vasicek short rate, the bank
account `N_t = exp ∫₀ᵗ r` as numéraire, and the zero-coupon bond of maturity `T` as the traded
asset. It is the market of a short-rate model (`Market.ofShortRate`,
`Models/Rates/ShortRateMarket.lean`) at the Vasicek integrated rate, with the one bond
(`Rates.vasicekMarket`), so it is priced by the reference measure and carries the coupon-bond price
of any schedule (`price_fixedFlows_vasicek`). The reference measure `μ` is read as the pricing
measure: the model is specified risk-neutrally (the drift `θ` and the short-rate dynamics are those
under the pricing measure), and no physical measure is constructed.

The information is the natural filtration of the Brownian motion `B`. The short rate and the
integrated rate are Wiener integrals, that is, classes in `L²(μ)`, which are `𝓕_t`-measurable only
almost surely (`wienerIntegralLp_mem_lpMeas`), whereas a `Market` asks for exact strong
adaptedness. The market therefore uses the `𝓕_t`-measurable representatives
`μ[· | 𝓕_t]` of the Wiener integrals (`vasicekBankAccount`, `vasicekShortRate`): a Wiener
integral that is almost surely `𝓕_t`-measurable is almost surely its own conditional expectation
(`condExp_of_aestronglyMeasurable'`), so the representatives change nothing but a null set.

The bond is worth `N_t · 𝔼[exp(−∫₀ᵀ r) | 𝓕_{t∧T}]`. The Markov property of the Vasicek rate gives
its closed form: before `T` it is `P(t, T) = A(T − t) exp(−B(T − t) r_t)`
(`vasicekBondPriceRep`), and after `T` its proceeds are held in the bank account, so almost surely
the asset is `N_t P(t∧T, T) / N_{t∧T}` (`vasicekMarket_asset_ae_eq`).

## Main definitions

* `MathFinLib.Rates.vasicekBankAccount`: the bank account `exp ∫₀ᵗ r`, through the `𝓕_t`-measurable
  representative of the integrated rate.
* `MathFinLib.Rates.vasicekShortRate`: the short rate `r_t`, through the `𝓕_t`-measurable
  representative of its diffusion term.
* `MathFinLib.Rates.vasicekBondPriceRep`: the bond price `A(T − t) exp(−B(T − t) r_t)`.
* `MathFinLib.Rates.vasicekMarket`: the market of the bank account and the zero-coupon bond, the
  short-rate market `Market.ofShortRate` at the Vasicek integrated rate.

## Main results

* `MathFinLib.Rates.integral_vasicekShortRate`: the expected short rate is the Vasicek mean.
* `MathFinLib.Rates.isPricingMeasure_vasicekMarket`: the reference measure prices the market at the
  horizon `T` (`Market.isPricingMeasure_ofShortRate`): the deflated bond frozen at `T` is
  `𝔼[exp(−∫₀ᵀ r) | 𝓕_t∧T]`, a Doob martingale.
* `MathFinLib.Rates.vasicekMarket_asset_ae_eq`: the closed form of the traded bond, almost surely
  `N_t P(t∧T, T) / N_{t∧T}` (`vasicekBondPrice_condExp`).
* `MathFinLib.Rates.price_fixedFlows_vasicek`: a coupon bond in the Vasicek model is a market price.
* `MathFinLib.Rates.price_pay_vasicekMarket`: the market price of one unit paid at `T` is the
  Vasicek
  bond price `A(T) exp(−B(T) r₀)`.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.2.1
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]

## Tags

Vasicek model, bond market, bank account, stochastic numéraire, pricing measure, short rate,
MSC 91G30, MSC 60H05, JEL E43, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real MathFinLib MathFinLib.Contracts
open scoped NNReal
open ItoIntegralL2

namespace MathFinLib.Rates

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
  (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ)

/-- **The bank account** `exp ∫₀ᵗ r`, through the `𝓕_t`-measurable representative
`μ[∫₀ᵗ r | 𝓕_t]` of the integrated rate. -/
noncomputable def vasicekBankAccount (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (μ[vasicekIntegratedRate hB r₀ θ σ hκ t | natFiltration hBm t] ω)

variable (κ) in
/-- **The short rate** `r_t = m_t + σ ∫₀ᵗ e^{−κ(t−u)} dB_u`, through the `𝓕_t`-measurable
representative of the Wiener integral. -/
noncomputable def vasicekShortRate (t : ℝ≥0) (ω : Ω) : ℝ :=
  vasicekSDEMean r₀ θ κ t + μ[vasicekDiffusionTerm hB κ σ t | natFiltration hBm t] ω

variable (κ) in
/-- **The Vasicek bond price at `t ≤ T`**, `A(T − t) exp(−B(T − t) r_t)`. -/
noncomputable def vasicekBondPriceRep (T t : ℝ≥0) (ω : Ω) : ℝ :=
  vasicekBondA θ σ κ ((T - t : ℝ≥0) : ℝ)
    * Real.exp (-(vasicekBondB κ ((T - t : ℝ≥0) : ℝ) * vasicekShortRate hB hBm r₀ θ σ κ t ω))

lemma aestronglyMeasurable_vasicekIntegratedRate (t : ℝ≥0) :
    AEStronglyMeasurable[natFiltration hBm t] (vasicekIntegratedRate hB r₀ θ σ hκ t) μ :=
  ((mem_lpMeas_iff_aestronglyMeasurable.1
    (wienerIntegralLp_mem_lpMeas hB hBm (t := t)
      (vasicekIntegratedKernelLp hκ t))).const_mul σ).const_add _

lemma aestronglyMeasurable_vasicekDiffusionTerm (t : ℝ≥0) :
    AEStronglyMeasurable[natFiltration hBm t] (vasicekDiffusionTerm hB κ σ t) μ :=
  (mem_lpMeas_iff_aestronglyMeasurable.1
    (wienerIntegralLp_mem_lpMeas hB hBm (t := t)
      (ouKernelLp κ t))).const_mul σ

lemma integrable_vasicekIntegratedRate (t : ℝ≥0) :
    Integrable (vasicekIntegratedRate hB r₀ θ σ hκ t) μ :=
  (integrable_const _).add (((Lp.memLp _).integrable one_le_two).const_mul σ)

lemma integrable_vasicekDiffusionTerm (t : ℝ≥0) :
    Integrable (vasicekDiffusionTerm hB κ σ t) μ :=
  ((Lp.memLp _).integrable one_le_two).const_mul σ


omit [IsProbabilityMeasure μ] in
lemma vasicekIntegratedRate_zero_ae :
    ∀ᵐ ω ∂μ, vasicekIntegratedRate hB r₀ θ σ hκ 0 ω = 0 := by
  have hf : vasicekIntegratedKernelLp hκ 0 = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mpr (by simp; exact Filter.eventually_bot)
  have h : WienerIntegralL2.wienerIntegralLp B hB 0 (vasicekIntegratedKernelLp hκ 0) = 0 := by
    rw [hf, map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
  rw [vasicekIntegratedRate, h, hω]
  simp [vasicekIntegratedMean, vasicekBondB]

/-- The bank account is almost surely `exp ∫₀ᵗ r`: the Wiener integral is almost surely its own
`𝓕_t`-measurable representative. -/
lemma vasicekBankAccount_ae_eq (t : ℝ≥0) :
    vasicekBankAccount hB hBm r₀ θ σ hκ t
      =ᵐ[μ] fun ω ↦ Real.exp (vasicekIntegratedRate hB r₀ θ σ hκ t ω) :=
  (condExp_of_aestronglyMeasurable' ((natFiltration hBm).le t)
    (aestronglyMeasurable_vasicekIntegratedRate hB hBm r₀ θ σ hκ t)
    (integrable_vasicekIntegratedRate hB r₀ θ σ hκ t)).fun_comp Real.exp

/-- The short rate is almost surely `m_t + σ ∫₀ᵗ e^{−κ(t−u)} dB_u`. -/
lemma vasicekShortRate_ae_eq (t : ℝ≥0) :
    vasicekShortRate hB hBm r₀ θ σ κ t
      =ᵐ[μ] fun ω ↦ vasicekSDEMean r₀ θ κ t + vasicekDiffusionTerm hB κ σ t ω :=
  (condExp_of_aestronglyMeasurable' ((natFiltration hBm).le t)
    (aestronglyMeasurable_vasicekDiffusionTerm hB hBm σ t)
    (integrable_vasicekDiffusionTerm hB σ t)).fun_comp (vasicekSDEMean r₀ θ κ t + ·)

/-- **The expected short rate is the Vasicek mean** `m_t = θ + (r₀ − θ) e^{−κt}`: the Wiener
integral has mean zero. -/
theorem integral_vasicekShortRate (t : ℝ≥0) :
    ∫ ω, vasicekShortRate hB hBm r₀ θ σ κ t ω ∂μ = vasicekSDEMean r₀ θ κ t := by
  rw [integral_congr_ae (vasicekShortRate_ae_eq hB hBm r₀ θ σ (κ := κ) t),
    integral_add (integrable_const _) (integrable_vasicekDiffusionTerm hB σ t)]
  simp only [vasicekDiffusionTerm, integral_const_mul,
    WienerIntegralL2.integral_wienerIntegralLp, mul_zero, add_zero, integral_const,
    probReal_univ, one_smul]

/-- **The Vasicek bond market**: the market of the Vasicek short rate (`Market.ofShortRate`) with
the one zero-coupon bond of maturity `T`. The information is the natural filtration of `B`, the
numéraire is the bank account `exp ∫₀ᵗ r` (`vasicekBankAccount`), and the asset is worth
`N_t · 𝔼[exp(−∫₀ᵀ r) | 𝓕_{t∧T}]`: the bond price before `T` and its proceeds held in the bank
account after (closed form in `vasicekMarket_asset_ae_eq`). The reference measure `μ` is read as
the pricing measure. -/
noncomputable def vasicekMarket (T : ℝ≥0) : Market Unit Ω :=
  Market.ofShortRate μ (natFiltration hBm) (vasicekIntegratedRate hB r₀ θ σ hκ) fun _ ↦ T

/-- **The closed form of the traded bond**: almost surely the asset of the Vasicek market is
`N_t P(t∧T, T) / N_{t∧T}`, the bond price `A(T − t) exp(−B(T − t) r_t)` before `T` and its
proceeds held in the bank account after. It is the conditional discount factor
(`vasicekBondPrice_condExp`) in the representatives of the market. -/
theorem vasicekMarket_asset_ae_eq (T t : ℝ≥0) :
    (vasicekMarket hB hBm r₀ θ σ hκ T).asset () t =ᵐ[μ] fun ω ↦
      vasicekBankAccount hB hBm r₀ θ σ hκ t ω
        * (vasicekBondPriceRep hB hBm r₀ θ σ κ T (min t T) ω
          / vasicekBankAccount hB hBm r₀ θ σ hκ (min t T) ω) := by
  filter_upwards [vasicekBondPrice_condExp hB hBm r₀ θ σ hκ (min_le_right t T),
    vasicekBankAccount_ae_eq hB hBm r₀ θ σ hκ (min t T),
    vasicekShortRate_ae_eq hB hBm r₀ θ σ (κ := κ) (min t T)] with ω h₁ h₂ h₃
  refine congrArg (vasicekBankAccount hB hBm r₀ θ σ hκ t ω * ·) (h₁.trans ?_)
  rw [vasicekBondPriceRep, h₃, h₂]
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  ring

/-- **The reference measure prices the Vasicek bond market.** The deflated bond frozen at `T` is
almost surely `μ[exp(−∫₀ᵀ r) | 𝓕_{t∧T}]`, the Doob martingale of the discount factor over
`[0, T]`; `Q = μ` is trivially equivalent to the reference measure. -/
theorem isPricingMeasure_vasicekMarket (T : ℝ≥0) :
    (vasicekMarket hB hBm r₀ θ σ hκ T).IsPricingMeasure T μ :=
  Market.isPricingMeasure_ofShortRate μ (natFiltration hBm) (vasicekIntegratedRate hB r₀ θ σ hκ)
    (fun _ ↦ T) T

/-- **The market price of one unit paid at `T` is the Vasicek bond price** `A(T) exp(−B(T) r₀)`,
under the reference measure, the pricing measure of `isPricingMeasure_vasicekMarket`: the value
of the unit payment with the stochastic deflator `N₀/N_T = exp(−∫₀ᵀ r)` (almost surely). -/
theorem price_pay_vasicekMarket (T : ℝ≥0) :
    (vasicekMarket hB hBm r₀ θ σ hκ T).price μ (zeroCouponBond T)
      = vasicekBondFormula θ σ κ T r₀ := by
  rw [← vasicekBondPrice_affine hB r₀ θ σ hκ T, Market.price_contract, Contract.value_pay]
  refine integral_congr_ae ?_
  filter_upwards [vasicekBankAccount_ae_eq hB hBm r₀ θ σ hκ 0,
    vasicekBankAccount_ae_eq hB hBm r₀ θ σ hκ T,
    vasicekIntegratedRate_zero_ae hB r₀ θ σ hκ] with ω h₀ h₁ h₂
  simp only [vasicekBankAccount] at h₀ h₁
  simp [Payoff.eval, Market.deflator, vasicekMarket, Market.ofShortRate, h₀, h₁, h₂,
    Real.exp_neg]

/-- **A coupon bond in the Vasicek model is a market price**: in the market of the Vasicek short
rate, the schedule paying `cᵢ` at `tᵢ` is worth `∑ A(tᵢ) e^{−B(tᵢ) r₀} cᵢ`
(`Contracts.value_fixedFlows_vasicek`, read as a price). -/
theorem price_fixedFlows_vasicek {ι : Type*} (τ : ι → ℝ≥0)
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

end MathFinLib.Rates
