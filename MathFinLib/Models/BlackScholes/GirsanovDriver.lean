/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Probability.Brownian.Ito.Filtered.ConstantIntegral

/-!
# The driver of the Black–Scholes Girsanov measure

The Girsanov measure `Q*` of the market price of risk `θ = (m − r)/σ` is a pricing measure of the
Black–Scholes market (`isPricingMeasure_constGirsanovMeasure`). Under `Q*` the process
`W*_u = W_u + θ min(u, H)` is a pre-Brownian motion with the same natural filtration as `W`: it
agrees for each `u` almost surely with `B^θ`, which is Brownian under `Q*`. On `[0, H]` the
deflated asset is pointwise `S₀ exp(σ W*_u − σ²u/2)`, and the stock is the risk-neutral stock
driven by `W*`. The density of `Q*` is the Wald density `exp(−θ W_H − θ²H/2)`.

That every pricing measure agrees with `Q*` at maturity is
`MathFinLib.Models.BlackScholes.Completeness`.

## Main definitions

* `BlackScholes.girsanovDriver`: the driver `W_u + θ min(u, H)`, a pre-Brownian motion under the
  Girsanov measure.

## Main results

* `BlackScholes.isPreBrownianReal_girsanovDriver`: it is a pre-Brownian motion under `Q*`.
* `BlackScholes.natFiltration_girsanovDriver`: it generates the filtration of `W`.
* `BlackScholes.deflated_market_eq_girsanovDriver`, `market_asset_eq_girsanovDriver`: the deflated
  asset and the stock in terms of the driver.
* `BlackScholes.constGirsanovMeasure_eq_withDensity_wald`: the density of `Q*` is
  `exp(−θ W_H − θ²H/2)`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.5

## Tags

Black–Scholes market, risk-neutral measure, Girsanov theorem, Wald density, Brownian motion,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathFinLib ItoIntegralL2 ItoIntegralProcessContinuousModification

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **The driver of the Girsanov measure**: `W*_u = W_u + θ min(u, H)`. Under the Girsanov measure
`Q*` of the constant price of risk `θ` at the horizon `H` it is a Brownian motion; the drift stops
at the horizon, where `Z_H` stops. -/
def girsanovDriver (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (H : ℝ≥0) (u : ℝ≥0) (ω : Ω) : ℝ :=
  W u ω + θ * (min u H : ℝ≥0)

lemma measurable_girsanovDriver (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ) (H u : ℝ≥0) :
    Measurable (girsanovDriver W θ H u) :=
  (hWmeas u).add_const _

omit mΩ in
lemma continuous_girsanovDriver (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) (θ : ℝ) (H : ℝ≥0)
    (ω : Ω) : Continuous fun u ↦ girsanovDriver W θ H u ω :=
  (hWcont ω).add (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min
    continuous_const)))

/-- The driver and `W` generate the same filtration: it is a deterministic shift at each time. -/
lemma natFiltration_girsanovDriver (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ) (H : ℝ≥0) :
    natFiltration (measurable_girsanovDriver hWmeas θ H) = natFiltration hWmeas := by
  refine le_antisymm (fun t ↦ ?_) fun t ↦ ?_
  · refine iSup₂_le fun j hj ↦ Measurable.comap_le ?_
    exact ((stronglyAdapted_natFiltration hWmeas j).mono
      ((natFiltration hWmeas).mono hj)).measurable.add_const _
  · refine iSup₂_le fun j hj ↦ Measurable.comap_le ?_
    have := ((stronglyAdapted_natFiltration (measurable_girsanovDriver hWmeas θ H) j).mono
      ((natFiltration (measurable_girsanovDriver hWmeas θ H)).mono hj)).measurable.sub_const
      (θ * (min j H : ℝ≥0))
    simpa [girsanovDriver] using this

variable (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

/-- `B^θ` is, at every date, the driver: for `u ≤ H` by `constBtheta_drift_ae`, and past `H` the
drift of `B^θ` is frozen (`driftContinuousMod_of_ge`) at its value at `H`. -/
lemma constBtheta_ae_eq_girsanovDriver (θ : ℝ) (H u : ℝ≥0) :
    constBtheta (μ := μ) hWmeas θ H u =ᵐ[μ] girsanovDriver W θ H u := by
  rcases le_total u H with huH | hHu
  · filter_upwards [constBtheta_drift_ae (μ := μ) hWmeas θ H huH] with ω hω
    rw [hω, girsanovDriver, min_eq_left huH]
  · filter_upwards [constBtheta_drift_ae (μ := μ) hWmeas θ H le_rfl] with ω hω
    have hfrozen := driftContinuousMod_of_ge H hWmeas
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
        (fun _ _ ↦ le_rfl)) hHu ω
    simp only [constBtheta, BthetaPred] at hω ⊢
    rw [hfrozen, girsanovDriver, min_eq_right hHu]
    linarith

include hW in
/-- **The driver is a pre-Brownian motion under the Girsanov measure.** -/
theorem isPreBrownianReal_girsanovDriver (θ : ℝ) (H : ℝ≥0) :
    IsPreBrownianReal (girsanovDriver W θ H) (constGirsanovMeasure hW hWmeas θ H) :=
  (isPreBrownianReal_constBtheta hW hWmeas θ H).congr fun u ↦
    (withDensity_absolutelyContinuous _ _).ae_le
      (constBtheta_ae_eq_girsanovDriver (μ := μ) hWmeas θ H u)

/-- The Doléans density `Z_H(θ)` of the constant integrand `θ` at the horizon `H` (`ZTpred` for
`θ`), the density of the Girsanov measure `constGirsanovMeasure`. -/
noncomputable abbrev ZTconst (θ : ℝ) (H : ℝ≥0) : Ω → ℝ :=
  ZTpred hW H hWmeas (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl)

variable {S_0 m r σ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- On `[0, H]` the deflated asset is `S₀ exp(σ W*_u − σ²u/2)`, the discounted geometric Brownian
motion of the driver: the drift `m − r` is `σθ`. -/
lemma deflated_market_eq_girsanovDriver (hσ : σ ≠ 0) {H u : ℝ≥0} (hu : u ≤ H) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).deflated () u ω
      = S_0 * Real.exp (-(σ ^ 2 / 2) * u + σ * girsanovDriver W ((m - r) / σ) H u ω) := by
  rw [deflated_market, girsanovDriver, min_eq_left hu]
  congr 2
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- Up to the Girsanov horizon, the physical stock agrees pointwise with the
risk-neutral stock driven by the shifted Brownian motion. -/
theorem market_asset_eq_girsanovDriver (hσ : σ ≠ 0) {H t : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).asset () t ω =
      pathAssets S_0 r σ (girsanovDriver W ((m - r) / σ) H) () t ω := by
  simp only [market, pathAssets, girsanovDriver, min_eq_left ht]
  congr 2
  field_simp [hσ]
  ring

/-! ### The Wald form of the Girsanov density -/

section Wald

open ItoIntegralCLM in
/-- The sliced integral of the squared constant integrand is `c²H`, on almost every path. -/
lemma ae_integral_sq_processToLpPredictable_const (c : ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∫ s in Set.Ioc (0 : ℝ≥0) H,
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas c)
        (fun _ _ ↦ le_rfl) (s, ω)) ^ 2 ∂ItoIntegralL2.timeMeasure = c ^ 2 * H := by
  filter_upwards [processToLpPredictable_ae_slice (μ := μ) H hWmeas
    (isStronglyPredictable_const hWmeas c) (fun _ _ ↦ le_rfl)] with ω h
  have h3 : ∀ᵐ s ∂(ItoIntegralL2.timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) H)),
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas c)
        (fun _ _ ↦ le_rfl) (s, ω)) ^ 2 = c ^ 2 := h.mono fun s hs ↦ by rw [hs]
  rw [integral_congr_ae h3, setIntegral_const, smul_eq_mul, measureReal_def,
    ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal (by simp), NNReal.coe_zero, sub_zero]
  ring

include hW in
/-- **The Itô integral of a constant is `θ·(W_H − W_0)`**: the constant integrand `θ` is `θ` times
the constant `1`, whose integral is `W_H` (`itoIntegralCLMT_const_one`). -/
lemma itoIntegralCLM_processToLpPredictable_const_ae (θ : ℝ) (H : ℝ≥0) :
    ⇑(ItoIntegralCLM.itoIntegralCLM hW H hWmeas
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
        (fun _ _ ↦ le_rfl)))
      =ᵐ[μ] fun ω ↦ θ * (W H ω - W 0 ω) := by
  set one := Lp.const 2 (trimMeasureT (μ := μ) H (natFiltration hWmeas)) (1 : ℝ) with hone
  have hθ : processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
      (fun _ _ ↦ le_rfl) = θ • one := by
    refine Lp.ext ?_
    filter_upwards [processToLpPredictable_coeFn (μ := μ) H hWmeas
        (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl), Lp.coeFn_smul θ one,
      Lp.coeFn_const 2 (trimMeasureT (μ := μ) H (natFiltration hWmeas)) (1 : ℝ)] with z h1 h2 h3
    rw [h1, h2, Pi.smul_apply, hone, h3]
    simp [Function.uncurry]
  have h1 : W H =ᵐ[μ] ItoIntegralCLM.itoIntegralCLM hW H hWmeas one :=
    itoIntegralCLMT_const_one (hW.isFilteredPreBrownian hWmeas) H
  rw [hθ, map_smul]
  filter_upwards [h1, Lp.coeFn_smul θ (ItoIntegralCLM.itoIntegralCLM hW H hWmeas one),
    hW.eval_zero_ae_eq_zero] with ω h1 h2 h0
  simp only [h2, Pi.smul_apply, ← h1, h0, sub_zero, smul_eq_mul]

include hW in
/-- **The constant Doléans density is the Wald density.** `Z_H(θ) = exp(−θW_H − ½θ²H)` almost
surely: the Itô integral of a constant is `θW_H` and its bracket is `θ²H`. -/
lemma ae_ZTconst_eq_wald (θ : ℝ) (H : ℝ≥0) :
    ZTconst hW hWmeas θ H =ᵐ[μ] fun ω ↦ Real.exp (-θ * W H ω - θ ^ 2 * (H : ℝ) / 2) := by
  filter_upwards [itoIntegralCLM_processToLpPredictable_const_ae hW hWmeas θ H,
    ae_integral_sq_processToLpPredictable_const (μ := μ) hWmeas θ H,
    hW.eval_zero_ae_eq_zero] with ω h1 h2 h0
  simp only [ZTconst, ZTpred, contDoleansExp, itoIntPred]
  rw [h1, h2, h0]
  congr 1
  ring

include hW in
/-- **One constant-`θ` Girsanov measure.** `constGirsanovMeasure` is `μ.withDensity` of the Wald
density `exp(−θW_H − ½θ²H)`, the measure of `Btheta_isBrownianOn`. -/
lemma constGirsanovMeasure_eq_withDensity_wald (θ : ℝ) (H : ℝ≥0) :
    constGirsanovMeasure hW hWmeas θ H
      = μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-θ * W H ω - θ ^ 2 * (H : ℝ) / 2)) :=
  withDensity_congr_ae ((ae_ZTconst_eq_wald hW hWmeas θ H).mono fun _ h ↦ congrArg ENNReal.ofReal h)

end Wald

end MathFinLib.Contracts.BlackScholes
