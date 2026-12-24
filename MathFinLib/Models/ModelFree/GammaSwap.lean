/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Models.ModelFree.CarrMadanMarket
public import MathFinLib.Probability.Brownian.SDE.ItoExpectation

/-!
# Gamma swap replication and fair strike

A **gamma swap** is a variance swap whose floating leg weights the squared return by the
price level: with notional `N` it pays `N·(T⁻¹∫₀ᵀ σ_t²·(S_t/S₀) dt − K_Γ)` (Jacquier–Slaoui,
§2). Its static replication runs through the payoff
`φ(x) = x·log(x/κ) − x + κ`, whose convexity is `φ″(K) = 1/K`: where the log payoff's
Carr–Madan weight is `−1/K²` (the variance swap's strip), the gamma swap's is `1/K`.
The option-strip replication of a general payoff is Carr–Madan (1998); the log payoff's `−1/K²`
strip is the variance swap of Demeterfi–Derman–Kamal–Zou (1999), cited here only for contrast.

We prove the replication and the fair-strike normalization of the strip in the market form of
`Market.IsPricingMeasure.integral_eq_carrMadan` (compact strike range, unit numéraire).
The payoff `φ` vanishes with its first derivative at the reference level `κ`, so its
spanning identity has no cash or forward leg at all:

* `gammaSwapPayoff_eq_strip`: pathwise, `φ(S)` *is* the `1/K` strip — puts on `[L, κ]`
  plus calls on `[κ, U]`, each weighted by `1/K`.
* `Market.IsPricingMeasure.integral_eq_gammaSwap`: under a pricing measure, the expected
  payoff `𝔼_Q[φ(S_T)]` is the market price of that `1/K` strip.
* `Market.gammaSwapFairStrike`: the fair strike `K_Γ` as twice the strip's market price
  per `κ·T` — Jacquier–Slaoui's `K_Γ = (2e^{2rT}/(T S₀))[∫ P/K + ∫ C/K]` at the zero-rate,
  numéraire-discounted instance where the factor collapses to `2` (reference level `κ`
  in the `S₀` slot, compact range).
* `Market.IsPricingMeasure.gammaSwapFairStrike_eq_integral`: the normalized strip equals
  twice the expected replication payoff per `κ·T`, `2𝔼_Q[φ(S_T)]/(κT)`. For a driftless Itô forward
  staying in the band, `gammaSwapFairStrike_eq_weightedVariance` gives the expected floating leg by
  Itô's formula for `φ(S)`, whose drift is half the floating leg.

The mark-to-market formula, the Greeks and the dynamic dispersion decomposition of the
source's §5 need the forward dynamics of `S` and a multi-asset index; they are not treated
here, and neither is the static dispersion decomposition of the source's §3.1. The
strike range is bounded and `S_T` is assumed to stay in it; the unbounded strip is not
assembled.

## Main definitions

* `gammaSwapPayoff κ x`: the replication payoff `x·log(x/κ) − x + κ`; it is the payoff
  meant by the strip identity at `x > 0` with `κ > 0` (outside that quadrant the value
  carries no financial meaning).
* `Market.gammaSwapFairStrike M T Q κ L U`: twice the market price of the `1/K` strip
  per `κ·T`; under a pricing measure with the unit numéraire and `S_T ∈ [L, U]` a.s., and
  `0 < κ`, `0 < T`, `0 < L ≤ κ ≤ U`, it equals `2𝔼_Q[φ(S_T)]/(κT)`; the Itô theorem below
  identifies this value with the floating leg of the bounded forward. The division is junk at
  `κ = 0` or `T = 0`; at `κ < 0` with a range crossing `K = 0` the totalized value is junk
  (the `1/K` weight diverges there); otherwise, or outside the ordering, it is well defined
  but is not a fair strike.

## Main results

* `gammaSwapPayoff_eq_strip`: the payoff equals the `1/K`-weighted strip, pathwise on
  the strike range.
* `Market.IsPricingMeasure.integral_eq_gammaSwap`: the expected payoff is the market
  price of the `1/K` strip.
* `Market.IsPricingMeasure.gammaSwapFairStrike_eq_integral`: the normalized strip equals
  twice the expected payoff per `κ·T`.
* `Market.IsPricingMeasure.gammaSwapFairStrike_eq_weightedVariance` prices the floating leg
  of a driftless Itô forward in the strike band. The volatility may be unbounded.

## References

* [Jacquier and Slaoui, *Variance dispersion and correlation swaps*][JacquierSlaoui], §2
* [Carr and Madan, *Towards a theory of volatility trading*, in *Volatility* (1998)][CarrMadan1998]
* [Demeterfi, Derman, Kamal and Zou, *More than you ever wanted to know about volatility
  swaps* (1999)][DemeterfiDermanKamalZou1999], the variance-swap strip, for contrast

## Tags

gamma swap, variance swap, static replication, strip of options, Carr–Madan formula,
fair strike, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set MathFinLib.Contracts

/-- The gamma swap's replication payoff: `x·log(x/κ) − x + κ` (Jacquier–Slaoui, §2, the
function `φ = e^{−rT}f` with `f(F_t) = e^{rt}(F_t log(F_t/F₀) − F_t + F₀)`). Its convexity
is `x ↦ x⁻¹`, the `1/K` weight of the gamma swap's strip, and it vanishes with its first
derivative at `κ` — so its spanning identity has no cash or forward leg. The payoff and
the convexity are meant at `x > 0` with `κ > 0`; outside that quadrant the value carries
no financial meaning (at `κ = 0` the division totalizes and the value reads `−x`). -/
noncomputable def gammaSwapPayoff (κ x : ℝ) : ℝ := x * Real.log (x / κ) - x + κ

/-- The first two derivatives of the replication payoff: `φ′(x) = log(x/κ)` (whose value
at `κ` is `0`) and `φ″(x) = x⁻¹`, the `1/K` weight of the gamma swap's strip. -/
private theorem gammaSwapPayoff_derivs {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    HasDerivAt (gammaSwapPayoff κ) (Real.log (x / κ)) x
      ∧ HasDerivAt (fun y : ℝ ↦ Real.log (y / κ)) x⁻¹ x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / κ) (1 / κ) x := (hasDerivAt_id' x).div_const κ
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y / κ)) x⁻¹ x := by
    have h : HasDerivAt (Real.log ∘ fun y : ℝ ↦ y / κ) ((x / κ)⁻¹ * (1 / κ)) x :=
      (Real.hasDerivAt_log (show x / κ ≠ 0 by positivity)).comp x hdiv
    convert h using 1
    · simp [Function.comp_def]
    · field_simp
  refine ⟨?_, hlog⟩
  have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.log (y / κ))
      (Real.log (x / κ) + x * x⁻¹) x := by
    convert (hasDerivAt_id' x).mul hlog using 1
    · simp
  convert ((h1.sub (hasDerivAt_id' x)).add_const κ) using 1
  · rfl
  · simp [mul_inv_cancel₀ hx.ne']

/-- The curvature of the replication payoff is `1/x`. -/
private theorem deriv_deriv_gammaSwapPayoff {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    deriv (deriv (gammaSwapPayoff κ)) x = x⁻¹ := by
  have h : deriv (gammaSwapPayoff κ) =ᶠ[nhds x] fun y ↦ Real.log (y / κ) := by
    filter_upwards [lt_mem_nhds hx] with y hy using (gammaSwapPayoff_derivs hκ hy).1.deriv
  exact h.deriv_eq.trans (gammaSwapPayoff_derivs hκ hx).2.deriv

/-- **Gamma swap replication (pathwise).** On a positive strike range `0 < L ≤ κ ≤ U`, the
replication payoff is exactly its `1/K` strip — the payoff *is* the static book of puts on
`[L, κ]` and calls on `[κ, U]`, each weighted by `1/K`:

  `S·log(S/κ) − S + κ = ∫_L^κ K⁻¹·(K − S)⁺ dK + ∫_κ^U K⁻¹·(S − K)⁺ dK`.

Specialises `carrMadan_spanning` to the payoff; the cash and forward
legs vanish because `φ(κ) = φ′(κ) = 0`. -/
theorem gammaSwapPayoff_eq_strip {L U κ S : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U)
    (hS : S ∈ Set.Icc L U) :
    gammaSwapPayoff κ S
      = (∫ K in L..κ, K⁻¹ * max (K - S) 0) + (∫ K in κ..U, K⁻¹ * max (S - K) 0) := by
  have hpos : ∀ t ∈ Set.Icc L U, 0 < t := fun t ht ↦ lt_of_lt_of_le hL ht.1
  have hκpos : 0 < κ := hpos κ ⟨hLκ, hκU⟩
  have hκ : κ ≠ 0 := hκpos.ne'
  have h := carrMadan_spanning (f := gammaSwapPayoff κ) (f' := fun t ↦ Real.log (t / κ))
    (f'' := fun K ↦ K⁻¹) hLκ hκU hS
    (fun t ht ↦ (gammaSwapPayoff_derivs hκpos (hpos t ht)).1)
    (fun t ht ↦ (gammaSwapPayoff_derivs hκpos (hpos t ht)).2)
    (continuousOn_id.inv₀ fun K hK ↦ (hpos K hK).ne')
  have hzero : gammaSwapPayoff κ κ = 0 := by simp [gammaSwapPayoff, div_self hκ]
  have hlogzero : Real.log (κ / κ) = 0 := by rw [div_self hκ, Real.log_one]
  rw [hzero, hlogzero, zero_mul, add_zero, zero_add] at h
  exact h

end MathFinLib

namespace MathFinLib.Market

open MeasureTheory Set MathFinLib.Contracts
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Gamma swap replication in a market.** In a market with unit numéraire, let `Q` be a
pricing measure up to `T` under which `S_T ∈ [L, U]` almost surely, with `0 < L ≤ κ ≤ U`.
The expected replication payoff is the market price of the gamma swap's `1/K` strip:

  `𝔼_Q[φ(S_T)] = ∫_L^κ K⁻¹·P(K) dK + ∫_κ^U K⁻¹·C(K) dK`,

with `P(K)`, `C(K)` the market's prices of the European put and call at strike `K` and
maturity `T`. Instantiates `IsPricingMeasure.integral_eq_carrMadan` at the payoff; its
cash and forward legs vanish since `φ(κ) = φ′(κ) = 0`. -/
theorem IsPricingMeasure.integral_eq_gammaSwap {M : Market Unit Ω} {T : ℝ≥0}
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0)
    {L U κ : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U)
    (hS : ∀ᵐ x ∂Q, M.asset () T x ∈ Icc L U) :
    ∫ x, gammaSwapPayoff κ (M.asset () T x) ∂Q
      = (∫ K in L..κ, K⁻¹ * M.price Q (europeanPut K T))
        + ∫ K in κ..U, K⁻¹ * M.price Q (europeanCall K T) := by
  have hpos : ∀ t ∈ Icc L U, 0 < t := fun t ht ↦ lt_of_lt_of_le hL ht.1
  have hκpos : 0 < κ := hpos κ ⟨hLκ, hκU⟩
  have hκ : κ ≠ 0 := hκpos.ne'
  have h := hQ.integral_eq_carrMadan hN hLκ hκU hS
    (fun t ht ↦ (gammaSwapPayoff_derivs hκpos (hpos t ht)).1)
    (fun t ht ↦ (gammaSwapPayoff_derivs hκpos (hpos t ht)).2)
    (continuousOn_id.inv₀ fun K hK ↦ (hpos K hK).ne')
  have hzero : gammaSwapPayoff κ κ = 0 := by simp [gammaSwapPayoff, div_self hκ]
  have hlogzero : Real.log (κ / κ) = 0 := by rw [div_self hκ, Real.log_one]
  rw [hzero, hlogzero, zero_mul, add_zero, zero_add] at h
  exact h

/-- The gamma swap's fair strike: twice the market price of its `1/K` strip per `κ·T`,
with `P(K)` and `C(K)` the market's prices of the European put and call at strike `K` and
maturity `T`. This is Jacquier–Slaoui's `K_Γ^{0,T} = (2e^{2rT}/(T S₀))[∫₀^{F₀} P/K dK
+ ∫_{F₀}^∞ C/K dK]` at the substitutions the numéraire convention makes (`r = 0`, so the
factor is `2`; the reference level `κ` in the `S₀` slot, at the at-the-money forward
`κ = F₀`); the unbounded strip of the source is cut to the compact range. Under a pricing
measure of the market with the unit numéraire and `S_T ∈ [L, U]` almost surely, and with
`0 < κ`, `0 < T` and `0 < L ≤ κ ≤ U`, the value equals `2𝔼_Q[φ(S_T)]/(κT)`
(`gammaSwapFairStrike_eq_integral`); the Itô theorem below equates this with the expected
annualized weighted variance for a driftless forward confined to the band. The division is junk
at `κ = 0` or `T = 0`; at
`κ < 0` with a strike range crossing `K = 0` the strip's `1/K` weight diverges there and
the totalized value is junk; otherwise, or outside the ordering, it is well defined but is
not a fair strike. -/
noncomputable def gammaSwapFairStrike (M : Market Unit Ω) (T : ℝ≥0) (Q : Measure Ω)
    (κ L U : ℝ) : ℝ :=
  2 / (κ * (T : ℝ)) *
    ((∫ K in L..κ, K⁻¹ * M.price Q (europeanPut K T))
      + ∫ K in κ..U, K⁻¹ * M.price Q (europeanCall K T))

/-- **Fair strike equals the expected replication payoff.** Under the hypotheses of
`IsPricingMeasure.integral_eq_gammaSwap`, twice the expected replication payoff per `κ·T`
is the fair strike: `K_Γ = 2𝔼_Q[φ(S_T)]/(κT)`. The companion
`gammaSwapFairStrike_eq_weightedVariance` derives the floating-leg identity under its process
hypotheses. The annualized interpretation requires positive maturity. -/
theorem IsPricingMeasure.gammaSwapFairStrike_eq_integral {M : Market Unit Ω} {T : ℝ≥0}
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0)
    {L U κ : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U)
    (hS : ∀ᵐ x ∂Q, M.asset () T x ∈ Icc L U) :
    2 / (κ * (T : ℝ)) * ∫ x, gammaSwapPayoff κ (M.asset () T x) ∂Q
      = M.gammaSwapFairStrike T Q κ L U := by
  rw [gammaSwapFairStrike, hQ.integral_eq_gammaSwap hN hL hLκ hκU hS]

open Filter Topology ProbabilityTheory
open FilteredIto.CommonNoise (IsBrownianFamily)
open ItoIntegralL2 (timeMeasure)

/-- **The gamma swap prices the weighted variance.** Under a pricing measure of a market with the
unit numéraire, let the forward start at `κ`, have the differential `dS = ∑ⱼ δⱼ dBʲ` on `[0, T]` for
Brownian motions with continuous paths, and stay in the strike band `[L, U]`. For `T > 0` the
normalized strip is the expected annualized floating leg `E[∫₀ᵀ (∑ⱼ δⱼ²) / S dt] / (κT)`. Here
`∑ⱼ δⱼ²` is the squared absolute volatility of the forward, so `(∑ⱼ δⱼ²) / S = σ² S` for the relative
volatility `σ`. The coefficients `δⱼ` may be unbounded. -/
theorem IsPricingMeasure.gammaSwapFairStrike_eq_weightedVariance
    {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0)
    {L U κ : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U)
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ Q} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {δ : J → ℝ≥0 → Ω → ℝ} (hS : HasItoDifferential hB T (M.asset ()) (fun _ _ ↦ 0) δ)
    (h0 : M.asset () 0 =ᵐ[Q] fun _ ↦ κ) (hband : ∀ᵐ ω ∂Q, ∀ s ≤ T, M.asset () s ω ∈ Icc L U) :
    M.gammaSwapFairStrike T Q κ L U =
      (∫ ω, ∫ s in Ioc 0 T, (∑ j, δ j s ω ^ 2) / M.asset () s ω ∂timeMeasure ∂Q) / (κ * T) := by
  have hκ : 0 < κ := hL.trans_le hLκ
  have hpos : ∀ᵐ ω ∂Q, ∀ s ≤ T, 0 < M.asset () s ω :=
    hband.mono fun ω h s hs ↦ hL.trans_le (h s hs).1
  -- Itô's formula for the payoff, whose curvature is `1 / S`
  have hφ : ContDiffOn ℝ 2 (gammaSwapPayoff κ) (Ioi 0) :=
    ((contDiffOn_id.mul ((contDiffOn_id.div_const κ).log fun x hx ↦
      (div_pos (mem_Ioi.1 hx) hκ).ne')).sub contDiffOn_id).add contDiffOn_const
  have hY := ((hS.nullAugmentation hBc).comp_scalar hBc le_sup_right isOpen_Ioi hφ hpos).congr
    (b := fun s ω ↦ 1 / 2 * ((∑ j, δ j s ω ^ 2) / M.asset () s ω)) (ae_of_all _ fun _ _ _ ↦ rfl) (by
      filter_upwards [hpos] with ω h
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [deriv_deriv_gammaSwapPayoff hκ (h s hs.2), mul_zero, zero_add, div_eq_inv_mul,
        sq]) fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  have hYm (s : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ gammaSwapPayoff κ (M.asset () s ω)) Q := by
    have h1 := ((M.asset_adapted () s).mono (M.𝓕.le s)).measurable
    unfold gammaSwapPayoff
    exact (by fun_prop : Measurable fun ω ↦
      M.asset () s ω * Real.log (M.asset () s ω / κ) - M.asset () s ω + κ).aestronglyMeasurable
  -- the payoff is bounded on the band, and the drift is not negative, so the mean can be taken
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc L U)
    (hφ.continuousOn.mono fun x hx ↦ hL.trans_le hx.1)
  have hYs : ∫⁻ ω, runningSup (fun s ↦ gammaSwapPayoff κ (M.asset () s ω)) T ∂Q ≠ ⊤ := by
    refine ((lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal C) (hband.mono fun ω h ↦
      runningSup_le fun s hs ↦ ?_)).trans_lt (by simp)).ne
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ (h s hs))
  have hdrift := HasItoDifferential.lintegral_drift_ne_top_of_nonneg (hB := hB) hBc hY hYm hYs <| by
    filter_upwards [hpos] with ω h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg one_half_pos.le
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (h s hs.2).le)
  have hmean := (HasItoDifferential.setIntegral_eq (hB := hB) hBc hY hYm hYs hdrift zero_le le_rfl
    MeasurableSet.univ).2
  have hstart : ∫ ω, gammaSwapPayoff κ (M.asset () 0 ω) ∂Q = 0 := integral_eq_zero_of_ae <| by
    filter_upwards [h0] with ω h
    simp [h, gammaSwapPayoff, hκ.ne']
  simp only [setIntegral_univ, hstart, zero_add, integral_const_mul] at hmean
  rw [← hQ.gammaSwapFairStrike_eq_integral hN hL hLκ hκU (hband.mono fun ω h ↦ h T le_rfl), hmean]
  ring

end MathFinLib.Market
