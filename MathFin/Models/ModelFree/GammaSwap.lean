/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Init
public import MathFin.Models.ModelFree.CarrMadanMarket
public import MathFin.Probability.Brownian.Ito.ItoFormulaAdaptedDriftConstructed
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Support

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
  staying in the band, `gammaSwapFairStrike_eq_weightedVariance` proves equality to the expected floating
  leg by applying the Itô drift identity and Fubini.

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
  identifies this value with the floating leg for a band-confined driftless forward. The division is junk
  at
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
  of a driftless Itô forward with bounded continuous adapted diffusion in the strike band.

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

namespace MathFin

open MeasureTheory Set MathFin.Contracts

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

end MathFin

namespace MathFin.Market

open MeasureTheory Set MathFin.Contracts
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
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) (hN : ∀ t x, M.numeraire t x = 1)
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
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) (hN : ∀ t x, M.numeraire t x = 1)
    {L U κ : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U)
    (hS : ∀ᵐ x ∂Q, M.asset () T x ∈ Icc L U) :
    2 / (κ * (T : ℝ)) * ∫ x, gammaSwapPayoff κ (M.asset () T x) ∂Q
      = M.gammaSwapFairStrike T Q κ L U := by
  rw [gammaSwapFairStrike, hQ.integral_eq_gammaSwap hN hL hLκ hκU hS]

open Filter Topology ItoIntegralL2 ItoFormulaAdapted

/-- A smooth compactly supported test agrees with the replication payoff near every
price in the strike band, including its endpoints. -/
private theorem exists_gammaSwap_test {κ L U : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ∀ x ∈ Icc L U, f =ᶠ[𝓝 x] gammaSwapPayoff κ := by
  let c := (L + U) / 2
  let χ : ContDiffBump c :=
    ⟨c - L / 2, c - L / 4, by dsimp [c]; linarith, by linarith⟩
  refine ⟨fun x ↦ χ x * gammaSwapPayoff κ x, ?_, χ.hasCompactSupport.mul_right, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      have hxpos : 0 < x := by dsimp [χ, c] at hx; linarith [hx.1]
      have hκ : 0 < κ := lt_of_lt_of_le hL hLκ
      exact χ.contDiffAt.mul (((contDiffAt_id.mul
        ((contDiffAt_id.div_const κ).log (div_pos hxpos hκ).ne')).sub contDiffAt_id).add
          contDiffAt_const)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · intro x hx
    have hi : x ∈ Metric.ball c χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [c, χ]
      constructor <;> linarith [hx.1, hx.2]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hi] with y hy
    rw [show χ y = 1 from hy, one_mul]

/-- In a unit-numéraire market the strip pays the annualized floating gamma leg in expectation
for a driftless Itô forward confined to the strike band. Here δ is the absolute diffusion of
the forward, so δ²/S is the spot-weighted instantaneous relative variance. -/
theorem IsPricingMeasure.gammaSwapFairStrike_eq_weightedVariance
    {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : M.IsPricingMeasure T Q) (hN : ∀ t x, M.numeraire t x = 1)
    {L U κ : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U) (hT : 0 < T)
    {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B Q)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω)
    {δ : ℝ≥0 → Ω → ℝ} (ha : ∀ s, StronglyMeasurable[natFiltration hBm s] (δ s))
    (hc : ∀ ω, Continuous fun s ↦ δ s ω) {D : ℝ} (hb : ∀ s ω, |δ s ω| ≤ D)
    (hX : ∀ s ≤ T, M.asset () s =ᵐ[Q]
      adaptedItoProcess T hBm (processToLp (μ := Q) T hBm ha hc hb) κ (fun _ _ ↦ 0) s)
    (hSm : Measurable (Function.uncurry (M.asset ())))
    (hband : ∀ᵐ ω ∂Q, ∀ s ≤ T, M.asset () s ω ∈ Icc L U) :
    M.gammaSwapFairStrike T Q κ L U =
      (∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, (δ s ω) ^ 2 / M.asset () s ω ∂timeMeasure) ∂Q) /
        (κ * (T : ℝ)) := by
  have hS (s) (hs : s ≤ T) := hband.mono (fun ω h ↦ h s hs)
  obtain ⟨f, hf, hfC, he⟩ := exists_gammaSwap_test hL hLκ hκU
  have hκ : 0 < κ := lt_of_lt_of_le hL hLκ
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf'' : Continuous (deriv (deriv f)) := hf'.continuous_deriv (by decide)
  have hg (x) : HasDerivAt f (deriv f x) x := (hf.differentiable (by decide) x).hasDerivAt
  have hg' (x) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (hf'.differentiable (by decide) x).hasDerivAt
  obtain ⟨C₁, h₁⟩ := hfC.deriv.exists_bound_of_continuous hf'.continuous
  obtain ⟨C₂, h₂⟩ := hfC.deriv.deriv.exists_bound_of_continuous hf''
  have hess (x) (hx : x ∈ Icc L U) : deriv (deriv f) x = x⁻¹ := by
    have hd : deriv f =ᶠ[𝓝 x] fun y ↦ Real.log (y / κ) := by
      filter_upwards [(he x hx).eventuallyEq_nhds, lt_mem_nhds (hL.trans_le hx.1)] with y hy hpos
      exact hy.deriv_eq.trans (gammaSwapPayoff_derivs hκ hpos).1.deriv
    exact hd.deriv_eq.trans (gammaSwapPayoff_derivs hκ (hL.trans_le hx.1)).2.deriv
  let X := adaptedItoProcess T hBm (processToLp (μ := Q) T hBm ha hc hb) κ (fun _ _ ↦ 0)
  have hIto := itoDrift_expectation_identity_adaptedItoProcess (T := T) hBm ha hc hb hB hBc
    (β := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ continuous_const) (Db := 0) (by simp) κ hg hg' hf''
    (by simpa only [Real.norm_eq_abs] using h₁) (by simpa only [Real.norm_eq_abs] using h₂)
  have hpay : ∫ ω, gammaSwapPayoff κ (M.asset () T ω) ∂Q = ∫ ω, f (X T ω) ∂Q := by
    apply integral_congr_ae
    filter_upwards [hX T le_rfl, hS T le_rfl] with ω hx hs
    exact (he _ hs).self_of_nhds.symm.trans (congrArg f hx)
  have h0 : f κ = 0 := (he κ ⟨hLκ, hκU⟩).self_of_nhds.trans (by simp [gammaSwapPayoff, hκ.ne'])
  have hcurv (s : ℝ≥0) (hs : s ≤ T) :
      ∫ ω, deriv (deriv f) (X s ω) * (δ s ω * δ s ω) ∂Q =
        ∫ ω, (δ s ω) ^ 2 / M.asset () s ω ∂Q := by
    apply integral_congr_ae
    filter_upwards [hX s hs, hS s hs] with ω hx hr
    rw [← show M.asset () s ω = X s ω from hx, hess _ hr]
    ring
  let w (s : ℝ≥0) (ω : Ω) := (δ s ω) ^ 2 / max L (M.asset () s ω)
  have hmδ := (isStronglyPredictable_of_bdd_adapted_cont hBm ha hc).mono
    (natFiltration hBm).predictable_le_prod
  have hm : Measurable (Function.uncurry w) :=
    (hmδ.measurable.pow_const 2).div (measurable_const.max hSm)
  let ν := timeMeasure.restrict (Ioc (0 : ℝ≥0) T)
  have : IsFiniteMeasure ν := ⟨by simp [ν, timeMeasure_Ioc]⟩
  have hi : Integrable (Function.uncurry w) (ν.prod Q) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (D ^ 2 / L)
    filter_upwards with z
    have hx := hb z.1 z.2
    have hs : (δ z.1 z.2) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hpos := hL.trans_le (le_max_left L (M.asset () z.1 z.2))
    change ‖_ / _‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
    exact div_le_div₀ (sq_nonneg D) hs hL (le_max_left _ _)
  have hFub : (∫ s in Ioc (0 : ℝ≥0) T, (∫ ω, (δ s ω) ^ 2 / M.asset () s ω ∂Q) ∂timeMeasure) =
      ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, (δ s ω) ^ 2 / M.asset () s ω ∂timeMeasure) ∂Q := by
    calc _ = ∫ s, (∫ ω, w s ω ∂Q) ∂ν := by
           apply setIntegral_congr_fun measurableSet_Ioc
           intro s hs
           apply integral_congr_ae
           filter_upwards [hS s hs.2] with ω hω
           simp [w, max_eq_right hω.1]
         _ = ∫ ω, (∫ s, w s ω ∂ν) ∂Q := integral_integral_swap hi
         _ = _ := by
           apply integral_congr_ae
           filter_upwards [hband] with ω hω
           exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
             simp [w, max_eq_right (hω s hs.2).1]
  rw [← hFub]
  rw [← hQ.gammaSwapFairStrike_eq_integral hN hL hLκ hκU (hS T le_rfl), hpay]
  change (∫ ω, f (X T ω) ∂Q) = _ at hIto
  simp only [mul_zero, integral_zero, zero_add, h0] at hIto
  rw [hIto, MeasureTheory.integral_const_mul]
  have hh := setIntegral_congr_fun (μ := timeMeasure) measurableSet_Ioc
    (fun s (hs : s ∈ Ioc (0 : ℝ≥0) T) ↦ hcurv s hs.2)
  change _ * (_ * (∫ s in Ioc (0 : ℝ≥0) T, _ ∂timeMeasure)) = _
  rw [hh]
  field_simp [hκ.ne', (show (0 : ℝ) < T from hT).ne']

end MathFin.Market
