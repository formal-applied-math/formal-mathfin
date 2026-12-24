/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston
public import MathFinLib.Models.Rates.AffineTermStructurePDE
public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Models.BlackScholes.Market

/-!
# The Heston transform at vanishing vol-of-vol

The Riccati closed forms of `Models/StochVol/Heston.lean` (`hestonBv`, `hestonA`) carry the
vol-of-vol `ξ` in two places that break at `ξ = 0`: the prefactor `2κθ/ξ²` of the `A`-flow,
multiplying the bracket `((γ + κ − ρξu)/2)τ − log(D(τ)/(2γ))` whose two terms each tend to
`κτ`. Each piece alone diverges like `κ²θτ/ξ²`; their difference is `O(ξ²)`. This is the
cancellation that a small-`σ` Taylor branch (as in QuantLib's `AnalyticHestonEngine::chF`)
handles. This file proves the limit such a branch must reach, at the level of the Riccati
closed forms.

At `ξ = 0` the variance follows the deterministic ODE `dv = κ(θ − v)dt`, whose solution is
`vasicekDeterministic v₀ θ κ` (`Models/Rates/Vasicek`), and the transform tends to the
Black–Scholes real moment with total variance
`W = ∫₀^τ v(s) ds = v₀B(τ) + θ(τ − B(τ))`, `B(τ) = (1 − e^{−κτ})/κ` — `vasicekIntegratedMean`
and `vasicekBondB` from `Models/Rates/VasicekBondPrice` (with `hasDerivAt_vasicekBondB` from
`Models/Rates/AffineTermStructurePDE`), reused here as plain closed forms. That `W` is the integral
of the deterministic variance path is `HullWhite.integratedMean_const` with
`HullWhite.deterministic_const` (`Models/Rates/HullWhiteCalibration`); it is not re-proved here, and
the theorems below state the limit with `W := vasicekIntegratedMean v θ κ τ`.

The `A`-limit is proved without expanding the cancellation: for `ξ ≠ 0`,
`â(τ) = ∫₀^τ (ru + κθ·b̂(s)) ds` (FTC on `hasDerivAt_hestonA`); `b̂` is jointly continuous in
`(ξ, s)` across `ξ = 0` once `κ > 0`, so the parametric integral is continuous in `ξ`.

Results (`κ > 0`, `0 < u < 1`; limits are `ξ → 0`, `ξ ≠ 0`):

* `tendsto_hestonBv_smallVolOfVol`: `b̂(τ) → ((u² − u)/2)·B(τ)` (here a genuine
  continuity statement, `hestonBv_zero_volOfVol`).
* `hestonA_zero_volOfVol`: Lean's own value at `ξ = 0` is `ruτ` (`2κθ/0 = 0`) — **not** the
  limit; the closed form is discontinuous there, the formal shape of the missing branch.
* `tendsto_hestonA_smallVolOfVol`: `â(τ) → ruτ + θ·((u² − u)/2)·(τ − B(τ))`.
* `tendsto_hestonProfile_smallVolOfVol_blackScholes`: the transform profile tends to
  `mgf id (gaussianReal (x + r(T − t) − W/2) W) u`, the lognormal log-spot moment.

**Scope.** This is the real-moment transform `u ∈ (0, 1)` at the Riccati level, as in
`Heston.lean`. Not covered: the characteristic function at complex argument `iu` (QuantLib's
`chF`), the Fourier-inversion price, and the identification of the profile with
`E[e^{u log S_T}]` for a Heston process (`Heston.lean` does not prove it either). The
algebra is the same under `u ↦ iz`: QuantLib's `D = √((κ − iρσz)² + (z² + iz)σ²)` is
`hestonGamma` at `u = iz`.

## Main results

* `continuous_hestonBv_volOfVol`: for `κ > 0` and `0 < u < 1`, `(ξ, τ) ↦ hestonBv κ ξ ρ u τ` is
  jointly continuous, across `ξ = 0`.
* `hestonBv_zero_volOfVol`, `tendsto_hestonBv_smallVolOfVol`: at `ξ = 0` the flow is
  `((u² − u)/2) · B(τ)`, `B(τ) = (1 − e^{−κτ})/κ`, and `b̂ → ` that value as `ξ → 0`.
* `hestonA_zero_volOfVol`: Lean's value of `hestonA` at `ξ = 0` is `r u τ`; this is not the
  limit as `ξ → 0`.
* `hestonA_eq_integral`: for `ξ ≠ 0`, `â(τ) = ∫₀^τ (r u + κθ b̂(s)) ds`.
* `tendsto_hestonA_smallVolOfVol`: as `ξ → 0` with `ξ ≠ 0`,
  `â(τ) → r u τ + θ ((u² − u)/2) (τ − B(τ))`.
* `tendsto_hestonProfile_smallVolOfVol`: as `ξ → 0` with `ξ ≠ 0`, the Heston profile tends to
  `exp(u x + r u (T − t) + ((u² − u)/2) W)`, with `W` the integrated Vasicek mean.
* `tendsto_hestonProfile_smallVolOfVol_blackScholes`: for `v, θ ≥ 0` and `t ≤ T`, the profile
  tends to `mgf id (gaussianReal (x + r(T − t) − W/2) W) u`, the lognormal log-spot moment.
  This is a limit of the Riccati-level profile, not of a Heston process.
* `hestonTransform_terminal_eq_mgf_dirac`: at maturity, for every vol-of-vol with `γ ≠ 0`, the
  transform is the moment of the point mass at the log-spot, the zero-variance member of that
  family.
* `integral_bsTerminal_rpow`, `tendsto_hestonTransform_smallVolOfVol_bsMoment`: under `BSCallHyp`,
  `E_Q[S_T ^ u]` is the Black–Scholes moment, and at `v = θ = σ²` the Heston transform tends to it
  as `ξ → 0`.
* `tendsto_hestonTransform_smallVolOfVol_marketPrice`: in the Black–Scholes market, under the
  Girsanov pricing measure, the discounted Heston transform tends to the price of the claim paying
  `S_T ^ u`.

## References

* [Heston, *A closed-form solution for options with stochastic volatility with applications to bond
  and currency options*][Heston1993]
* [The QuantLib contributors, *QuantLib*][QuantLib], AnalyticHestonEngine::chF

## Tags

Heston model, vanishing vol-of-vol, stochastic volatility, Riccati equation, Black–Scholes limit,
MSC 91G20, MSC 60J60, JEL G13
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib.Heston

/-- At zero vol-of-vol the Heston root is the mean-reversion speed: `γ = √(κ²) = κ`. -/
theorem hestonGamma_zero_volOfVol {κ : ℝ} (hκ : 0 < κ) (ρ u : ℝ) :
    hestonGamma κ 0 ρ u = κ := by
  simp only [hestonGamma, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq hκ.le

/-- The shared Möbius denominator is positive for **every** vol-of-vol `ξ`, the degenerate
`ξ = 0` included, once `κ > 0`: at `ξ = 0` it is `2κe^{κτ}`, and for `ξ ≠ 0` this is
`hestonBvDenom_pos`. -/
theorem hestonBvDenom_pos_of_kappa_pos {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u) (hu2 : u < 1)
    (ξ ρ τ : ℝ) : 0 < hestonBvDenom κ ξ ρ u τ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [hestonBvDenom, hestonGamma_zero_volOfVol hκ]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, sub_self]
    have := Real.exp_pos (κ * τ)
    positivity
  · exact hestonBvDenom_pos κ ξ ρ u τ hξ hu1 hu2

/-- **The `Bv`-flow is jointly continuous in (vol-of-vol, maturity)**, across `ξ = 0`:
square root, exponential and a quotient whose denominator never vanishes. -/
theorem continuous_hestonBv_volOfVol {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u) (hu2 : u < 1)
    (ρ : ℝ) : Continuous (fun p : ℝ × ℝ => hestonBv κ p.1 ρ u p.2) := by
  simp only [hestonBv]
  refine Continuous.div ?_ ?_ fun p => (hestonBvDenom_pos_of_kappa_pos hκ hu1 hu2 p.1 ρ p.2).ne'
  · simp only [hestonGamma]
    fun_prop
  · simp only [hestonBvDenom, hestonGamma]
    fun_prop

/-- The `Bv`-flow at zero vol-of-vol: `b̂(τ) = ((u² − u)/2)·B(τ)` with
`B(τ) = (1 − e^{−κτ})/κ` (`vasicekBondB`). -/
theorem hestonBv_zero_volOfVol {κ : ℝ} (hκ : 0 < κ) (ρ u τ : ℝ) :
    hestonBv κ 0 ρ u τ = (u ^ 2 - u) / 2 * vasicekBondB κ τ := by
  rw [hestonBv, hestonBvDenom, hestonGamma_zero_volOfVol hκ, vasicekBondB, Real.exp_neg]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, sub_self]
  have he : Real.exp (κ * τ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-- **Small vol-of-vol limit of the `Bv`-flow**: `b̂ → ((u² − u)/2)·(1 − e^{−κτ})/κ` as
`ξ → 0`. No catastrophic cancellation here — `b̂` is continuous in `ξ` at `0`. -/
theorem tendsto_hestonBv_smallVolOfVol {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u) (hu2 : u < 1)
    (ρ τ : ℝ) :
    Tendsto (fun ξ => hestonBv κ ξ ρ u τ) (𝓝 0) (𝓝 ((u ^ 2 - u) / 2 * vasicekBondB κ τ)) := by
  rw [← hestonBv_zero_volOfVol hκ ρ u τ]
  exact ((continuous_hestonBv_volOfVol hκ hu1 hu2 ρ).comp
    (Continuous.prodMk_left τ)).tendsto 0

/-! ### The `A`-flow: the `κθ/ξ²` prefactor and the integral route around it -/

/-- **Lean's literal value of the `A`-flow at `ξ = 0` drops the `κθ` term**: the prefactor
`2κθ/ξ²` is `2κθ/0 = 0` under Lean's division convention, leaving only `ruτ`. This is *not*
the `ξ → 0` limit (`tendsto_hestonA_smallVolOfVol`): the closed form `hestonA` is
discontinuous at `ξ = 0`, which is the formal shape of the missing small-`ξ` branch. -/
theorem hestonA_zero_volOfVol (r κ θ ρ u τ : ℝ) : hestonA r κ θ 0 ρ u τ = r * u * τ := by
  simp [hestonA]

/-- **The `A`-flow as an integral of the `Bv`-flow** (`ξ ≠ 0`):
`â(τ) = ∫₀^τ (ru + κθ·b̂(s)) ds` — the fundamental theorem of calculus on
`hasDerivAt_hestonA` with `â(0) = 0`. This form carries no `1/ξ²` and is the route to the
`ξ → 0` limit. -/
theorem hestonA_eq_integral {κ ξ u : ℝ} (r θ ρ : ℝ) (hξ : ξ ≠ 0) (hu1 : 0 < u) (hu2 : u < 1)
    (τ : ℝ) :
    hestonA r κ θ ξ ρ u τ = ∫ s in (0 : ℝ)..τ, (r * u + κ * θ * hestonBv κ ξ ρ u s) := by
  have hcont : Continuous (fun s => r * u + κ * θ * hestonBv κ ξ ρ u s) :=
    continuous_const.add (continuous_const.mul (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_hestonBv κ ξ ρ u s hξ hu1 hu2).continuousAt))
  have hγ : hestonGamma κ ξ ρ u ≠ 0 := by
    have h := hestonBvDenom_pos κ ξ ρ u 0 hξ hu1 hu2
    simp only [hestonBvDenom, mul_zero, Real.exp_zero, mul_one] at h
    intro h0
    rw [h0] at h
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_hestonA r κ θ ξ ρ u s hξ hu1 hu2) (hcont.intervalIntegrable _ _),
    hestonA_at_zero r κ θ ξ ρ u hγ, sub_zero]

/-- The integral of the limiting `A`-integrand, in closed form:
`∫₀^τ (ru + κθ·((u² − u)/2)·B(s)) ds = ruτ + θ·((u² − u)/2)·(τ − B(τ))`
(using `κ·B(s) = 1 − e^{−κs}` and `∫₀^τ e^{−κs} ds = B(τ)`). -/
theorem integral_hestonA_integrand_zero_volOfVol {κ : ℝ} (hκ : κ ≠ 0) (r θ u τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, (r * u + κ * θ * ((u ^ 2 - u) / 2 * vasicekBondB κ s))
      = r * u * τ + θ * ((u ^ 2 - u) / 2) * (τ - vasicekBondB κ τ) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun s => r * u * s + θ * ((u ^ 2 - u) / 2) * (s - vasicekBondB κ s))
        (r * u + κ * θ * ((u ^ 2 - u) / 2 * vasicekBondB κ s)) s := by
    intro s _
    have h : HasDerivAt (fun s => r * u * s + θ * ((u ^ 2 - u) / 2) * (s - vasicekBondB κ s))
        (r * u * 1 + θ * ((u ^ 2 - u) / 2) * (1 - (1 - κ * vasicekBondB κ s))) s :=
      ((hasDerivAt_id' s).const_mul (r * u)).fun_add
        (((hasDerivAt_id' s).fun_sub (hasDerivAt_vasicekBondB hκ s)).const_mul
          (θ * ((u ^ 2 - u) / 2)))
    convert h using 1
    ring
  have hcont : Continuous (fun s => r * u + κ * θ * ((u ^ 2 - u) / 2 * vasicekBondB κ s)) := by
    simp only [vasicekBondB]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp [vasicekBondB]

/-- **Small vol-of-vol limit of the `A`-flow** (the derived-limit core). As `ξ → 0`
(`ξ ≠ 0`),

`â(τ) → ruτ + θ·((u² − u)/2)·(τ − (1 − e^{−κτ})/κ)`.

In the closed form `hestonA` the bracket `((γ + κ − ρξu)/2)τ − log(D(τ)/(2γ))` is a
difference of two terms that each tend to `κτ`, multiplied by `2κθ/ξ²` — each piece
alone diverges like `κ²θτ/ξ²`. The proof never touches that cancellation: it rewrites
`â` as `∫₀^τ (ru + κθ·b̂)` (`hestonA_eq_integral`) and passes the limit through the
integral by joint continuity of `b̂` (`continuous_hestonBv_volOfVol`). -/
theorem tendsto_hestonA_smallVolOfVol {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u) (hu2 : u < 1)
    (r θ ρ τ : ℝ) :
    Tendsto (fun ξ => hestonA r κ θ ξ ρ u τ) (𝓝[≠] 0)
      (𝓝 (r * u * τ + θ * ((u ^ 2 - u) / 2) * (τ - vasicekBondB κ τ))) := by
  set F : ℝ → ℝ := fun ξ => ∫ s in (0 : ℝ)..τ, (r * u + κ * θ * hestonBv κ ξ ρ u s) with hFdef
  have hF : Continuous F := by
    have hc : Continuous (fun p : ℝ × ℝ => r * u + κ * θ * hestonBv κ p.1 ρ u p.2) :=
      continuous_const.add (continuous_const.mul (continuous_hestonBv_volOfVol hκ hu1 hu2 ρ))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ξ s => r * u + κ * θ * hestonBv κ ξ ρ u s) hc 0 τ
  have hF0 : F 0 = r * u * τ + θ * ((u ^ 2 - u) / 2) * (τ - vasicekBondB κ τ) := by
    simp only [hFdef, hestonBv_zero_volOfVol hκ]
    exact integral_hestonA_integrand_zero_volOfVol hκ.ne' r θ u τ
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) := (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hF0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact (hestonA_eq_integral r θ ρ hξ hu1 hu2 τ).symm

/-! ### The transform limit and the Black–Scholes identification -/

/-- **Small vol-of-vol limit of the Heston transform profile.** As `ξ → 0` (`ξ ≠ 0`),

`Φ_ξ(t, x, v) = e^{â(T−t) + u·x + b̂(T−t)·v} → exp(ux + ru(T − t) + ((u² − u)/2)·W)`,

`W = vasicekIntegratedMean v θ κ (T − t) = ∫₀^{T−t} (θ + (v − θ)e^{−κs}) ds` — the integrated
deterministic variance (`HullWhite.integratedMean_const`, `HullWhite.deterministic_const`). -/
theorem tendsto_hestonProfile_smallVolOfVol {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u) (hu2 : u < 1)
    (r θ ρ T t x v : ℝ) :
    Tendsto (fun ξ => hestonTransform r κ θ ξ ρ u T t x v) (𝓝[≠] 0)
      (𝓝 (Real.exp (u * x + r * u * (T - t)
        + (u ^ 2 - u) / 2 * vasicekIntegratedMean v θ κ (T - t)))) := by
  have hA := tendsto_hestonA_smallVolOfVol hκ hu1 hu2 r θ ρ (T - t)
  have hB := (tendsto_hestonBv_smallVolOfVol hκ hu1 hu2 ρ (T - t)).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [hestonTransform, hestonProfile]
  refine (Real.continuous_exp.tendsto _).comp ?_
  convert (hA.add_const (u * x)).add (hB.mul_const v) using 2
  rw [vasicekIntegratedMean]
  ring

/-- The Black–Scholes (lognormal) real moment: if `log S_T ~ N(x + rτ − W/2, W)` then
`E[e^{u log S_T}] = exp(ux + ruτ + ((u² − u)/2)·W)`. -/
theorem mgf_gaussianReal_logSpot (x r τ u : ℝ) (W : ℝ≥0) :
    mgf id (gaussianReal (x + r * τ - W / 2) W) u
      = Real.exp (u * x + r * u * τ + (u ^ 2 - u) / 2 * W) := by
  simp only [mgf_id_gaussianReal]
  congr 1
  ring

/-- **At maturity the Heston transform is the moment of the point mass.** Whenever `γ ≠ 0`,
`Φ(T, x, v) = 𝔼[e^{uX}]` for `X ~ δₓ`, the point mass at the log-spot `x`. The point mass is the
Gaussian `N(x, 0)` (`gaussianReal_zero_var`), the member at `τ = 0`, `W = 0` of the
Black–Scholes log-spot family (`mgf_gaussianReal_logSpot`) that the transform tends to as `ξ → 0`
(`tendsto_hestonProfile_smallVolOfVol_blackScholes`); at maturity it is reached at every
vol-of-vol. -/
theorem hestonTransform_terminal_eq_mgf_dirac (r κ θ ξ ρ u T x v : ℝ)
    (hγ : hestonGamma κ ξ ρ u ≠ 0) :
    hestonTransform r κ θ ξ ρ u T T x v = mgf id (Measure.dirac x) u := by
  have h := mgf_gaussianReal_logSpot x r 0 u 0
  simp only [mul_zero, NNReal.coe_zero, zero_div, sub_zero, add_zero] at h
  rw [hestonTransform_terminal r κ θ ξ ρ u T x v hγ, ← gaussianReal_zero_var, h]

/-- **Headline: the Heston transform tends to the Black–Scholes moment with the integrated
variance.** For `κ > 0`, `0 < u < 1`, `v, θ ≥ 0`, `t ≤ T`, as the vol-of-vol `ξ → 0`
(`ξ ≠ 0`) the Heston transform profile (`hestonProfile` built from the Riccati closed forms
`hestonA`, `hestonBv`) converges to `E[e^{u·X}]` for the Gaussian
`X ~ N(x + r(T − t) − W/2, W)` — the log-spot law of Black–Scholes with total variance
`W = ∫₀^{T−t} v(s) ds`, `v(s) = θ + (v − θ)e^{−κs}` the `ξ = 0` variance path. -/
theorem tendsto_hestonProfile_smallVolOfVol_blackScholes {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u)
    (hu2 : u < 1) (r θ ρ T t x v : ℝ) (hv : 0 ≤ v) (hθ : 0 ≤ θ) (htT : t ≤ T) :
    Tendsto (fun ξ => hestonTransform r κ θ ξ ρ u T t x v) (𝓝[≠] 0)
      (𝓝 (mgf id
        (gaussianReal (x + r * (T - t) - (vasicekIntegratedMean v θ κ (T - t)).toNNReal / 2)
          (vasicekIntegratedMean v θ κ (T - t)).toNNReal) u)) := by
  rw [mgf_gaussianReal_logSpot, Real.coe_toNNReal _
    (vasicekIntegratedMean_nonneg hκ hv hθ (sub_nonneg.mpr htT))]
  exact tendsto_hestonProfile_smallVolOfVol hκ hu1 hu2 r θ ρ T t x v

/-! ### The joint with Black–Scholes -/

/-- The Black–Scholes real moment of the terminal price: under `BSCallHyp`,
`E_Q[S_T ^ u] = exp(u log S₀ + r u T + ((u² − u)/2) σ² T)` for `S_T = bsTerminal S₀ r σ T Z`. -/
theorem integral_bsTerminal_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S_0 K r σ T : ℝ} {Z : Ω → ℝ} (h : BSCallHyp Q S_0 K r σ T Z)
    (u : ℝ) :
    ∫ ω, bsTerminal S_0 r σ T (Z ω) ^ u ∂Q
      = Real.exp (u * Real.log S_0 + r * u * T + (u ^ 2 - u) / 2 * (σ ^ 2 * T)) := by
  obtain ⟨⟨hS_0, -, hT, hZ⟩, -⟩ := h
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have key (z : ℝ) : bsTerminal S_0 r σ T z ^ u
      = Real.exp (u * Real.log S_0 + u * ((r - σ ^ 2 / 2) * T))
        * Real.exp ((u * σ * Real.sqrt T) * z) := by
    have h1 : bsTerminal S_0 r σ T z
        = Real.exp (Real.log S_0 + ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * z)) := by
      unfold bsTerminal
      rw [Real.exp_add (Real.log S_0), Real.exp_log hS_0]
    rw [h1, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hmgf (d : ℝ) : ∫ z, Real.exp (d * z) ∂(gaussianReal 0 1) = Real.exp (d ^ 2 / 2) := by
    have h := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) d
    change mgf id (gaussianReal 0 1) d = _
    rw [h]
    simp
  have hd : (u * σ * Real.sqrt T) ^ 2 = u ^ 2 * σ ^ 2 * T := by
    calc (u * σ * Real.sqrt T) ^ 2 = u ^ 2 * σ ^ 2 * Real.sqrt T ^ 2 := by ring
      _ = u ^ 2 * σ ^ 2 * T := by rw [hsq]
  have hmeas : Measurable fun z : ℝ ↦
      Real.exp (u * Real.log S_0 + u * ((r - σ ^ 2 / 2) * T))
        * Real.exp ((u * σ * Real.sqrt T) * z) := by fun_prop
  calc ∫ ω, bsTerminal S_0 r σ T (Z ω) ^ u ∂Q
      = ∫ ω, (fun z : ℝ ↦ Real.exp (u * Real.log S_0 + u * ((r - σ ^ 2 / 2) * T))
          * Real.exp ((u * σ * Real.sqrt T) * z)) (Z ω) ∂Q :=
        integral_congr_ae (ae_of_all _ fun ω ↦ key (Z ω))
    _ = ∫ z, Real.exp (u * Real.log S_0 + u * ((r - σ ^ 2 / 2) * T))
          * Real.exp ((u * σ * Real.sqrt T) * z) ∂(gaussianReal 0 1) :=
        hZ.integral_comp hmeas.aestronglyMeasurable
    _ = Real.exp (u * Real.log S_0 + u * ((r - σ ^ 2 / 2) * T))
          * Real.exp ((u * σ * Real.sqrt T) ^ 2 / 2) := by
        rw [integral_const_mul, hmgf]
    _ = _ := by
        rw [← Real.exp_add, hd]
        congr 1
        ring

/-- **The Heston transform tends to the Black–Scholes moment of the terminal price.** Let
`BSCallHyp Q S₀ K r σ T Z` be the Black–Scholes terminal-law bundle, `κ > 0`, `0 < u < 1`. Start the
Heston variance at the Black–Scholes level `v = θ = σ²`, so that the integrated variance over
`[0, T]` is `σ² T`. Then as the vol-of-vol `ξ → 0` (`ξ ≠ 0`) the explicit Heston transform
`hestonTransform` at `(t, x, v) = (0, log S₀, σ²)` tends to `E_Q[S_T ^ u]`, `S_T = bsTerminal S₀ r σ
T Z`. The limit is of the Riccati-level transform, not of a Heston process. -/
theorem tendsto_hestonTransform_smallVolOfVol_bsMoment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u) (hu2 : u < 1) (ρ : ℝ) :
    Tendsto (fun ξ => hestonTransform r κ (σ ^ 2) ξ ρ u T 0 (Real.log S_0) (σ ^ 2))
      (𝓝[≠] 0) (𝓝 (∫ ω, bsTerminal S_0 r σ T (Z ω) ^ u ∂Q)) := by
  have hlim := tendsto_hestonProfile_smallVolOfVol hκ hu1 hu2 r (σ ^ 2) ρ T 0
    (Real.log S_0) (σ ^ 2)
  have hW : vasicekIntegratedMean (σ ^ 2) (σ ^ 2) κ (T - 0) = σ ^ 2 * T := by
    rw [vasicekIntegratedMean, sub_zero]
    ring
  rw [hW] at hlim
  have heq : Real.exp (u * Real.log S_0 + r * u * T + (u ^ 2 - u) / 2 * (σ ^ 2 * T))
      = Real.exp (u * Real.log S_0 + r * u * (T - 0) + (u ^ 2 - u) / 2 * (σ ^ 2 * T)) := by
    congr 1
    ring
  rw [integral_bsTerminal_rpow h u, heq]
  exact hlim

/-- **The Heston transform tends to a price in the Black–Scholes market.** In the Black–Scholes
market (physical drift `m`, rate `r`, volatility `σ > 0`) the Girsanov measure `Q` of
`θ = (m − r)/σ` at a horizon `H ≥ T > 0` is a pricing measure, and as the vol-of-vol `ξ → 0`
(`ξ ≠ 0`) the discounted explicit Heston transform `e^{−rT} Φ_ξ(0, log S₀, σ²)` (`κ > 0`,
`0 < u < 1`, variance started at `v = θ = σ²`) tends to the price, under `Q`, of the claim
paying `S_T ^ u` at `T`. The limit is of the Riccati-level transform, not of a Heston process. -/
theorem tendsto_hestonTransform_smallVolOfVol_marketPrice {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {S_0 m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) {κ u : ℝ} (hκ : 0 < κ) (hu1 : 0 < u)
    (hu2 : u < 1) (ρ : ℝ) :
    (Contracts.BlackScholes.market μ hWmeas S_0 m r σ).IsPricingMeasure T
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) ∧
      Tendsto (fun ξ ↦ Real.exp (-r * T) *
          hestonTransform r κ (σ ^ 2) ξ ρ u T 0 (Real.log S_0) (σ ^ 2)) (𝓝[≠] 0)
        (𝓝 ((Contracts.BlackScholes.market μ hWmeas S_0 m r σ).price
          (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (.pay T (.rpow (.obs () T) u.toNNReal)))) := by
  refine ⟨Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure hW hWmeas
    (S_0 := S_0) (m := m) (r := r) hσ.ne' hTH, ?_⟩
  have := Contracts.BlackScholes.constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hB := Contracts.BlackScholes.isPreBrownianReal_constBtheta hW hWmeas ((m - r) / σ) H
  have h : BSCallHyp (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      S_0 S_0 r σ (T : ℝ) (fun ω ↦ Contracts.BlackScholes.constBtheta (μ := μ) hWmeas
        ((m - r) / σ) H T ω / Real.sqrt T) := by
    simpa using BSCallHyp.of_isPreBrownian
      (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      (Contracts.BlackScholes.constBtheta (μ := μ) hWmeas ((m - r) / σ) H) hB hS₀ hS₀ hσ hT
  have hlim := (tendsto_hestonTransform_smallVolOfVol_bsMoment h hκ hu1 hu2 ρ).const_mul
    (Real.exp (-r * T))
  have hprice : (Contracts.BlackScholes.market μ hWmeas S_0 m r σ).price
      (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      (.pay T (.rpow (.obs () T) u.toNNReal))
      = Real.exp (-r * T) * ∫ ω, bsTerminal S_0 r σ T (Contracts.BlackScholes.constBtheta
          (μ := μ) hWmeas ((m - r) / σ) H T ω / Real.sqrt T) ^ u
          ∂(Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) := by
    rw [Contracts.BlackScholes.price_market, Contracts.Contract.value_pay, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Contracts.BlackScholes.pathAssets_physical_ae_eq hW hWmeas
      (S_0 := S_0) (m := m) (r := r) hσ.ne' H hTH] with ω hω
    simp only [Contracts.Payoff.eval, Contracts.scenarioAt]
    rw [hω, Contracts.BlackScholes.pathAssets_eq_bsTerminal _ hT, Real.coe_toNNReal _ hu1.le]
  rw [hprice]
  exact hlim

end MathFinLib.Heston
