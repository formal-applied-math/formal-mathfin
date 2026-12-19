/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.VolChainRule
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.StochVol.SABRImpliedVol

/-!
# SABR chain-rule Greeks: at-the-money and fixed-strike

Hagan, Kumar, Lesniewski & Woodward, "Managing Smile Risk," *Wilmott Magazine*,
September 2002, pp. 84-108, §3.2: a European option `V = BS(f, K, σ_B(K, f), t_ex)` (eq. 3.5)
has price sensitivities that combine the ordinary Black-Scholes sensitivity with the vol smile's
own movement, `Δ_SABR = Δ_BS + Λ_BS · ∂σ_B/∂f` (eq. 3.9) and `Λ_SABR^α = Λ_BS · ∂σ_B/∂α`
(eq. 3.6). This file proves the backbone-convention chain rule: the Black call with strike held
fixed at `K = f` and the spot `s` moving, priced at the ATM-vol curve evaluated at the spot,
`σ_ATM(s) = sabrATMVol s α β ρ ν tex` (eq. 2.18 read as a function of the forward alone, the
"backbone" of `SABRImpliedVol.lean`), and the same for `α` moving. The Delta is the Delta under a
"vol re-marks along the backbone" convention.

## Main results

* The general chain rules `hasDerivAt_bsCallFormula_S_chainRule` and
`hasDerivAt_bsCallFormula_param_chainRule`
  (vol a differentiable function of the spot, resp. of a parameter) are in
  `BlackScholes/VolChainRule.lean`; this file instantiates them at `sabrATMVol`.
* `differentiableAt_sabrATMVol_F`, `differentiableAt_sabrATMVol_alpha` — the closed form
  `sabrATMVol` is differentiable in `f` (for `f > 0`) and in `α`.
* `sabrATMVol_bsCallFormula_delta_chainRule`, `sabrATMVol_bsCallFormula_vega_chainRule` — the two
combined, with the
  vol's slope written `deriv`: the derivative at `s = f` of
  `s ↦ bsCallFormula f 0 (sabrATMVol s α β ρ ν tex) s tex` and of
  `a ↦ bsCallFormula f 0 (sabrATMVol f a β ρ ν tex) f tex`.
* `sabrATMVol_marketPrice_delta_chainRule`, `sabrATMVol_marketPrice_vega_chainRule` — the same
  two derivatives for the Black-Scholes market's call price at rate `0`.
* `sabrImpliedVol_bsCallFormula_delta_chainRule`, `sabrImpliedVol_bsCallFormula_vega_chainRule` —
  the **fixed-strike**
  chain rules (eq. 3.9 and eq. 3.6 at general `K`): the same two identities for the vol read as
  the smile `s ↦ σ_B(K, s)` with the strike `K` held fixed, at a spot `S ≠ K`. They rest on
  `differentiableAt_sabrImpliedVol_F` / `differentiableAt_sabrImpliedVol_alpha`
  (`StochVol/SABRImpliedVol.lean`), the differentiability of the smile away from the diagonal;
  that differentiability in turn rests on the slope `hasDerivAt_sabrX` of Hagan's `x(z)` and
  its sign fact `sabrX_ne_zero`. The second derivative `hasDerivAt_deriv_sabrX` is proved in
  the same file as auxiliary machinery (no proof here consumes it; it is where a second-order
  fixed-strike calculus would start).
* `sabrImpliedVol_marketPrice_delta_chainRule`, `sabrImpliedVol_marketPrice_vega_chainRule` — the
  same two fixed-strike derivatives for the Black-Scholes market's call price at rate `0`.
* `sabrImpliedVol_bsCallFormula_price_tendsto_atm` — the closed-form call values converge
  to the ATM value as the strike tends to the spot with the spot fixed.

## Scope

The fixed-strike derivatives use the printed smile `f ↦ σ_B(K, f)` at `K ≠ f`.
The ATM derivatives use the backbone `f ↦ σ_B(f, f)` as a different input curve.
The market statements are for the rate-zero Black–Scholes market with the smile as
its volatility. The diagonal limit concerns call values.

## References

* [P. S. Hagan, D. Kumar, A. S. Lesniewski and D. E. Woodward,
  *Managing smile risk*][HaganKumarLesniewskiWoodward2002], §3.2, eqs. 3.5, 3.6, 3.9

## Tags

SABR, chain rule, Greeks, delta, vega, at-the-money, Frechet derivative, implied volatility,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Topology

/-! ### The ATM-vol curve is differentiable -/

/-- `sabrATMVol` (eq. 2.18) is differentiable in the forward, for `f > 0`. -/
theorem differentiableAt_sabrATMVol_F {f α β ρ ν tex : ℝ} (hf : 0 < f) :
    DifferentiableAt ℝ (fun x ↦ sabrATMVol x α β ρ ν tex) f := by
  have h1 : f ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  have h2 : f ^ (2 - 2 * β) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  unfold sabrATMVol sabrBackbone
  fun_prop (disch := first | assumption | exact Or.inl hf.ne')

/-- `sabrATMVol` (eq. 2.18) is differentiable in `α` (a polynomial in `α`, with no `α`-dependent
rpow base). -/
theorem differentiableAt_sabrATMVol_alpha {f β ρ ν tex : ℝ} (α : ℝ) :
    DifferentiableAt ℝ (fun a ↦ sabrATMVol f a β ρ ν tex) α := by
  unfold sabrATMVol sabrBackbone
  fun_prop

/-! ### The combined chain-rule Greeks -/

/-- **The SABR ATM chain-rule Delta**: the derivative at spot `s = f` of the Black call
with strike held fixed at `K = f`, priced at spot `s` with the ATM vol curve evaluated at
that spot, `σ_ATM(s) = sabrATMVol s α β ρ ν tex` — spot and the vol's own forward-dependence
moving together, strike fixed — equals `Δ_BS + Λ_BS · ∂σ_ATM/∂f`. See the file docstring
for exactly what this is (and is not) relative to Hagan's eq. 3.9. `hσ` is the
positivity of the vol at `f`, needed for the Black-Scholes sensitivities. -/
theorem sabrATMVol_bsCallFormula_delta_chainRule {f α β ρ ν tex : ℝ} (hf : 0 < f)
    (hσ : 0 < sabrATMVol f α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun s ↦ bsCallFormula f 0 (sabrATMVol s α β ρ ν tex) s tex)
      (Phi (bsd1 f f 0 (sabrATMVol f α β ρ ν tex) tex)
        + f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν tex) tex) * Real.sqrt tex *
          deriv (fun x ↦ sabrATMVol x α β ρ ν tex) f)
      f :=
  hasDerivAt_bsCallFormula_S_chainRule hf hf hσ htex (differentiableAt_sabrATMVol_F hf)

/-- **The SABR ATM chain-rule Vega**: the derivative, in `α`, of the Black call priced at
the ATM strike `K = f` (spot and strike both fixed at `f`, only `α` moving through the
vol) with vol `σ_ATM = sabrATMVol f α β ρ ν tex`, equals `Λ_BS · ∂σ_ATM/∂α`. This is
Hagan et al.'s eq. 3.6 at `K = f`. -/
theorem sabrATMVol_bsCallFormula_vega_chainRule {f α β ρ ν tex : ℝ} (hf : 0 < f)
    (hσ : 0 < sabrATMVol f α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun a ↦ bsCallFormula f 0 (sabrATMVol f a β ρ ν tex) f tex)
      (f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν tex) tex) * Real.sqrt tex *
        deriv (fun a ↦ sabrATMVol f a β ρ ν tex) α)
      α :=
  hasDerivAt_bsCallFormula_param_chainRule hf hf (v := fun a ↦ sabrATMVol f a β ρ ν tex) hσ htex
    (differentiableAt_sabrATMVol_alpha α)

/-! ### The fixed-strike chain rules (eq. 3.9 and eq. 3.6 at general `K`) -/

/-- **The SABR fixed-strike chain-rule Delta** (Hagan-Kumar-Lesniewski-Woodward eq. 3.9):
the derivative at spot `S` of the Black call with strike held fixed at `K`, the spot moving,
and the vol the fixed-strike smile `s ↦ sabrImpliedVol K s α β ρ ν tex` evaluated at the
spot, equals `Δ_BS + Λ_BS · ∂σ_B/∂f` — the ordinary Black-Scholes delta plus the Black vega
times the fixed-strike smile's own slope, which is exactly the identity eq. 3.9 states (its
`∂σ_B(K, f)/∂f` differentiates the forward with the strike fixed). Requires the spot off the
diagonal, `S ≠ K`: the smile is differentiable there
(`differentiableAt_sabrImpliedVol_F`). The market interpretation uses positive
volatility at `S`, recorded as `hσ`. -/
theorem sabrImpliedVol_bsCallFormula_delta_chainRule {K S α β ρ ν tex : ℝ} (hK : 0 < K) (hS : 0 < S)
    (hKS : S ≠ K) (hρ1 : |ρ| < 1) (hσ : 0 < sabrImpliedVol K S α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun s ↦ bsCallFormula K 0 (sabrImpliedVol K s α β ρ ν tex) s tex)
      (Phi (bsd1 S K 0 (sabrImpliedVol K S α β ρ ν tex) tex)
        + S * gaussianPDFReal 0 1 (bsd1 S K 0 (sabrImpliedVol K S α β ρ ν tex) tex)
          * Real.sqrt tex * deriv (fun s ↦ sabrImpliedVol K s α β ρ ν tex) S) S :=
  hasDerivAt_bsCallFormula_S_chainRule hK hS hσ htex
    (differentiableAt_sabrImpliedVol_F hK hS hKS hρ1)

/-- **The SABR fixed-strike chain-rule Vega** (eq. 3.6 at general `K`): the derivative, in
`α`, of the Black call struck at `K` at spot `S ≠ K`, priced at the fixed-strike smile
value `sabrImpliedVol K S α β ρ ν tex`, equals `Λ_BS · ∂σ_B/∂α`. Eq. 3.6 differentiates
`α` with the strike and forward fixed, which is exactly this statement's `a` moving while
`K` and `S` stay put. -/
theorem sabrImpliedVol_bsCallFormula_vega_chainRule {K S α β ρ ν tex : ℝ} (hK : 0 < K) (hS : 0 < S)
    (hKS : S ≠ K) (hρ1 : |ρ| < 1) (hα : α ≠ 0)
    (hσ : 0 < sabrImpliedVol K S α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun a ↦ bsCallFormula K 0 (sabrImpliedVol K S a β ρ ν tex) S tex)
      (S * gaussianPDFReal 0 1 (bsd1 S K 0 (sabrImpliedVol K S α β ρ ν tex) tex)
        * Real.sqrt tex * deriv (fun a ↦ sabrImpliedVol K S a β ρ ν tex) α) α :=
  hasDerivAt_bsCallFormula_param_chainRule hK hS hσ htex
    (differentiableAt_sabrImpliedVol_alpha hK hS hKS hρ1 hα)

/-! ### The same Greeks as derivatives of the market price -/

section MarketPrice

open scoped NNReal
open Contracts Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

/-- **The SABR ATM chain-rule Delta is the derivative of the market price.** In the
Black-Scholes market with spot `s`, rate `0` and the SABR ATM vol `σ_ATM(s)` as its volatility,
the price of the European call struck at `f` under the Girsanov pricing measure of the constant
price of risk `m / σ_ATM(s)` (the measure moves with `s`) has, at `s = f`, the derivative
`Δ_BS + Λ_BS · ∂σ_ATM/∂f` of `sabrATMVol_bsCallFormula_delta_chainRule`. The price is undiscounted
(`r = 0`) and the horizon `H ≥ T` is the Girsanov horizon. -/
theorem sabrATMVol_marketPrice_delta_chainRule {f α β ρ ν m : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hf : 0 < f) (hσ : 0 < sabrATMVol f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun s ↦ (market μ hWmeas s m 0 (sabrATMVol s α β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrATMVol s α β ρ ν T) H) (europeanCall f T))
      (Phi (bsd1 f f 0 (sabrATMVol f α β ρ ν T) T)
        + f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν T) T) * Real.sqrt T *
          deriv (fun x ↦ sabrATMVol x α β ρ ν T) f)
      f := by
  refine (sabrATMVol_bsCallFormula_delta_chainRule hf hσ hT).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun x ↦ sabrATMVol x α β ρ ν T) f :=
    (differentiableAt_sabrATMVol_F hf).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ), lt_mem_nhds hf] with s hs hsf
  exact price_europeanCall_eq_bsCallFormula hW hWmeas hTH (by linarith) hf hs hT

/-- **The SABR ATM chain-rule Vega is the derivative of the market price.** In the
Black-Scholes market with spot `f`, rate `0` and volatility `σ_ATM(a) = sabrATMVol f a ⋯`, the
price of the European call struck at `f` under the Girsanov pricing measure of the constant price
of risk `m / σ_ATM(a)` has, at `a = α`, the derivative `Λ_BS · ∂σ_ATM/∂α` of
`sabrATMVol_bsCallFormula_vega_chainRule`. The price is undiscounted (`r = 0`). -/
theorem sabrATMVol_marketPrice_vega_chainRule {f α β ρ ν m : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hf : 0 < f) (hσ : 0 < sabrATMVol f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun a ↦ (market μ hWmeas f m 0 (sabrATMVol f a β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrATMVol f a β ρ ν T) H) (europeanCall f T))
      (f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν T) T) * Real.sqrt T *
        deriv (fun a ↦ sabrATMVol f a β ρ ν T) α)
      α := by
  refine (sabrATMVol_bsCallFormula_vega_chainRule hf hσ hT).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun a ↦ sabrATMVol f a β ρ ν T) α :=
    (differentiableAt_sabrATMVol_alpha α).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ)] with a ha
  exact price_europeanCall_eq_bsCallFormula hW hWmeas hTH hf hf ha hT

/-- **The fixed-strike chain-rule Delta is the derivative of the market price.** In the
Black-Scholes market with spot `s`, rate `0` and the fixed-strike smile
`sabrImpliedVol K s α β ρ ν T` as its volatility (strike `K` held fixed, `s ≠ K`), the price
of the European call struck at `K` under the Girsanov pricing measure of the constant price
of risk `m / sabrImpliedVol K s α β ρ ν T` (the measure moves with `s`) has, at `s = f`, the
derivative of `sabrImpliedVol_bsCallFormula_delta_chainRule`. Undiscounted (`r = 0`),
Girsanov horizon
`H ≥ T`. -/
theorem sabrImpliedVol_marketPrice_delta_chainRule {K f α β ρ ν m : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hK : 0 < K) (hf : 0 < f) (hKS : f ≠ K) (hρ1 : |ρ| < 1)
    (hσ : 0 < sabrImpliedVol K f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun s ↦ (market μ hWmeas s m 0 (sabrImpliedVol K s α β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrImpliedVol K s α β ρ ν T) H)
        (europeanCall K T))
      (Phi (bsd1 f K 0 (sabrImpliedVol K f α β ρ ν T) T)
        + f * gaussianPDFReal 0 1 (bsd1 f K 0 (sabrImpliedVol K f α β ρ ν T) T) * Real.sqrt T *
          deriv (fun s ↦ sabrImpliedVol K s α β ρ ν T) f)
      f := by
  refine (sabrImpliedVol_bsCallFormula_delta_chainRule hK hf hKS hρ1 hσ hT).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun x ↦ sabrImpliedVol K x α β ρ ν T) f :=
    (differentiableAt_sabrImpliedVol_F hK hf hKS hρ1).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ), lt_mem_nhds hf] with s hs hsf
  exact price_europeanCall_eq_bsCallFormula hW hWmeas hTH hsf hK hs hT

/-- **The fixed-strike chain-rule Vega is the derivative of the market price.** In the
Black-Scholes market with spot `f`, rate `0` and volatility `sabrImpliedVol K f a β ρ ν T`
(smile struck at `K ≠ f`, `α` moving), the price of the European call struck at `K` under
the Girsanov pricing measure of the constant price of risk `m / sabrImpliedVol K f a β ρ ν T`
has, at `a = α`, the derivative of `sabrImpliedVol_bsCallFormula_vega_chainRule`. Undiscounted. -/
theorem sabrImpliedVol_marketPrice_vega_chainRule {K f α β ρ ν m : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hK : 0 < K) (hf : 0 < f) (hKS : f ≠ K) (hρ1 : |ρ| < 1) (hα : α ≠ 0)
    (hσ : 0 < sabrImpliedVol K f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun a ↦ (market μ hWmeas f m 0 (sabrImpliedVol K f a β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrImpliedVol K f a β ρ ν T) H)
        (europeanCall K T))
      (f * gaussianPDFReal 0 1 (bsd1 f K 0 (sabrImpliedVol K f α β ρ ν T) T) * Real.sqrt T *
        deriv (fun a ↦ sabrImpliedVol K f a β ρ ν T) α)
      α := by
  refine (sabrImpliedVol_bsCallFormula_vega_chainRule hK hf hKS hρ1 hα hσ hT)
    |>.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun a ↦ sabrImpliedVol K f a β ρ ν T) α :=
    (differentiableAt_sabrImpliedVol_alpha hK hf hKS hρ1 hα).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ)] with a ha
  exact price_europeanCall_eq_bsCallFormula hW hWmeas hTH hf hK ha hT

end MarketPrice

/-! ### The diagonal limit of the call values -/

private theorem continuousAt_bsCallFormula_strike_vol {S v t : ℝ} (hS : 0 < S)
    (hv : 0 < v) (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ ↦ bsCallFormula p.1 0 p.2 S t) (S, v) := by
  have hstrike : ContinuousAt (fun p : ℝ × ℝ ↦ p.1) (S, v) :=
    continuous_fst.continuousAt
  have hvol : ContinuousAt (fun p : ℝ × ℝ ↦ p.2) (S, v) :=
    continuous_snd.continuousAt
  have hlog : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (S / p.1)) (S, v) :=
    (continuousAt_const.div hstrike hS.ne').log (div_ne_zero hS.ne' hS.ne')
  have hden := hvol.mul_const (Real.sqrt t)
  have hd₁ : ContinuousAt (fun p : ℝ × ℝ ↦ bsd1 S p.1 0 p.2 t) (S, v) := by
    unfold bsd1
    exact (hlog.add ((continuousAt_const.add ((hvol.pow 2).div_const 2)).mul_const t)).div
      hden (mul_ne_zero hv.ne' (Real.sqrt_pos.mpr ht).ne')
  have hd₂ : ContinuousAt (fun p : ℝ × ℝ ↦ bsd2 S p.1 0 p.2 t) (S, v) :=
    hd₁.sub hden
  have hΦ₁ : ContinuousAt (fun p : ℝ × ℝ ↦ Phi (bsd1 S p.1 0 p.2 t)) (S, v) :=
    continuous_Phi.continuousAt.comp hd₁
  have hΦ₂ : ContinuousAt (fun p : ℝ × ℝ ↦ Phi (bsd2 S p.1 0 p.2 t)) (S, v) :=
    continuous_Phi.continuousAt.comp hd₂
  unfold bsCallFormula
  exact (hΦ₁.const_mul S).sub ((hstrike.mul_const (Real.exp (-(0 * t)))).mul hΦ₂)

private theorem tendsto_bsCallFormula_strike_vol {l : Filter ℝ} {σ : ℝ → ℝ}
    {S v t : ℝ} (hS : 0 < S) (hv : 0 < v) (ht : 0 < t)
    (hK : Tendsto id l (𝓝 S)) (hσ : Tendsto σ l (𝓝 v)) :
    Tendsto (fun K ↦ bsCallFormula K 0 (σ K) S t) l (𝓝 (bsCallFormula S 0 v S t)) := by
  have hpair : Tendsto (fun K ↦ (K, σ K)) l (𝓝 (S, v)) := by
    rw [nhds_prod_eq]
    exact hK.prodMk hσ
  change Tendsto ((fun p : ℝ × ℝ ↦ bsCallFormula p.1 0 p.2 S t) ∘ fun K ↦ (K, σ K))
    l (𝓝 (bsCallFormula S 0 v S t))
  exact Tendsto.comp (f := fun K : ℝ ↦ (K, σ K))
    (g := fun p : ℝ × ℝ ↦ bsCallFormula p.1 0 p.2 S t)
    (x := l) (y := 𝓝 (S, v)) (z := 𝓝 (bsCallFormula S 0 v S t))
    (continuousAt_bsCallFormula_strike_vol (S := S) (v := v) (t := t) hS hv ht).tendsto hpair

/-- With spot held fixed, the Black–Scholes call evaluated at Hagan's strike-dependent
smile tends to the call evaluated at the ATM volatility as the strike approaches the spot
through distinct strikes. Uses `tendsto_sabrImpliedVol_atm`. -/
theorem sabrImpliedVol_bsCallFormula_price_tendsto_atm {S α β ρ ν tex : ℝ} (hS : 0 < S) (hα : α ≠ 0)
    (hν : ν ≠ 0) (hρ : ρ ≠ 1) (hσatm : 0 < sabrATMVol S α β ρ ν tex) (htex : 0 < tex) :
    Tendsto (fun K ↦ bsCallFormula K 0 (sabrImpliedVol K S α β ρ ν tex) S tex) (𝓝[≠] S)
      (𝓝 (bsCallFormula S 0 (sabrATMVol S α β ρ ν tex) S tex)) := by
  exact tendsto_bsCallFormula_strike_vol hS hσatm htex
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (tendsto_sabrImpliedVol_atm (f := S) (α := α) (β := β) (ρ := ρ) (ν := ν)
      (tex := tex) hS hα hν hρ)

end MathFinLib
