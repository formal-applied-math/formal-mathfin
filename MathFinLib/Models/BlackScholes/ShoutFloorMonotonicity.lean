/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.DividendsGreeks
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.PDE

/-!
# Shout-floor monotonicity: Dai–Kwok–Wu (2004), Lemma 2.1(i)

This file proves Dai, Kwok & Wu (2004), "Optimal Shouting Policies of Options
with Strike Reset Right," *Mathematical Finance* 14(3), 383-401, **Lemma 2.1,
case (i)** (p. 386): the shout floor's scaled ATM put

  `g(τ) := e^{qτ} · P(τ)`,

is strictly increasing on `(0, ∞)` whenever `r ≤ q`, where `P(τ)` is the
Black–Scholes ATM (`K = S`) put value with continuous dividend yield `q`:

  `P(τ) = e^{-rτ} · N(-d₂) - e^{-qτ} · N(-d₁)`,
  `d₁ = (r - q + σ²/2) √τ / σ`,  `d₂ = d₁ - σ √τ`.

(The paper leaves `e^{qτ}P(τ)` unnamed here and reuses `g` for the normalized
shout-floor price `R(S, τ)/S` in its §3; the `g` in this file is the scaled
put above, not that one.)

The ATM put is linearly homogeneous on the diagonal — `bsDivPutFormula K r q σ K τ =
K · P(τ)` (`bsDivPutFormula_diagonal_eq_shoutFloorAtmPut`; the `log(S/K)` term in
`bsd1`/`bsd2` vanishes there) — so we model `P(τ)` as the `S = K = 1` instance
of the repo's existing `bsDivPutFormula` (`DividendsGreeks.lean`):
`shoutFloorAtmPut r q σ τ := bsDivPutFormula 1 r q σ 1 τ`.

**Scope**: `shoutFloor_g_strictMonoOn` is exactly Lemma 2.1(i), not the paper's Theorem 3.1
(the shout-floor pricing identity `R(S, τ) = S · P(τ)` for `r ≤ q`), which would need the
shout-floor value as an optimal-stopping value with optional stopping for the unbounded
discounted stock; the library's stopping substrate covers only the bounded vanilla put reward.

## Main definitions

* `shoutFloorAtmPut` — the ATM (`K = S = 1`) Black–Scholes put with dividend
  yield `q`, as a function of `τ` alone: `P(τ)`; `bsDivPutFormula_diagonal_eq_shoutFloorAtmPut`
  is the diagonal homogeneity `bsDivPutFormula K r q σ K τ = K · P(τ)` that makes `K = 1` WLOG.

## Main results

* `shoutFloor_g_eq_bsPutFormula` — Dai–Kwok–Wu's own first reduction, Appendix A (p. 397):
  `e^{qτ} P(τ; r, q) = P(τ; r - q, 0)`, i.e. `g(τ)` is literally the ordinary
  (no-dividend) ATM put `bsPutFormula 1 (r - q) σ 1 τ` at the shifted rate `r - q`.
* `shoutFloorAtmPut_eq_marketPut` — the trunk-grounded form: the market's own price of the
  ATM European put (spot `1`, drift and rate `r - q`) is `g(τ) = e^{qτ} · P(τ)`, so the
  function whose monotonicity is proved here is literally a market price.
* `hasDerivAt_shoutFloor_g` — `g`'s `τ`-derivative follows immediately via
  `shoutFloor_g_eq_bsPutFormula` from the library's own `hasDerivAt_bsPutFormula_tau` (at
  `K = S = 1`, rate `r - q`) — no new differentiation needed, matching the
  paper's own printed route rather than re-deriving a product rule on `bsDivPutFormula`.
* `shoutFloor_discriminant_pos` — for `r ≤ q`, `σ > 0`, that derivative
  `g'(τ) = σ · ϕ(d₁) / (2√τ) - (r - q) · e^{-(r-q)τ} · Φ(-d₂)` is strictly
  positive: a sum of two nonnegative terms (the first strictly positive).
* `shoutFloor_g_strictMonoOn` — **Lemma 2.1(i)**: `g` is `StrictMonoOn (Ioi 0)`
  when `r ≤ q`.

## References

* [M. Dai, Y. K. Kwok and L. Wu, *Optimal Shouting Policies of Options with Strike Reset
  Right*][DaiKwokWu2004], Lemma 2.1(i), Appendix A

## Tags

shout option, strike reset, shout floor, monotonicity, at-the-money put,
dividend yield, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The Black–Scholes **ATM** (`K = S = 1`) put value with continuous dividend
yield `q`, as a function of time-to-maturity `τ`: Dai–Kwok–Wu's `P(τ)`. Taking
`S = K = 1` is the paper's normalization; `bsDivPutFormula_diagonal_eq_shoutFloorAtmPut`
shows the general diagonal value is `K · P(τ)`. -/
noncomputable def shoutFloorAtmPut (r q σ τ : ℝ) : ℝ := bsDivPutFormula 1 r q σ 1 τ

/-- **Diagonal homogeneity of the dividend-yield put**: `bsDivPutFormula K r q σ K τ = K · P(τ)`
for `K > 0`. The `log(S/K)` term in `bsd1`/`bsd2` vanishes on the diagonal, so `d₁`, `d₂`
are those of `shoutFloorAtmPut` and the price scales linearly in the common value. -/
theorem bsDivPutFormula_diagonal_eq_shoutFloorAtmPut {K : ℝ} (hK : 0 < K) (r q σ τ : ℝ) :
    bsDivPutFormula K r q σ K τ = K * shoutFloorAtmPut r q σ τ := by
  unfold shoutFloorAtmPut bsDivPutFormula bsPutFormula bsd2 bsd1
  rw [div_self hK.ne', div_one, Real.log_one]
  ring

/-- **Dai–Kwok–Wu's Appendix A reduction** (p. 397, first line): the scaled
ATM put `e^{qτ} P(τ; r, q)` is exactly the ordinary (no-dividend) ATM put at
the shifted rate `r - q`: `g(τ) = e^{qτ}·P(τ) = bsPutFormula 1 (r - q) σ 1 τ`. -/
theorem shoutFloor_g_eq_bsPutFormula (r q σ τ : ℝ) :
    Real.exp (q * τ) * shoutFloorAtmPut r q σ τ = bsPutFormula 1 (r - q) σ 1 τ := by
  unfold shoutFloorAtmPut bsDivPutFormula
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- **The trunk-grounded form of the ATM put**: the Black–Scholes market's own price of the
European put struck at the spot (spot `1`, drift and rate both `r - q`) under the
zero-price-of-risk measure is exactly `g(τ) = e^{qτ} · P(τ)` — by the market's put pricing
(`price_europeanPut_constGirsanovMeasure`), the reduction `shoutFloor_g_eq_bsPutFormula`, and the
closed-form parity `bsPutFormula_eq_bsCallFormula` with `bsCallFormula` unfolded. So the
monotonicity below holds
at the level of the pricing functional, not only at the closed-form level. -/
theorem shoutFloorAtmPut_eq_marketPut {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {r q σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hT : 0 < (T : ℝ)) (hσ : 0 < σ) :
    (Contracts.BlackScholes.market μ hWmeas 1 (r - q) (r - q) σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas 0 H)
        (Contracts.europeanPut 1 T)
      = Real.exp (q * (T : ℝ)) * shoutFloorAtmPut r q σ (T : ℝ) := by
  have hS0 : 0 < (1 : ℝ) := one_pos
  have hK : 0 < (1 : ℝ) := one_pos
  have key := Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure
    (S_0 := 1) (m := r - q) (r := r - q) (σ := σ) (K := 1) hW hWmeas hTH hS0 hK hσ hT
  have hzero : ((r - q) - (r - q)) / σ = 0 := by rw [sub_self, zero_div]
  rw [hzero] at key
  rw [key, shoutFloor_g_eq_bsPutFormula r q σ (T : ℝ), bsPutFormula_eq_bsCallFormula 1 (r - q) σ 1
    (T : ℝ), bsCallFormula]
  have h1 := Phi_add_Phi_neg (bsd1 1 1 (r - q) σ (T : ℝ))
  have h2 := Phi_add_Phi_neg (bsd2 1 1 (r - q) σ (T : ℝ))
  linear_combination (norm := ring) (Real.exp (-(r - q) * (T : ℝ))) * h2 - h1

/-- **The shout-floor discriminant is strictly positive** whenever `r ≤ q`.
This is the formula-level content of Lemma 2.1(i): `g(τ) = e^{qτ} P(τ)`'s
derivative is `g'(τ) = σ · ϕ(d₁) / (2√τ) - (r - q) · e^{-(r-q)τ} · Φ(-d₂)` —
a strictly positive first term plus a nonnegative second term, since
`r ≤ q ⟹ -(r - q) ≥ 0`. -/
theorem shoutFloor_discriminant_pos {r q σ τ : ℝ} (hrq : r ≤ q) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < σ * gaussianPDFReal 0 1 (bsd1 1 1 (r - q) σ τ) / (2 * Real.sqrt τ)
      - (r - q) * Real.exp (-((r - q) * τ)) * Phi (-bsd2 1 1 (r - q) σ τ) := by
  have h_sqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h_pdf_pos : 0 < gaussianPDFReal 0 1 (bsd1 1 1 (r - q) σ τ) :=
    gaussianPDFReal_pos 0 1 _ (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have h_term1_pos : 0 < σ * gaussianPDFReal 0 1 (bsd1 1 1 (r - q) σ τ) / (2 * Real.sqrt τ) := by
    positivity
  have h_phi_nonneg : 0 ≤ Phi (-bsd2 1 1 (r - q) σ τ) := Phi_nonneg _
  have h_rq_nonneg : 0 ≤ -(r - q) := by linarith
  have h_term2_nonneg :
      0 ≤ -((r - q) * Real.exp (-((r - q) * τ)) * Phi (-bsd2 1 1 (r - q) σ τ)) := by
    have : 0 ≤ -(r - q) * Real.exp (-((r - q) * τ)) * Phi (-bsd2 1 1 (r - q) σ τ) := by
      positivity
    linarith
  linarith

/-- **`g(τ) = e^{qτ} P(τ)` is differentiable with derivative the discriminant
of `shoutFloor_discriminant_pos`.** Via `shoutFloor_g_eq_bsPutFormula`, `g` is literally
`bsPutFormula 1 (r - q) σ 1 ·`, so this is a direct instance of the library's own
`hasDerivAt_bsPutFormula_tau` at the shifted rate `r - q` -- no new product-rule
cancellation needed, matching the paper's own reduction (Appendix A). Appendix A
prints the derivative's first term as `e^{-(r-q)τ} σ n(-d₂) / (2√τ)` rather than
`σ ϕ(d₁) / (2√τ)`; the two agree on the diagonal `S = K` via
`ϕ(d₁) = e^{-(r-q)τ} ϕ(d₂)`, so this is the same value in the library's own
printed form, not a different quantity. -/
theorem hasDerivAt_shoutFloor_g {r q σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ Real.exp (q * t) * shoutFloorAtmPut r q σ t)
      (σ * gaussianPDFReal 0 1 (bsd1 1 1 (r - q) σ τ) / (2 * Real.sqrt τ)
        - (r - q) * Real.exp (-((r - q) * τ)) * Phi (-bsd2 1 1 (r - q) σ τ)) τ := by
  have h_eq : (fun t ↦ Real.exp (q * t) * shoutFloorAtmPut r q σ t)
      = fun t ↦ bsPutFormula 1 (r - q) σ 1 t := funext fun t ↦ shoutFloor_g_eq_bsPutFormula r q σ t
  rw [h_eq]
  convert hasDerivAt_bsPutFormula_tau (r := r - q) (K := 1) (S := 1) one_pos hσ one_pos hτ using 1
  ring

/-- **`g` is continuous on `(0, ∞)`**: it is differentiable there
(`hasDerivAt_shoutFloor_g`). -/
theorem shoutFloor_g_continuousOn {r q σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn (fun t ↦ Real.exp (q * t) * shoutFloorAtmPut r q σ t) (Set.Ioi 0) :=
  fun _ hτ ↦ (hasDerivAt_shoutFloor_g hσ hτ).continuousAt.continuousWithinAt

/-- **Dai–Kwok–Wu (2004), Lemma 2.1(i).** For `r ≤ q` and `σ > 0`, the function
`g(τ) = e^{qτ} P(τ)` is strictly increasing on `(0, ∞)`, where `P(τ)` is the
ATM Black–Scholes put value with dividend yield `q`
(`shoutFloorAtmPut r q σ`). This is the supporting monotonicity result behind
their Theorem 3.1(i) (`R(S, τ) = S · P(τ)` for `r ≤ q`) — see the module
docstring for exactly what is and is not proved here. -/
theorem shoutFloor_g_strictMonoOn {r q σ : ℝ} (hrq : r ≤ q) (hσ : 0 < σ) :
    StrictMonoOn (fun t ↦ Real.exp (q * t) * shoutFloorAtmPut r q σ t) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (shoutFloor_g_continuousOn hσ) fun τ hτ ↦ ?_
  rw [interior_Ioi] at hτ
  rw [(hasDerivAt_shoutFloor_g hσ hτ).deriv]
  exact shoutFloor_discriminant_pos hrq hσ hτ

end MathFinLib
