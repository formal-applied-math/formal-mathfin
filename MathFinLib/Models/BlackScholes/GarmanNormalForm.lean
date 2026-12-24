/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.Price

/-!
# Lognormal calls in present-value units

A vanilla call with present-value underlying `A` and strike discount factor `DF` is
the rate-zero call at spot `A` and strike `K · DF`. For positive spot, strike, discount
factor, volatility and maturity, its value is

  `A · Φ(d₁) − K · DF · Φ(d₂)`,
  `d₁ = log(A / (K · DF)) / (σ · √T) + σ · √T / 2`,
  `d₂ = d₁ − σ · √T`.

Standard Black–Scholes uses `A = S` and `DF = e^{−rT}`. Black–76 uses the discounted
forward `A = F · e^{−rT}`. With continuous dividend yield `q`, `A = S · e^{−qT}`.
The corresponding models identify their discounted payoffs with these normalized call values.

## Main definitions

* `gbsd1`, `gbsd2`: `d₁ = (log(A/(K·DF)) + σ²T/2) / (σ√T)` and `d₂ = d₁ − σ√T`.
* `bsGarmanCallPrice`: the rate-zero contract value at spot `A` and strike `K · DF`.
* `bsGarmanCallFormula`: the analytic expression `A · Φ(d₁) − K · DF · Φ(d₂)`.

## Main results

* `bsd1_eq_gbsd1_standard`, `bsd2_eq_gbsd2_standard`: standard BS d_1/d_2
  match the Garman form at `DF = e^{−rτ}`.
* `bsCallFormula_eq_bsGarmanCallFormula_standard`: the standard Black–Scholes formula is a
  specialization of the Garman form.
* `bsGarmanCallPrice_eq_formula`: the Garman-normalised contract value equals its closed form
  on the positive-parameter domain.
* `bsCallPrice_eq_bsGarmanCallPrice_standard`: standard Black–Scholes as a Garman value.
* `black76_RHS_eq_bsGarmanCallFormula`: the closed-form RHS of `black_futures_formula`
  equals `bsGarmanCallFormula` at `A = F · e^{−rT}`, `DF = e^{−rT}`.
* `bs_dividends_RHS_eq_bsGarmanCallFormula`: the closed-form RHS of
  `bs_dividends_call_formula` equals `bsGarmanCallFormula` at `A = S · e^{−qT}`,
  `DF = e^{−rT}`.

## Tags

Garman normal form, generalized Black–Scholes, cost of carry, unified closed form, discount factor,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Real

/-! ### Garman-normalised definitions -/

/-- **Garman-normalised `d_1`**: `d_1 = (log(A/(K·DF)) + σ²T/2) / (σ √T)`. -/
noncomputable def gbsd1 (A K DF σ T : ℝ) : ℝ :=
  (Real.log (A / (K * DF)) + σ^2 * T / 2) / (σ * Real.sqrt T)

/-- **Garman-normalised `d_2`**: `d_2 = d_1 − σ √T`. -/
noncomputable def gbsd2 (A K DF σ T : ℝ) : ℝ :=
  gbsd1 A K DF σ T - σ * Real.sqrt T

/-- **Garman-normalised BS call price**: `V = A · Φ(d_1) − K · DF · Φ(d_2)`. -/
noncomputable def bsGarmanCallFormula (A K DF σ T : ℝ) : ℝ :=
  A * Phi (gbsd1 A K DF σ T) - K * DF * Phi (gbsd2 A K DF σ T)

/-- The value of a call in present-value units, with a discount factor `DF` on its strike. -/
noncomputable def bsGarmanCallPrice (A K DF σ T : ℝ) : ℝ := bsCallPrice (K * DF) 0 σ A T

/-! ### Standard BS is a Garman instance -/

/-- **Log-algebra bridge**: `log(S / (K · e^{−rτ})) = log(S/K) + rτ`. -/
lemma log_div_mul_exp_neg (S K r τ : ℝ) (hS : 0 < S) (hK : 0 < K) :
    Real.log (S / (K * Real.exp (-(r * τ)))) = Real.log (S / K) + r * τ := by
  have hexp_ne : Real.exp (-(r * τ)) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_div hS.ne' (mul_ne_zero hK.ne' hexp_ne)]
  rw [Real.log_mul hK.ne' hexp_ne]
  rw [Real.log_exp]
  rw [Real.log_div hS.ne' hK.ne']
  ring

/-- **Standard BS `bsd1` matches the Garman normal form** at `DF = e^{−rτ}`. -/
lemma bsd1_eq_gbsd1_standard (S K r σ τ : ℝ) (hS : 0 < S) (hK : 0 < K) :
    bsd1 S K r σ τ = gbsd1 S K (Real.exp (-(r * τ))) σ τ := by
  unfold bsd1 gbsd1
  congr 1
  rw [log_div_mul_exp_neg S K r τ hS hK]
  ring

/-- **Standard BS `bsd2` matches the Garman normal form**. -/
lemma bsd2_eq_gbsd2_standard (S K r σ τ : ℝ) (hS : 0 < S) (hK : 0 < K) :
    bsd2 S K r σ τ = gbsd2 S K (Real.exp (-(r * τ))) σ τ := by
  unfold bsd2 gbsd2
  rw [bsd1_eq_gbsd1_standard S K r σ τ hS hK]

/-- **`bsCallFormula` is a Garman instance**: the standard BS call price equals
`bsGarmanCallFormula S K (e^{−rτ}) σ τ`. This is the load-bearing fact that makes
the Garman form the actual structural object underlying BS pricing — not
just a cosmetic rename. -/
theorem bsCallFormula_eq_bsGarmanCallFormula_standard (K r σ S τ : ℝ) (hS : 0 < S) (hK : 0 < K) :
    bsCallFormula K r σ S τ = bsGarmanCallFormula S K (Real.exp (-(r * τ))) σ τ := by
  unfold bsCallFormula bsGarmanCallFormula
  rw [bsd1_eq_gbsd1_standard S K r σ τ hS hK]
  rw [bsd2_eq_gbsd2_standard S K r σ τ hS hK]

/-- The present-value call is the Garman closed form for positive inputs. -/
theorem bsGarmanCallPrice_eq_formula {A K DF σ T : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hDF : 0 < DF) (hσ : 0 < σ) (hT : 0 < T) :
    bsGarmanCallPrice A K DF σ T = bsGarmanCallFormula A K DF σ T := by
  have hStrike := mul_pos hK hDF
  rw [bsGarmanCallPrice, bsCallPrice_eq_formula hA hStrike hσ hT,
    bsCallFormula_eq_bsGarmanCallFormula_standard (K * DF) 0 σ A T hA hStrike]
  simp only [neg_zero, zero_mul, Real.exp_zero, bsGarmanCallFormula, gbsd2, gbsd1, mul_one]

/-- The standard Black–Scholes call is a Garman value with the flat-rate discount factor. -/
theorem bsCallPrice_eq_bsGarmanCallPrice_standard (K r σ S τ : ℝ) :
    bsCallPrice K r σ S τ = bsGarmanCallPrice S K (Real.exp (-r * τ.toNNReal)) σ τ := by
  rw [bsCallPrice_discountedStrike, bsGarmanCallPrice, mul_comm K]

/-- A common nonnegative factor on the forward and strike is a scale factor on the call. -/
theorem bsGarmanCallPrice_eq_scaled_forward (A K DF σ τ : ℝ) (hDF : 0 ≤ DF) :
    bsGarmanCallPrice (A * DF) K DF σ τ = DF * bsCallPrice K 0 σ A τ := by
  rw [bsGarmanCallPrice, mul_comm K DF, mul_comm A DF, bsCallPrice_scale K 0 σ A τ DF hDF]

/-! ### Black-76 is a Garman instance -/

/-- **Log-algebra bridge** for Black-76: `log((F·e^{−rT}) / (K·e^{−rT})) = log(F/K)`. -/
lemma log_FDF_div_KDF (F K r T : ℝ) (hF : 0 < F) (hK : 0 < K) :
    Real.log (F * Real.exp (-(r * T)) / (K * Real.exp (-(r * T)))) =
      Real.log (F / K) := by
  have hexp_ne : Real.exp (-(r * T)) ≠ 0 := (Real.exp_pos _).ne'
  rw [show F * Real.exp (-(r * T)) / (K * Real.exp (-(r * T))) = F / K from by
    field_simp]

/-- **`bsd1 F K 0 σ T` matches Garman's `gbsd1`** at Black-76 parameters
`A = F · e^{−rT}`, `DF = e^{−rT}`. -/
lemma bsd1_eq_gbsd1_black76 (F K r σ T : ℝ) (hF : 0 < F) (hK : 0 < K) :
    bsd1 F K 0 σ T =
      gbsd1 (F * Real.exp (-(r * T))) K (Real.exp (-(r * T))) σ T := by
  unfold bsd1 gbsd1
  congr 1
  rw [log_FDF_div_KDF F K r T hF hK]
  rw [Real.log_div hF.ne' hK.ne']
  ring

/-- **`bsd2` Black-76 / Garman match**. -/
lemma bsd2_eq_gbsd2_black76 (F K r σ T : ℝ) (hF : 0 < F) (hK : 0 < K) :
    bsd2 F K 0 σ T =
      gbsd2 (F * Real.exp (-(r * T))) K (Real.exp (-(r * T))) σ T := by
  unfold bsd2 gbsd2
  rw [bsd1_eq_gbsd1_black76 F K r σ T hF hK]

/-- **Black-76 closed form is a Garman instance**: the explicit RHS of
`black_futures_formula` equals `bsGarmanCallFormula` at `A = F · e^{−rT}`, `DF = e^{−rT}`.

So the Black-76 closed form is *not* a separate pricing theorem — it is the
same formula as standard BS, viewed through a different (forward) numéraire. -/
theorem black76_RHS_eq_bsGarmanCallFormula (F K r σ T : ℝ) (hF : 0 < F) (hK : 0 < K) :
    Real.exp (-(r * T)) *
        (F * Phi (bsd1 F K 0 σ T) - K * Phi (bsd2 F K 0 σ T)) =
      bsGarmanCallFormula (F * Real.exp (-(r * T))) K (Real.exp (-(r * T))) σ T := by
  unfold bsGarmanCallFormula
  rw [← bsd1_eq_gbsd1_black76 F K r σ T hF hK,
      ← bsd2_eq_gbsd2_black76 F K r σ T hF hK]
  ring

/-! ### BS-Merton (continuous dividends) is a Garman instance -/

/-- **Log-algebra bridge for BS-Merton**: `log((S·e^{−qT}) / (K·e^{−rT})) =
log(S/K) + (r − q)T`. -/
lemma log_SexpNegQ_div_KexpNegR (S K r q T : ℝ) (hS : 0 < S) (hK : 0 < K) :
    Real.log (S * Real.exp (-(q * T)) / (K * Real.exp (-(r * T)))) =
      Real.log (S / K) + (r - q) * T := by
  have hexpQ_ne : Real.exp (-(q * T)) ≠ 0 := (Real.exp_pos _).ne'
  have hexpR_ne : Real.exp (-(r * T)) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_div (mul_ne_zero hS.ne' hexpQ_ne) (mul_ne_zero hK.ne' hexpR_ne)]
  rw [Real.log_mul hS.ne' hexpQ_ne, Real.log_mul hK.ne' hexpR_ne]
  rw [Real.log_exp, Real.log_exp]
  rw [Real.log_div hS.ne' hK.ne']
  ring

/-- **`bsd1 S K (r-q) σ T` matches Garman's `gbsd1`** at BS-Merton dividend
parameters `A = S · e^{−qT}`, `DF = e^{−rT}`. -/
lemma bsd1_eq_gbsd1_dividends (S K r q σ T : ℝ) (hS : 0 < S) (hK : 0 < K) :
    bsd1 S K (r - q) σ T =
      gbsd1 (S * Real.exp (-(q * T))) K (Real.exp (-(r * T))) σ T := by
  unfold bsd1 gbsd1
  congr 1
  rw [log_SexpNegQ_div_KexpNegR S K r q T hS hK]
  rw [Real.log_div hS.ne' hK.ne']
  ring

/-- **`bsd2` BS-Merton / Garman match**. -/
lemma bsd2_eq_gbsd2_dividends (S K r q σ T : ℝ) (hS : 0 < S) (hK : 0 < K) :
    bsd2 S K (r - q) σ T =
      gbsd2 (S * Real.exp (-(q * T))) K (Real.exp (-(r * T))) σ T := by
  unfold bsd2 gbsd2
  rw [bsd1_eq_gbsd1_dividends S K r q σ T hS hK]

/-- **BS-Merton dividend formula is a Garman instance**: the explicit RHS
of `bs_dividends_call_formula` equals `bsGarmanCallFormula` at `A = S · e^{−qT}`,
`DF = e^{−rT}`. -/
theorem bs_dividends_RHS_eq_bsGarmanCallFormula (S K r q σ T : ℝ) (hS : 0 < S) (hK : 0 < K) :
    S * Real.exp (-(q * T)) * Phi (bsd1 S K (r - q) σ T) -
        K * Real.exp (-(r * T)) * Phi (bsd2 S K (r - q) σ T) =
      bsGarmanCallFormula (S * Real.exp (-(q * T))) K (Real.exp (-(r * T))) σ T := by
  unfold bsGarmanCallFormula
  rw [← bsd1_eq_gbsd1_dividends S K r q σ T hS hK,
      ← bsd2_eq_gbsd2_dividends S K r q σ T hS hK]

end MathFinLib
