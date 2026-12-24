/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Models.BlackScholes.PDE

/-! # Black's normalized call in log-moneyness and total variance

The formula `blackForm k w` is the call value per unit of forward at log-moneyness
`k = log (K/F)` and positive total variance `w`. The canonical value is the
European call under the standard-normal model. The density cancellation is
shared by the implied-smile and model-free surface developments.

## Main definitions

* `dpl` and `dmi`: the two standardized normal arguments in total-variance coordinates.
* `blackForm`: the forward-normalized Black formula.

## Main results

* `exp_mul_pdf_dmi`: the density identity at positive total variance.
* `bsCallPrice_eq_blackForm`: equality with the canonical Black–Scholes price.
* `totalVarianceCall_eq_blackForm`: the same equality at a supplied total variance.

## References

* [F. Black, *The Pricing of Commodity Contracts*][Black1976].
* [J. Gatheral, *The Volatility Surface*][Gatheral2006], §3.

## Tags

Black formula, forward moneyness, total variance, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

/-- **`d₁` in log-moneyness coordinates**: `d₁ = −(k / v − v / 2)` with `k = log (K / S) − rT`
and `v = σ√T`. -/
lemma bsd1_eq_neg_sub (S K r : ℝ) {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 < T) :
    bsd1 S K r σ T = -((Real.log (K / S) - r * T) / (σ * √T) - σ * √T / 2) := by
  have hlog : Real.log (S / K) = -Real.log (K / S) := by rw [← Real.log_inv, inv_div]
  have hs : √T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  rw [bsd1, hlog]
  field_simp
  rw [Real.sq_sqrt hT.le]
  ring

end MathFinLib

namespace MathFinLib.ForwardSmile

open ProbabilityTheory Real

/-- The upper standardized normal argument in `(k, w)` coordinates:
`d₊ = (−k + w/2)/√w` (this is `bsd1 F (F·e^k) 0 σ̃ T` at `w = σ̃²T`). -/
noncomputable def dpl (k w : ℝ) : ℝ := (-k + w / 2) / Real.sqrt w

/-- The lower standardized normal argument: `d₋ = (−k − w/2)/√w`. -/
noncomputable def dmi (k w : ℝ) : ℝ := (-k - w / 2) / Real.sqrt w

/-- `d₊ = −k/√w + √w/2`: the form in which `d₊` is written when `w` is a squared root variance
(for `w ≤ 0` both sides are `0`, as `√w = 0`). -/
theorem dpl_eq (k w : ℝ) : dpl k w = -k / Real.sqrt w + Real.sqrt w / 2 := by
  rw [dpl, add_div, div_right_comm, Real.div_sqrt]

/-- `d₋ = −k/√w − √w/2`, as `dpl_eq`. -/
theorem dmi_eq (k w : ℝ) : dmi k w = -k / Real.sqrt w - Real.sqrt w / 2 := by
  rw [dmi, sub_div, div_right_comm, Real.div_sqrt]

/-- The Black-76 call normalized by the forward: `c(k,w) = Φ(d₊) − e^k·Φ(d₋)`,
the zero-rates `bsCallFormula` in `(k, w)` coordinates. -/
noncomputable def blackForm (k w : ℝ) : ℝ := Phi (dpl k w) - Real.exp k * Phi (dmi k w)

/-- **Density cancellation at zero rates**: `e^k·ϕ(d₋) = ϕ(d₊)` in `(k,w)`
coordinates — the k-form of the `bs_identity` at zero rates. It is
used in the strike and variance derivatives of the normalized call. -/
theorem exp_mul_pdf_dmi {k w : ℝ} (hw : 0 < w) :
    Real.exp k * gaussianPDFReal 0 1 (dmi k w) = gaussianPDFReal 0 1 (dpl k w) := by
  have hsq : dpl k w ^ 2 - dmi k w ^ 2 = -(2 * k) := by
    have hnum : (-k + w / 2) ^ 2 - (-k - w / 2) ^ 2 = -(2 * k) * w := by ring
    have h1 : dpl k w ^ 2 = (-k + w / 2) ^ 2 / w := by
      unfold dpl
      rw [show ((-k + w / 2) / Real.sqrt w) ^ 2 = (-k + w / 2) ^ 2 / Real.sqrt w ^ 2 from by
          ring, Real.sq_sqrt hw.le]
    have h2 : dmi k w ^ 2 = (-k - w / 2) ^ 2 / w := by
      unfold dmi
      rw [show ((-k - w / 2) / Real.sqrt w) ^ 2 = (-k - w / 2) ^ 2 / Real.sqrt w ^ 2 from by
          ring, Real.sq_sqrt hw.le]
    rw [h1, h2, ← sub_div, hnum]
    field_simp [hw.ne']
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [← mul_assoc, mul_comm (Real.exp k) (Real.sqrt (2 * π))⁻¹, mul_assoc,
    ← Real.exp_add,
    show k + -(dmi k w) ^ 2 / 2 = -(dpl k w) ^ 2 / 2 from by linarith [hsq]]

/-- **`d₁` in `(k, w)` coordinates**: at zero rates and strike `K = F·e^k`, `bsd1` is the upper
standardized normal argument `d₊(k, σ²T)` (the case `r = 0` of `bsd1_eq_neg_sub`). -/
theorem bsd1_eq_dpl {F k σ T : ℝ} (hF : F ≠ 0) (hσ : 0 < σ) (hT : 0 < T) :
    bsd1 F (F * Real.exp k) 0 σ T = dpl k (σ ^ 2 * T) := by
  have hv : 0 < σ * Real.sqrt T := mul_pos hσ (Real.sqrt_pos.2 hT)
  rw [bsd1_eq_neg_sub F (F * Real.exp k) 0 hσ.ne' hT, mul_div_cancel_left₀ _ hF, Real.log_exp,
    dpl, show σ ^ 2 * T = (σ * Real.sqrt T) ^ 2 by rw [mul_pow, Real.sq_sqrt hT.le],
    Real.sqrt_sq hv.le]
  field_simp
  ring

/-- At positive forward, volatility and maturity the canonical zero-rate call
is the forward times the Black form in log-moneyness and total variance. -/
theorem bsCallPrice_eq_blackForm {F k σ T : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < T) :
    bsCallPrice (F * Real.exp k) 0 σ F T = F * blackForm k (σ ^ 2 * T) := by
  rw [bsCallPrice_eq_formula hF (mul_pos hF (Real.exp_pos _)) hσ hT]
  have hne : σ * Real.sqrt T ≠ 0 :=
    mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr hT).ne'
  have hsplit : Real.sqrt (σ ^ 2 * T)
      = σ * Real.sqrt T := by
    rw [Real.sqrt_mul (sq_nonneg _) T, Real.sqrt_sq hσ.le]
  have hbsd1 : bsd1 F (F * Real.exp k) 0 (σ) T
      = dpl k (σ ^ 2 * T) := bsd1_eq_dpl hF.ne' hσ hT
  have hbsd2 : bsd2 F (F * Real.exp k) 0 (σ) T
      = dmi k (σ ^ 2 * T) := by
    unfold bsd2
    rw [hbsd1]
    unfold dmi dpl
    rw [hsplit]
    field_simp [hne]
    rw [Real.sq_sqrt hT.le]
    ring
  unfold bsCallFormula blackForm
  rw [hbsd1, hbsd2]
  norm_num [Real.exp_neg, Real.exp_zero]
  ring

/-- The canonical strike value at positive total variance equals the normalized Black form. -/
theorem totalVarianceCall_eq_blackForm {F k w : ℝ} (hF : 0 < F) (hw : 0 < w) :
    totalVarianceCall (F * Real.exp k) F w = F * blackForm k w := by
  unfold totalVarianceCall
  rw [bsCallPrice_eq_blackForm hF (Real.sqrt_pos.2 hw) one_pos,
    mul_one, Real.sq_sqrt hw.le]

end MathFinLib.ForwardSmile
