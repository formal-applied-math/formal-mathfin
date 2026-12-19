/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.PDE
public import MathFin.Models.BlackScholes.StrikeGreeks
public import MathFin.Models.BlackScholes.Market
public import MathFin.Probability.Gaussian.GaussianMoments

/-!
# The Gocsei-Sahel spot/strike proxy for a discrete dividend, first order

A stock paying a cash dividend `C` at a date `t` before the option's maturity `T` has no
closed-form price in the piecewise-lognormal model, because the model's price as a function
of `C` is not the Black-Scholes formula at an adjusted spot. Gocsei-Sahel (arXiv:1008.3880)
construct a proxy that is: `Call_BS(S₀ + aC, K + bC)`, with the first-order coefficients
`a`, `b` fixed by two conditions at `C = 0`. This file states that construction as
formulas on the library's closed form and proves, at first order:

* the **smoothed delta**: the spot derivative `Φ(d₁)`, averaged over a lognormal factor on
  the spot, is `Φ` of the shifted quotient (`integral_Phi_bsd1_mul_exp_gaussianReal`), the
  un-weighted twin of the call smoothing `integral_bsCallFormula_mul_exp_gaussianReal`
  (whose spot derivative carries an extra `e^G`), built on the smoothing of `Φ` over a
  Gaussian (`integral_Phi_smul_add_gaussianReal`);
* the **first dividend sensitivity**: the discounted Gaussian smoothing of the call at the
  shifted spot `S e^G − C` over the pre-dividend log factor `G ∼ N((r − σ²/2)t, σ²t)` — the
  one-dividend recursion step of the paper's eq. (13) — has derivative in `C` at zero
  `−e^{−rt} Φ(d₁ − σt/√T)` (`gsDividendSensitivity`), the smoothed delta times the
  one-period discount;
* the **2×2 system and its solution**: the coefficients `gsProxyCoefA`, `gsProxyCoefB`
  satisfy the delta-matching equation `Φ(d₁)a − e^{−rT}Φ(d₂)b = −e^{−rt}Φ(d(t))` and the
  parity equation `a − e^{−rT}b = −e^{−rt}`, and are the unique pair that does
  (`gsProxyCoef_solve`, `gsProxyCoef_unique`);
* the **parity constraint**: the proxy's call-put parity reads
  `Call_BS(S*, K*) − Put_BS(S*, K*) = S* − K*e^{−rT}` (`bsPutFormula_eq_bsCallFormula`), so
  the linear spot/strike adjustment satisfies the dividend-adjusted parity
  `S* − K*e^{−rT} = S₀ − K e^{−rT} − C e^{−rt}` exactly when the coefficients satisfy the
  parity equation (`gsProxyCoef_parity`);
* the **market price**: in the Black-Scholes market, the call contract at the adjusted spot
  `S₀ + aC` and strike `K + bC` has dividend-derivative `Φ(d₁)a − e^{−rT}Φ(d₂)b`
  (`marketPrice_gsProxy`), which under the delta-matching equation is the dividend
  sensitivity (`spotStrikeProxy_firstOrder`);
* the **shifted lognormal** of the paper's moment-matching method: with unit-mean factor
  `e^X`, `X ∼ N(−v/2, v)`, the moments of `λ + M e^X` are `λ + M`, `λ² + 2λM + M² e^v`,
  `λ³ + 3λ²M + 3λM²e^v + M³e^{3v}` (`shiftedLognormal_moments`).

The derivative of the recursion step is proved on the formula-level smoothing object; the
piecewise-lognormal price function itself, whose Taylor expansion at zero the paper derives
from it, is not formalized here. Second-order coefficients and sensitivities of order two
or more are out of scope.

## Main definitions

* `MathFin.gsD`: the shifted `d`, `d(t) = d₁ − σt/√T` — the paper's `d(Tᵢ)`.
* `MathFin.gsProxyCoefA`, `MathFin.gsProxyCoefB`: the first-order spot and strike
  coefficients.

## Main results

* `MathFin.integral_Phi_smul_add_gaussianReal`: `𝔼[Φ(μ + sX)] = Φ((μ + sm)/√(1 + s²v))` for
  `X ∼ N(m, v)`.
* `MathFin.integral_Phi_bsd1_mul_exp_gaussianReal`: the smoothed delta.
* `MathFin.gsDividendSensitivity`: the first dividend sensitivity, as the derivative of the
  recursion step.
* `MathFin.gsProxyCoef_solve`: the closed-form coefficients solve the 2×2 system.
* `MathFin.gsProxyCoef_unique`: the 2×2 system has a unique solution.
* `MathFin.gsProxyCoef_parity`: the parity constraint on the linear adjustment.
* `MathFin.marketPrice_gsProxy`, `MathFin.spotStrikeProxy_firstOrder`: the proxy as a
  market price, and its first-order dividend sensitivity.
* `MathFin.shiftedLognormal_moments`: the three moments of the moment-matching proxy.

## References

* [A. Gocsei, F. Sahel, *Analysis of the sensitivity to discrete dividends: A new approach
  for pricing vanillas*][GocseiSahel2010], §2.1-3.2 (the proxy and the 2×2 system, eqs.
  (4)-(10)), Proposition A.1 and eq. (13) (the recursion step and the smoothing of the
  sensitivities).

## Tags

discrete dividends, spot/strike adjustment, dividend sensitivity, Gaussian smoothing,
shifted lognormal, moment matching, put-call parity, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### The shifted `d` and the first-order coefficients -/

/-- The **Gocsei-Sahel shifted `d`** at the dividend date `t`: the Black-Scholes `d₁`
minus `σ·t/√T` — the paper's `d(Tᵢ)` of the linear system after eq. (10). It is the `d₁`
of the spot `S e^{−σ²t}`, and `Φ` of it is the smoothed delta at the pre-dividend log
variance `σ²t` (`integral_Phi_bsd1_mul_exp_gaussianReal`). -/
noncomputable def gsD (S K r σ T t : ℝ) : ℝ :=
  bsd1 S K r σ T - σ * t / Real.sqrt T

/-- The **first-order spot coefficient** `a`: the spot is adjusted by `a·C` for a dividend
`C`. Closed form from the paper's linear system after eq. (10); the denominator
`Φ(d₁) − Φ(d₂)` is positive for `0 < σ` and `0 < T` (`gsPhiDenom_pos`). -/
noncomputable def gsProxyCoefA (S K r σ T t : ℝ) : ℝ :=
  -rexp (-r * t) * ((Phi (gsD S K r σ T t) - Phi (bsd2 S K r σ T))
    / (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)))

/-- The **first-order strike coefficient** `b`: the strike is adjusted by `b·C`. -/
noncomputable def gsProxyCoefB (S K r σ T t : ℝ) : ℝ :=
  rexp (r * (T - t)) * ((Phi (bsd1 S K r σ T) - Phi (gsD S K r σ T t))
    / (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)))

/-- The denominator `Φ(d₁) − Φ(d₂)` is positive for positive volatility and maturity:
`d₁ − d₂ = σ√T > 0` and `Φ` is strictly increasing. -/
theorem gsPhiDenom_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (S K r : ℝ) :
    0 < Phi (bsd1 S K r σ τ) - Phi (bsd2 S K r σ τ) := by
  have hd : bsd2 S K r σ τ < bsd1 S K r σ τ := by
    unfold bsd2
    have : 0 < σ * Real.sqrt τ := mul_pos hσ (Real.sqrt_pos.2 hτ)
    linarith
  exact sub_pos.2 (strictMono_Phi hd)

/-! ### The 2×2 system and its solution -/

/-- **The first-order coefficients solve the 2×2 system** of the Gocsei-Sahel construction:
the delta-matching equation `Φ(d₁)a − e^{−rT}Φ(d₂)b = −e^{−rt}Φ(d(t))` — the proxy's
dividend-derivative equals the first dividend sensitivity — and the parity equation
`a − e^{−rT}b = −e^{−rt}` — the derivative of the dividend-adjusted put-call parity. -/
theorem gsProxyCoef_solve {S K r σ T t : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Phi (bsd1 S K r σ T) * gsProxyCoefA S K r σ T t
        - rexp (-r * T) * Phi (bsd2 S K r σ T) * gsProxyCoefB S K r σ T t
      = -rexp (-r * t) * Phi (gsD S K r σ T t)
    ∧ gsProxyCoefA S K r σ T t - rexp (-r * T) * gsProxyCoefB S K r σ T t
      = -rexp (-r * t) := by
  have hq2 : rexp (-(r * T)) * rexp (r * (T - t)) = rexp (-(r * t)) := by
    rw [← Real.exp_add]
    have hz : -(r * T) + (r * (T - t)) = -(r * t) := by ring
    rw [hz]
  have hq3 : ∀ c X : ℝ, c * rexp (-(r * T)) * rexp (r * (T - t)) * X
      = c * rexp (-(r * t)) * X := by
    intro c X
    rw [mul_assoc c (rexp (-(r * T))) (rexp (r * (T - t))), hq2]
  have hdpos := gsPhiDenom_pos (S := S) (K := K) (r := r) hσ hT
  constructor
  · unfold gsProxyCoefA gsProxyCoefB
    have hd0 : Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T) ≠ 0 := ne_of_gt hdpos
    field_simp
    simp only [hq3]
    ring
  · unfold gsProxyCoefA gsProxyCoefB
    have hd0 : Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T) ≠ 0 := ne_of_gt hdpos
    field_simp
    simp only [hq2]
    ring

/-- **The 2×2 system has a unique solution**: two pairs satisfying the delta-matching and
parity equations of `gsProxyCoef_solve` agree. The system matrix's determinant is
`e^{−rT}(Φ(d₁) − Φ(d₂))`, nonzero by `gsPhiDenom_pos`. -/
theorem gsProxyCoef_unique {S K r σ T t : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {a b a' b' : ℝ}
    (h1 : Phi (bsd1 S K r σ T) * a - rexp (-r * T) * Phi (bsd2 S K r σ T) * b
      = -rexp (-r * t) * Phi (gsD S K r σ T t))
    (h2 : a - rexp (-r * T) * b = -rexp (-r * t))
    (h1' : Phi (bsd1 S K r σ T) * a' - rexp (-r * T) * Phi (bsd2 S K r σ T) * b'
      = -rexp (-r * t) * Phi (gsD S K r σ T t))
    (h2' : a' - rexp (-r * T) * b' = -rexp (-r * t)) :
    a = a' ∧ b = b' := by
  have hden := gsPhiDenom_pos (S := S) (K := K) (r := r) hσ hT
  have hEden : rexp (-r * T) * (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)) ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero (-r * T)) (ne_of_gt hden)
  have ha : a = -rexp (-r * t) + rexp (-r * T) * b := by linarith
  have ha' : a' = -rexp (-r * t) + rexp (-r * T) * b' := by linarith
  rw [ha] at h1
  rw [ha'] at h1'
  have hb : rexp (-r * T) * (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)) * b
      = rexp (-r * t) * (Phi (bsd1 S K r σ T) - Phi (gsD S K r σ T t)) := by
    linear_combination h1
  have hb' : rexp (-r * T) * (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)) * b'
      = rexp (-r * t) * (Phi (bsd1 S K r σ T) - Phi (gsD S K r σ T t)) := by
    linear_combination h1'
  have hbb : b = b' := by
    have hdiff : rexp (-r * T) * (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)) * (b - b') = 0 :=
      by linear_combination hb - hb'
    have h0 : b - b' = 0 := (mul_eq_zero.mp hdiff).resolve_left hEden
    linarith
  constructor
  · rw [ha, ha', hbb]
  · exact hbb

/-! ### The parity constraint -/

/-- **The parity constraint**: the linear spot/strike adjustment satisfies the
dividend-adjusted put-call parity — the adjusted difference `S* − K*e^{−rT}` equals the
dividend-adjusted `S₀ − Ke^{−rT} − Ce^{−rt}` for every dividend `C`, where `S* = S₀ + aC`
and `K* = K + bC` — exactly when the coefficients satisfy the parity equation
`a − e^{−rT}b = −e^{−rt}`. The proxy's call-put parity itself is an identity of the closed
form at every spot and strike (`bsPutFormula_eq_bsCallFormula`); this equation is what pins
the `C`-coefficient of the adjusted parity's right side. -/
theorem gsProxyCoef_parity {S₀ K r T t a b : ℝ} :
    (a - rexp (-r * T) * b = -rexp (-r * t)) ↔
    ∀ C : ℝ, (S₀ + a * C) - (K + b * C) * rexp (-r * T)
      = S₀ - K * rexp (-r * T) - C * rexp (-r * t) := by
  constructor
  · intro h C
    linear_combination C * h
  · intro h
    have h1 := h 1
    simp only [one_mul] at h1
    linear_combination h1

/-! ### The shifted lognormal of the moment-matching method -/

/-- **The shifted lognormal of the moment-matching method** (paper §2, the first method
reviewed): with the unit-mean lognormal factor `e^X`, `X ∼ N(−v/2, v)` — the paper's
`λ + M·exp(−σ'²t/2 + σ'W_t)` at `v = σ'²t` — the moments of `λ + M e^X` are `λ + M`,
`λ² + 2λM + M²e^v` and `λ³ + 3λ²M + 3λM²e^v + M³e^{3v}`. The three parameters `λ, M, σ'`
are calibrated so that these match the first three moments of the dividend-paying stock;
the matching needs those stock moments, which the piecewise-lognormal model does not give
in closed form. -/
theorem shiftedLognormal_moments (lam M : ℝ) (v : ℝ≥0) :
    ∫ x, lam + M * rexp x ∂(gaussianReal (-v / 2) v) = lam + M
    ∧ ∫ x, (lam + M * rexp x) ^ 2 ∂(gaussianReal (-v / 2) v)
        = lam ^ 2 + 2 * lam * M + M ^ 2 * rexp v
    ∧ ∫ x, (lam + M * rexp x) ^ 3 ∂(gaussianReal (-v / 2) v)
        = lam ^ 3 + 3 * lam ^ 2 * M + 3 * lam * M ^ 2 * rexp v + M ^ 3 * rexp (3 * v) := by
  have hE0 : ∫ x, Real.exp ((1:ℝ) * x) ∂(gaussianReal (-v / 2) v) = 1 := by
    rw [integral_exp_mul_gaussianReal]
    have hz : (-(v:ℝ) / 2) * 1 + (v:ℝ) * 1 ^ 2 / 2 = 0 := by ring
    rw [hz, Real.exp_zero]
  have hE2 : ∫ x, Real.exp ((2:ℝ) * x) ∂(gaussianReal (-v / 2) v) = rexp v := by
    rw [integral_exp_mul_gaussianReal]
    have hz : (-(v:ℝ) / 2) * 2 + (v:ℝ) * 2 ^ 2 / 2 = v := by ring
    rw [hz]
  have hE3 : ∫ x, Real.exp ((3:ℝ) * x) ∂(gaussianReal (-v / 2) v) = rexp (3 * v) := by
    rw [integral_exp_mul_gaussianReal]
    have hz : (-(v:ℝ) / 2) * 3 + (v:ℝ) * 3 ^ 2 / 2 = 3 * v := by ring
    rw [hz]
  have hint : ∀ s : ℝ, Integrable (fun x : ℝ ↦ rexp (s * x)) (gaussianReal (-v / 2) v) :=
    fun s ↦ integrable_exp_mul_gaussianReal s
  have hsq2 : ∀ x : ℝ, rexp x ^ 2 = rexp ((2:ℝ) * x) := by
    intro x
    rw [sq, ← Real.exp_add]
    have hz : x + x = 2 * x := by ring
    rw [hz]
  have hcu3 : ∀ x : ℝ, rexp x ^ 3 = rexp ((3:ℝ) * x) := by
    intro x
    rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add]
    have hz : x + x + x = 3 * x := by ring
    rw [hz]
  constructor
  · have hfun : ∫ x, lam + M * rexp x ∂(gaussianReal (-v / 2) v)
        = ∫ x, ((fun _ : ℝ ↦ lam) + (fun x : ℝ ↦ M * rexp ((1:ℝ) * x))) x
          ∂(gaussianReal (-v / 2) v) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply, one_mul]
    rw [hfun]
    refine Eq.trans (integral_add (integrable_const lam) ((hint 1).const_mul M)) ?_
    rw [integral_const, probReal_univ, one_smul, integral_const_mul, hE0]
    ring
  constructor
  · have hfun : ∫ x, (lam + M * rexp x) ^ 2 ∂(gaussianReal (-v / 2) v)
        = ∫ x, lam ^ 2 + (2 * lam * M * rexp ((1:ℝ) * x) + M ^ 2 * rexp ((2:ℝ) * x))
          ∂(gaussianReal (-v / 2) v) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      beta_reduce
      have hpt0 : (lam + M * rexp x) ^ 2
          = lam ^ 2 + (2 * lam * M * rexp x + M ^ 2 * rexp x ^ 2) := by
        rw [sq]; ring
      rw [hpt0, hsq2 x, one_mul]
    calc ∫ x, (lam + M * rexp x) ^ 2 ∂(gaussianReal (-v / 2) v)
        = ∫ x, lam ^ 2 + (2 * lam * M * rexp ((1:ℝ) * x) + M ^ 2 * rexp ((2:ℝ) * x))
          ∂(gaussianReal (-v / 2) v) := hfun
      _ = ∫ x, lam ^ 2 ∂(gaussianReal (-v / 2) v)
            + ∫ x, 2 * lam * M * rexp ((1:ℝ) * x) + M ^ 2 * rexp ((2:ℝ) * x)
              ∂(gaussianReal (-v / 2) v) :=
          integral_add (integrable_const (lam ^ 2))
            (Integrable.add ((hint 1).const_mul (2 * lam * M)) ((hint 2).const_mul (M ^ 2)))
      _ = lam ^ 2 + 2 * lam * M + M ^ 2 * rexp v := by
          rw [integral_const, probReal_univ, one_smul, integral_add
              ((hint 1).const_mul (2 * lam * M)) ((hint 2).const_mul (M ^ 2)),
            integral_const_mul, integral_const_mul, hE0, hE2]
          ring
  · have hfun : ∫ x, (lam + M * rexp x) ^ 3 ∂(gaussianReal (-v / 2) v)
        = ∫ x, lam ^ 3 + (3 * lam ^ 2 * M * rexp ((1:ℝ) * x)
            + (3 * lam * M ^ 2 * rexp ((2:ℝ) * x) + M ^ 3 * rexp ((3:ℝ) * x)))
          ∂(gaussianReal (-v / 2) v) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      beta_reduce
      have hpt0 : (lam + M * rexp x) ^ 3 = lam ^ 3
          + (3 * lam ^ 2 * M * rexp x
            + (3 * lam * M ^ 2 * rexp x ^ 2 + M ^ 3 * rexp x ^ 3)) := by
        rw [pow_succ, sq]; ring
      rw [hpt0, hsq2 x, hcu3 x, one_mul]
    have h1c := (hint 1).const_mul (3 * lam ^ 2 * M)
    have h2c := (hint 2).const_mul (3 * lam * M ^ 2)
    have h3c := (hint 3).const_mul (M ^ 3)
    have h23c : Integrable (fun x : ℝ ↦ 3 * lam * M ^ 2 * rexp ((2:ℝ) * x)
        + M ^ 3 * rexp ((3:ℝ) * x)) (gaussianReal (-v / 2) v) :=
      (Integrable.add h2c h3c).congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply])
    have h123c : Integrable (fun x : ℝ ↦ 3 * lam ^ 2 * M * rexp ((1:ℝ) * x)
        + (3 * lam * M ^ 2 * rexp ((2:ℝ) * x) + M ^ 3 * rexp ((3:ℝ) * x)))
        (gaussianReal (-v / 2) v) :=
      (Integrable.add h1c h23c).congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply])
    calc ∫ x, (lam + M * rexp x) ^ 3 ∂(gaussianReal (-v / 2) v)
        = ∫ x, lam ^ 3 + (3 * lam ^ 2 * M * rexp ((1:ℝ) * x)
            + (3 * lam * M ^ 2 * rexp ((2:ℝ) * x) + M ^ 3 * rexp ((3:ℝ) * x)))
          ∂(gaussianReal (-v / 2) v) := hfun
      _ = ∫ x, lam ^ 3 ∂(gaussianReal (-v / 2) v)
            + ∫ x, 3 * lam ^ 2 * M * rexp ((1:ℝ) * x)
                + (3 * lam * M ^ 2 * rexp ((2:ℝ) * x) + M ^ 3 * rexp ((3:ℝ) * x))
              ∂(gaussianReal (-v / 2) v) :=
          integral_add (integrable_const (lam ^ 3)) h123c
      _ = lam ^ 3 + 3 * lam ^ 2 * M + 3 * lam * M ^ 2 * rexp v + M ^ 3 * rexp (3 * v) := by
          rw [integral_const, probReal_univ, one_smul, integral_add h1c h23c,
            integral_add h2c h3c, integral_const_mul, integral_const_mul, integral_const_mul,
            hE0, hE2, hE3]
          ring

end MathFin
