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
open scoped NNReal ENNReal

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


/-! ### Smoothing of `Φ` over a Gaussian -/

/-- The left-tail mass of a real Gaussian as `Φ` of the standardized endpoint: for a nonzero
variance `T`, `N(c, T)((-∞, b]) = Φ((b - c)/√T)`. -/
private lemma gaussianReal_Iic_eq_ofReal_Phi {T : ℝ≥0} (hT : T ≠ 0) (c b : ℝ) :
    gaussianReal c T (Set.Iic b) = ENNReal.ofReal (Phi ((b - c) / Real.sqrt T)) := by
  have hcompl : (Set.Ioi b)ᶜ = Set.Iic b := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iic, not_lt]
  have hA : gaussianReal c T (Set.Iic b) = 1 - gaussianReal c T (Set.Ioi b) := by
    rw [← hcompl, prob_compl_eq_one_sub measurableSet_Ioi]
  have hB : gaussianReal c T (Set.Ioi b) = ENNReal.ofReal (Phi ((c - b) / Real.sqrt T)) :=
    gaussianReal_Ioi_eq_ofReal_Phi hT c b
  have hflip : 1 - ENNReal.ofReal (Phi ((c - b) / Real.sqrt T))
      = ENNReal.ofReal (Phi ((b - c) / Real.sqrt T)) := by
    have hneg : -((c - b) / Real.sqrt T) = (b - c) / Real.sqrt T := by ring
    have hof : ENNReal.ofReal (1 - Phi ((c - b) / Real.sqrt T))
        = 1 - ENNReal.ofReal (Phi ((c - b) / Real.sqrt T)) := by
      rw [ENNReal.ofReal_sub 1 (Phi_nonneg _), ENNReal.ofReal_one]
    rw [← hof, ← Phi_neg ((c - b) / Real.sqrt T), hneg]
  rw [hA, hB, hflip]

/-- **Smoothing of the normal distribution function over a Gaussian**: for `X ∼ N(m, v)`,
`𝔼[Φ(μ + s·X)] = Φ((μ + s·m)/√(1 + s²v))`. In log space this is the composition of two
Gaussian laws — the step the dividend recursion performs at every integration, the
lognormal Chapman-Kolmogorov convolution behind the paper's eq. (14). -/
theorem integral_Phi_smul_add_gaussianReal (μ s m : ℝ) (v : ℝ≥0) :
    ∫ x, Phi (μ + s * x) ∂(gaussianReal m v)
      = Phi ((μ + s * m) / Real.sqrt (1 + s ^ 2 * v)) := by
  set Tw : ℝ≥0 := ⟨1 + s ^ 2 * (v : ℝ), by positivity⟩ with hTwdef
  set ν : Measure ℝ := gaussianReal m v
  -- the product space, with the `N(m, v)` coordinate first and the standard normal second
  have hY : HasLaw (fun ω : ℝ × ℝ ↦ ω.2) (gaussianReal 0 1) (ν.prod (gaussianReal 0 1)) :=
    measurePreserving_snd.hasLaw
  have hX : HasLaw (fun ω : ℝ × ℝ ↦ ω.1) ν (ν.prod (gaussianReal 0 1)) :=
    measurePreserving_fst.hasLaw
  -- the linear form `ω ↦ -s·ω.1 + ω.2` is `N(-s·m, 1 + s²v)`
  have hlin := (indepFun_prod (μ := ν) (ν := gaussianReal 0 1)
      (X := fun z : ℝ ↦ -s * z) (Y := fun z : ℝ ↦ z)
      (by fun_prop : Measurable fun z : ℝ ↦ -s * z) measurable_id).hasLaw_fun_add
      (gaussianReal_const_mul hX (-s)) hY
  rw [gaussianReal_conv_gaussianReal] at hlin
  -- `hlin : HasLaw (fun ω ↦ -s·ω.1 + ω.2) (gaussianReal (-s·m + 0) (⟨((-s)²)⟩ * v + 1)) (ν ×ᵖ N(0,1))`
  have hlaw : gaussianReal (-s * m + 0) (NNReal.mk ((-s) ^ 2) (sq_nonneg (-s)) * v + 1)
      = gaussianReal (-s * m) Tw := by
    rw [add_zero, hTwdef]
    exact congrArg _ (NNReal.eq
      (by show ((-s) ^ 2 * (v : ℝ)) + 1 = 1 + s ^ 2 * (v : ℝ); ring))
  rw [hlaw] at hlin
  -- the half-plane as the preimage of `Iic μ` under the linear form
  have hset : {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}
      = (fun ω : ℝ × ℝ ↦ -s * ω.1 + ω.2) ⁻¹' (Set.Iic μ) := by
    ext ω
    simp
    constructor <;> intro h <;> linarith
  have hlawmeas : (ν.prod (gaussianReal 0 1))
        ((fun ω : ℝ × ℝ ↦ -s * ω.1 + ω.2) ⁻¹' (Set.Iic μ))
      = gaussianReal (-s * m) Tw (Set.Iic μ) :=
    hlin.measure_eq measurableSet_Iic
  -- the slices over the first coordinate are the `Φ`-tails
  have hslice : ∀ a : ℝ, (gaussianReal 0 1) (Prod.mk a ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})
      = ENNReal.ofReal (Phi (μ + s * a)) := by
    intro a
    have hs : Prod.mk a ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1} = Set.Iic (μ + s * a) := by
      ext y
      simp
    rw [hs, gaussianReal_Iic_eq_ofReal_Phi one_ne_zero 0 (μ + s * a)]
    simp
  have hmeasH : MeasurableSet {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1} := by
    have hfun : {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}
        = (fun ω : ℝ × ℝ ↦ ω.2 + -s * ω.1) ⁻¹' (Set.Iic μ) := by
      ext ω
      simp
    rw [hfun]
    exact measurableSet_preimage (by fun_prop) measurableSet_Iic
  have hTcoe : ((Tw : ℝ)) = 1 + s ^ 2 * (v : ℝ) := by rw [hTwdef]; rfl
  have hTwne : Tw ≠ 0 := by
    intro h
    have hcoe : ((Tw : ℝ)) = ((0 : ℝ≥0) : ℝ) := by rw [h]
    rw [NNReal.coe_zero, hTcoe] at hcoe
    exact absurd hcoe (by linarith [mul_nonneg (sq_nonneg s) (NNReal.coe_nonneg v)])
  have hpoint : ∀ x : ℝ,
      ((gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})).toReal
        = Phi (μ + s * x) := by
    intro x
    rw [hslice, ENNReal.toReal_ofReal (Phi_nonneg _)]
  have hmeasF : AEMeasurable
      (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})) ν := by
    have hfeq : (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}))
        = fun x : ℝ ↦ ENNReal.ofReal (Phi (μ + s * x)) := funext hslice
    rw [hfeq]
    exact (((continuous_Phi.measurable.comp
      (by fun_prop : Measurable fun x : ℝ ↦ μ + s * x))).ennreal_ofReal).aemeasurable
  have htopF : ∀ᵐ x ∂ν,
      (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})) x < ∞ := by
    filter_upwards with x
    rw [hslice]
    exact ENNReal.ofReal_lt_top
  calc ∫ x, Phi (μ + s * x) ∂ν
      = ∫ x, ((gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})).toReal ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hpoint x).symm)
    _ = (∫⁻ x, (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}) ∂ν).toReal :=
        integral_toReal hmeasF htopF
    _ = ((ν.prod (gaussianReal 0 1)) {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}).toReal := by
        rw [Measure.prod_apply hmeasH]
    _ = Phi ((μ + s * m) / Real.sqrt (1 + s ^ 2 * v)) := by
        rw [hset, hlawmeas, gaussianReal_Iic_eq_ofReal_Phi hTwne (-s * m) μ,
          ENNReal.toReal_ofReal (Phi_nonneg _), hTcoe]
        congr 1
        ring

/-- **The smoothed delta**: for `G ∼ N(m, v)`, the spot derivative `Φ(d₁)` averaged over the
lognormal factor `e^G` is `Φ` of the shifted quotient
`(log(S/K) + m + (r + σ²/2)·τ)/√(σ²τ + v)` — the un-weighted twin of the spot derivative of
`integral_bsCallFormula_mul_exp_gaussianReal`, built on
`integral_Phi_smul_add_gaussianReal`. -/
theorem integral_Phi_bsd1_mul_exp_gaussianReal {S K r σ τ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hτ : 0 < τ) (m : ℝ) (v : ℝ≥0) :
    ∫ x, Phi (bsd1 (S * rexp x) K r σ τ) ∂(gaussianReal m v)
      = Phi ((Real.log (S / K) + m + (r + σ ^ 2 / 2) * τ) / Real.sqrt (σ ^ 2 * τ + v)) := by
  have hστ : 0 < σ * Real.sqrt τ := mul_pos hσ (Real.sqrt_pos.2 hτ)
  have hkey : ∀ x : ℝ, Phi (bsd1 (S * rexp x) K r σ τ)
      = Phi ((Real.log (S / K) + (r + σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ)
        + (1 / (σ * Real.sqrt τ)) * x) := by
    intro x
    have hlog : Real.log (S * rexp x / K) = Real.log (S / K) + x := by
      rw [Real.log_div (by positivity) hK.ne', Real.log_mul hS.ne' (Real.exp_ne_zero x),
        Real.log_exp]
      linarith [Real.log_div hS.ne' hK.ne']
    unfold bsd1
    rw [hlog]
    congr 1
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hkey),
    integral_Phi_smul_add_gaussianReal]
  have hsq : Real.sqrt (σ ^ 2 * τ) = σ * Real.sqrt τ := by
    rw [show σ ^ 2 * τ = (σ * Real.sqrt τ) ^ 2 from by
      rw [mul_pow, Real.sq_sqrt hτ.le], Real.sqrt_sq (by positivity)]
  congr 1
  have hsq2 : (σ * Real.sqrt τ) ^ 2 = σ ^ 2 * τ := by
    rw [mul_pow, Real.sq_sqrt hτ.le]
  rw [show (1 + (1 / (σ * Real.sqrt τ)) ^ 2 * (v : ℝ) : ℝ)
      = (σ ^ 2 * τ + (v : ℝ)) / (σ ^ 2 * τ) from by
    field_simp [hsq2]
    rw [Real.sq_sqrt hτ.le]
    ring,
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ σ ^ 2 * τ + (v : ℝ)), hsq]
  field_simp
  ring

/-! ### The first dividend sensitivity -/

/-- `Φ` is bounded in absolute value by `1`. -/
private lemma abs_Phi_le_one (x : ℝ) : |Phi x| ≤ 1 :=
  abs_le.2 ⟨by linarith [Phi_nonneg x, Phi_le_one x], Phi_le_one x⟩

/-- The closed-form call is bounded by `|spot| + K·e^{−rτ}` for every spot, positive or not:
both `Φ`-factors are in `[0, 1]`. -/
private lemma abs_bsCallFormula_le {K r σ τ s : ℝ} (hK : 0 < K) :
    |bsCallFormula K r σ s τ| ≤ |s| + K * rexp (-(r * τ)) := by
  have hPhi : ∀ x : ℝ, |Phi x| ≤ 1 := abs_Phi_le_one
  have hke : 0 < K * rexp (-(r * τ)) := by positivity
  have h1 : |s * Phi (bsd1 s K r σ τ)| ≤ |s| := by
    rw [abs_mul]
    calc |s| * |Phi (bsd1 s K r σ τ)| ≤ |s| * 1 :=
          mul_le_mul_of_nonneg_left (hPhi _) (abs_nonneg s)
      _ = |s| := mul_one |s|
  have h2 : |K * rexp (-(r * τ)) * Phi (bsd2 s K r σ τ)| ≤ K * rexp (-(r * τ)) := by
    rw [abs_mul, abs_of_pos hke]
    calc K * rexp (-(r * τ)) * |Phi (bsd2 s K r σ τ)|
          ≤ K * rexp (-(r * τ)) * 1 :=
            mul_le_mul_of_nonneg_left (hPhi _) (le_of_lt hke)
      _ = K * rexp (-(r * τ)) := mul_one _
  unfold bsCallFormula
  rw [sub_eq_add_neg]
  calc |s * Phi (bsd1 s K r σ τ)
        + -(K * rexp (-(r * τ)) * Phi (bsd2 s K r σ τ))|
      ≤ |s * Phi (bsd1 s K r σ τ)|
        + |-(K * rexp (-(r * τ)) * Phi (bsd2 s K r σ τ))| := abs_add_le _ _
    _ = |s * Phi (bsd1 s K r σ τ)|
        + |K * rexp (-(r * τ)) * Phi (bsd2 s K r σ τ)| := by rw [abs_neg]
    _ ≤ |s| + K * rexp (-(r * τ)) := by linarith

/-- The closed-form call is 1-Lipschitz in the spot on the positive spot axis: the price is the
discounted expected call payoff, and the payoff is Lipschitz in the spot with constant the
growth factor, whose Gaussian mean is exactly the discount. -/
private lemma abs_sub_bsCallFormula_le {K r σ τ s s₀ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    (hs : 0 < s) (hs₀ : 0 < s₀) :
    |bsCallFormula K r σ s τ - bsCallFormula K r σ s₀ τ| ≤ |s - s₀| := by
  have hint : Integrable
      (fun z : ℝ ↦ |s - s₀| * rexp ((σ * Real.sqrt τ) * z - σ ^ 2 / 2 * τ))
      (gaussianReal 0 1) := by
    have hfeq : (fun z : ℝ ↦ |s - s₀| * rexp ((σ * Real.sqrt τ) * z - σ ^ 2 / 2 * τ))
        = fun z : ℝ ↦ (|s - s₀| * rexp (-(σ ^ 2 / 2 * τ))) * rexp ((σ * Real.sqrt τ) * z) := by
      funext z
      rw [show (σ * Real.sqrt τ) * z - σ ^ 2 / 2 * τ
        = (σ * Real.sqrt τ) * z + -(σ ^ 2 / 2 * τ) from by ring, Real.exp_add]
      ring
    rw [hfeq]
    exact (integrable_exp_mul_gaussianReal (σ * Real.sqrt τ)).const_mul _
  have hbound : ∀ z : ℝ,
      |rexp (-r * τ) * (max (bsTerminal s r σ τ z - K) 0
        - max (bsTerminal s₀ r σ τ z - K) 0)|
      ≤ |s - s₀| * rexp ((σ * Real.sqrt τ) * z - σ ^ 2 / 2 * τ) := by
    intro z
    have hab : bsTerminal s r σ τ z - bsTerminal s₀ r σ τ z
        = (s - s₀) * rexp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) := by
      unfold bsTerminal
      rw [Real.exp_add, ← sub_mul]
    calc |rexp (-r * τ) * (max (bsTerminal s r σ τ z - K) 0
          - max (bsTerminal s₀ r σ τ z - K) 0)|
        = rexp (-r * τ) * |max (bsTerminal s r σ τ z - K) 0
            - max (bsTerminal s₀ r σ τ z - K) 0| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ rexp (-r * τ) * |bsTerminal s r σ τ z - bsTerminal s₀ r σ τ z| := by
          have hmx := abs_max_sub_max_le_abs (bsTerminal s r σ τ z - K)
            (bsTerminal s₀ r σ τ z - K) 0
          rw [show ((bsTerminal s r σ τ z - K) - (bsTerminal s₀ r σ τ z - K))
              = bsTerminal s r σ τ z - bsTerminal s₀ r σ τ z from by ring] at hmx
          exact mul_le_mul_of_nonneg_left hmx (le_of_lt (Real.exp_pos _))
      _ = |s - s₀| * rexp ((σ * Real.sqrt τ) * z - σ ^ 2 / 2 * τ) := by
          rw [hab, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
            mul_comm (rexp (-r * τ)) (|s - s₀| * rexp ((r - σ ^ 2 / 2) * τ
              + σ * Real.sqrt τ * z)),
            mul_assoc |s - s₀| (rexp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z))
              (rexp (-r * τ)),
            ← Real.exp_add ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) (-r * τ),
            show ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) + (-r * τ)
              = σ * Real.sqrt τ * z - σ ^ 2 / 2 * τ from by ring]
  have hintp : ∀ w : ℝ, 0 < w → Integrable
      (fun z : ℝ ↦ rexp (-r * τ) * max (bsTerminal w r σ τ z - K) 0) (gaussianReal 0 1) := by
    intro w hw
    have hmax : ∀ z : ℝ, max (bsTerminal w r σ τ z - K) 0 ≤ |bsTerminal w r σ τ z - K| :=
      fun z ↦ max_le (le_abs_self _) (abs_nonneg _)
    have habss : ∀ z : ℝ, |bsTerminal w r σ τ z - K| ≤ |bsTerminal w r σ τ z| + K := by
      intro z
      have h := abs_add_le (bsTerminal w r σ τ z) (-(K))
      rw [abs_neg, abs_of_nonneg hK.le, ← sub_eq_add_neg] at h
      exact h
    have h3 : ∀ z : ℝ, |bsTerminal w r σ τ z| = |w| * rexp ((r - σ ^ 2 / 2) * τ
        + σ * Real.sqrt τ * z) := by
      intro z
      unfold bsTerminal
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbound2 : ∀ z : ℝ, |rexp (-r * τ) * max (bsTerminal w r σ τ z - K) 0|
        ≤ (|w| * rexp ((r - σ ^ 2 / 2) * τ - r * τ)) * rexp (σ * Real.sqrt τ * z)
          + K * rexp (-r * τ) := by
      intro z
      calc |rexp (-r * τ) * max (bsTerminal w r σ τ z - K) 0|
          = rexp (-r * τ) * |max (bsTerminal w r σ τ z - K) 0| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ rexp (-r * τ) * |bsTerminal w r σ τ z - K| :=
            mul_le_mul_of_nonneg_left
              (by
                rw [abs_of_nonneg
                  (by positivity : (0 : ℝ) ≤ max (bsTerminal w r σ τ z - K) 0)]
                exact hmax z)
              (le_of_lt (Real.exp_pos _))
        _ ≤ rexp (-r * τ) * (|bsTerminal w r σ τ z| + K) :=
            mul_le_mul_of_nonneg_left (habss z) (le_of_lt (Real.exp_pos _))
        _ = (|w| * rexp ((r - σ ^ 2 / 2) * τ - r * τ)) * rexp (σ * Real.sqrt τ * z)
            + K * rexp (-r * τ) := by
            have hfuse : rexp (-r * τ) * rexp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z)
                = rexp ((r - σ ^ 2 / 2) * τ - r * τ + σ * Real.sqrt τ * z) := by
              rw [← Real.exp_add]
              exact congrArg rexp (by ring)
            rw [mul_add, h3,
              ← mul_assoc (rexp (-r * τ)) |w|
                (rexp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z)),
              mul_comm (rexp (-r * τ)) |w|,
              mul_assoc |w| (rexp (-r * τ))
                (rexp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z)),
              hfuse,
              Real.exp_add ((r - σ ^ 2 / 2) * τ - r * τ) (σ * Real.sqrt τ * z),
              ← mul_assoc |w| (rexp ((r - σ ^ 2 / 2) * τ - r * τ))
                (rexp (σ * Real.sqrt τ * z)),
              mul_comm (rexp (-r * τ)) K]
    refine Integrable.mono
      (Integrable.congr
        (((integrable_exp_mul_gaussianReal (σ * Real.sqrt τ)).const_mul
          (|w| * rexp ((r - σ ^ 2 / 2) * τ - r * τ))).add
          (integrable_const (K * rexp (-r * τ))))
        (Filter.Eventually.of_forall fun z ↦ rfl)) (by unfold bsTerminal; fun_prop)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤
      (|w| * rexp ((r - σ ^ 2 / 2) * τ - r * τ)) * rexp (σ * Real.sqrt τ * z)
        + K * rexp (-r * τ))]
    exact hbound2 z
  have hintabs : Integrable
      (fun z : ℝ ↦ |rexp (-r * τ) * (max (bsTerminal s r σ τ z - K) 0
        - max (bsTerminal s₀ r σ τ z - K) 0)|) (gaussianReal 0 1) :=
    Integrable.mono hint (by unfold bsTerminal; fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by simpa using hbound z)
  have hintabsω : Integrable
      (fun ω : ℝ ↦ |rexp (-r * τ) * (max (bsTerminal s r σ τ ω - K) 0
        - max (bsTerminal s₀ r σ τ ω - K) 0)|) (gaussianReal 0 1) := hintabs
  have hintω : Integrable
      (fun ω : ℝ ↦ |s - s₀| * rexp ((σ * Real.sqrt τ) * ω - σ ^ 2 / 2 * τ))
      (gaussianReal 0 1) := hint
  have hint1 : Integrable
      (fun ω : ℝ ↦ rexp (-r * τ) * max (bsTerminal s r σ τ ω - K) 0)
      (gaussianReal 0 1) := hintp s hs
  have hint0 : Integrable
      (fun ω : ℝ ↦ rexp (-r * τ) * max (bsTerminal s₀ r σ τ ω - K) 0)
      (gaussianReal 0 1) := hintp s₀ hs₀
  have hrep := integral_bsCall_payoff_eq_bsCallFormula (Q := gaussianReal 0 1) (S_0 := s)
    (K := K) (r := r) (σ := σ) (T := τ) (Z := fun z ↦ z) ⟨⟨hs, hσ, hτ, HasLaw.id⟩, hK⟩
  have hrep₀ := integral_bsCall_payoff_eq_bsCallFormula (Q := gaussianReal 0 1) (S_0 := s₀)
    (K := K) (r := r) (σ := σ) (T := τ) (Z := fun z ↦ z) ⟨⟨hs₀, hσ, hτ, HasLaw.id⟩, hK⟩
  calc |bsCallFormula K r σ s τ - bsCallFormula K r σ s₀ τ|
      = |∫ (ω : ℝ), rexp (-r * τ) * max (bsTerminal s r σ τ ω - K) 0
          ∂(gaussianReal 0 1) - ∫ (ω : ℝ), rexp (-r * τ) * max (bsTerminal s₀ r σ τ ω - K) 0
          ∂(gaussianReal 0 1)| := by
        rw [← hrep, ← hrep₀]
    _ = |∫ (ω : ℝ), rexp (-r * τ) * (max (bsTerminal s r σ τ ω - K) 0
          - max (bsTerminal s₀ r σ τ ω - K) 0) ∂(gaussianReal 0 1)| := by
        rw [← integral_sub hint1 hint0]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    _ ≤ ∫ (ω : ℝ), |rexp (-r * τ) * (max (bsTerminal s r σ τ ω - K) 0
          - max (bsTerminal s₀ r σ τ ω - K) 0)| ∂(gaussianReal 0 1) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ (ω : ℝ), |s - s₀| * rexp ((σ * Real.sqrt τ) * ω - σ ^ 2 / 2 * τ)
          ∂(gaussianReal 0 1) := integral_mono hintabsω hintω hbound
    _ = |s - s₀| := by
        have hbeq : ∀ w : ℝ, rexp ((σ * Real.sqrt τ) * w - σ ^ 2 / 2 * τ)
            = rexp (-(σ ^ 2 / 2 * τ)) * rexp ((σ * Real.sqrt τ) * w) := by
          intro w
          rw [show (σ * Real.sqrt τ) * w - σ ^ 2 / 2 * τ
            = (σ * Real.sqrt τ) * w + -(σ ^ 2 / 2 * τ) from by ring, Real.exp_add]
          ring
        rw [integral_const_mul,
          integral_congr_ae
            (f := fun w : ℝ ↦ rexp ((σ * Real.sqrt τ) * w - σ ^ 2 / 2 * τ))
            (g := fun w : ℝ ↦ rexp (-(σ ^ 2 / 2 * τ)) * rexp ((σ * Real.sqrt τ) * w))
            (Filter.Eventually.of_forall fun w ↦ by
              show rexp ((σ * Real.sqrt τ) * w - σ ^ 2 / 2 * τ)
                = rexp (-(σ ^ 2 / 2 * τ)) * rexp ((σ * Real.sqrt τ) * w)
              rw [hbeq w]),
          integral_const_mul,
          integral_exp_mul_gaussianReal (σ * Real.sqrt τ) 0 1]
        simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
        rw [← Real.exp_add,
          show (-(σ ^ 2 / 2 * τ)) + (σ * Real.sqrt τ) ^ 2 / 2 = 0 from by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hτ)]; ring,
          Real.exp_zero, mul_one]

/-- Gaussian tail bound by exponential tilting (Markov on `e^{λz}`): for `l > 0`,
`Φ(−x) ≤ exp(l²/2 − l·x)`. -/
private lemma Phi_neg_le_exp_tilt (l x : ℝ) (hl : 0 < l) :
    Phi (-x) ≤ rexp (l ^ 2 / 2 - l * x) := by
  have hint2 : Integrable (fun z : ℝ ↦ rexp (l * z) * gaussianPDFReal 0 1 z) volume := by
    have hfeq : (fun z : ℝ ↦ rexp (l * z) * gaussianPDFReal 0 1 z)
        = fun z : ℝ ↦ rexp (l ^ 2 / 2) * gaussianPDFReal l 1 z := by
      funext z
      rw [exp_mul_gaussianPDFReal_zero_one]
    rw [hfeq]
    exact (integrable_gaussianPDFReal l 1).const_mul _
  have hfeq : (fun z : ℝ ↦ rexp (l * (z - x)) * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ rexp (-(l * x)) * (rexp (l * z) * gaussianPDFReal 0 1 z) := by
    funext z
    rw [mul_sub, Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg (l * x), mul_assoc]
  have hint : Integrable (fun z : ℝ ↦ rexp (l * (z - x)) * gaussianPDFReal 0 1 z) volume := by
    rw [hfeq]
    exact hint2.const_mul _
  have hfull : ∫ z, rexp (l * (z - x)) * gaussianPDFReal 0 1 z
      = rexp (l ^ 2 / 2 - l * x) := by
    rw [hfeq, integral_const_mul (rexp (-(l * x))), integral_exp_mul_gaussianPDFReal_univ l,
      ← Real.exp_add,
      show -(l * x) + l ^ 2 / 2 = l ^ 2 / 2 - l * x from by ring]
  have hstep1 : ∫ z in Set.Ioi x, gaussianPDFReal 0 1 z
      ≤ ∫ z in Set.Ioi x, rexp (l * (z - x)) * gaussianPDFReal 0 1 z := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint.integrableOn
      measurableSet_Ioi fun z hz ↦ ?_
    have h1 : (1 : ℝ) ≤ rexp (l * (z - x)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonneg hl.le (sub_nonneg.mpr (le_of_lt hz))
    have h2 := mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 z)
    rwa [one_mul] at h2
  have hstep2 : ∫ z in Set.Ioi x, rexp (l * (z - x)) * gaussianPDFReal 0 1 z
      ≤ ∫ z, rexp (l * (z - x)) * gaussianPDFReal 0 1 z := by
    have hind : ∫ z, (Set.Ioi x).indicator
          (fun z ↦ rexp (l * (z - x)) * gaussianPDFReal 0 1 z) z
        = ∫ z in Set.Ioi x, rexp (l * (z - x)) * gaussianPDFReal 0 1 z := by
      rw [← setIntegral_univ, setIntegral_indicator measurableSet_Ioi, Set.univ_inter]
    rw [← hind]
    have hp : ∀ z : ℝ, (Set.Ioi x).indicator
        (fun z ↦ rexp (l * (z - x)) * gaussianPDFReal 0 1 z) z
        ≤ rexp (l * (z - x)) * gaussianPDFReal 0 1 z := by
      intro z
      by_cases hz : z ∈ Set.Ioi x
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (gaussianPDFReal_nonneg _ _ _)
    exact integral_mono (hint.indicator measurableSet_Ioi) hint hp
  rw [← gaussianReal_Ioi_toReal, ← setIntegral_gaussianPDFReal_eq_toReal measurableSet_Ioi 0]
  calc ∫ z in Set.Ioi x, gaussianPDFReal 0 1 z
      ≤ ∫ z in Set.Ioi x, rexp (l * (z - x)) * gaussianPDFReal 0 1 z := hstep1
    _ ≤ ∫ z, rexp (l * (z - x)) * gaussianPDFReal 0 1 z := hstep2
    _ = rexp (l ^ 2 / 2 - l * x) := hfull

end MathFin
