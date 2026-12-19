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
open scoped Topology
open Filter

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
        - rexp (-(r * T)) * Phi (bsd2 S K r σ T) * gsProxyCoefB S K r σ T t
      = -rexp (-(r * t)) * Phi (gsD S K r σ T t)
    ∧ gsProxyCoefA S K r σ T t - rexp (-(r * T)) * gsProxyCoefB S K r σ T t
      = -rexp (-(r * t)) := by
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
  -- `hlin`'s law: N(-s·m + 0, ((-s)²)·v + 1) over the product ν ×ᵖ N(0,1)
  have hlaw : gaussianReal (-s * m + 0) (NNReal.mk ((-s) ^ 2) (sq_nonneg (-s)) * v + 1)
      = gaussianReal (-s * m) Tw := by
    rw [add_zero, hTwdef]
    exact congrArg _ (NNReal.eq
      (by ring : ((-s) ^ 2 * (v : ℝ)) + 1 = 1 + s ^ 2 * (v : ℝ)))
  rw [hlaw] at hlin
  -- the half-plane as the preimage of `Iic μ` under the linear form
  have hset : {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}
      = (fun ω : ℝ × ℝ ↦ -s * ω.1 + ω.2) ⁻¹' (Set.Iic μ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, neg_mul, Set.mem_preimage, Set.mem_Iic,
      neg_add_le_iff_le_add]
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

/-! ### The first dividend sensitivity -/

/-- **The first dividend sensitivity**: the recursion step of the Gocsei-Sahel
construction — the discounted Gaussian smoothing of the closed-form call at the
dividend-shifted spot, `C ↦ e^{-rt} · 𝔼[BS(S e^G − C)]` for the pre-dividend log factor
`G ∼ N((r − σ²/2)t, σ²t)` — has `C`-derivative at `C = 0` equal to
`−e^{-rt} Φ(d₁ − σt/√T)` (the paper's eq. (9) right-hand side, with the paper's shifted
quotient `d(t) = d₁ − σt/√T`). The derivative passes under the integral by dominated
convergence on the difference quotients: a quotient is dominated by
`3 + (2K/S)·e^{−rτ}·e^{−u}` — by the mean value theorem where the shifted spot stays
positive (the delta is at most `1` there), by the raw formula bound `|spot| + K·e^{−rτ}`
where it does not — and converges pointwise to the smoothed delta
(`integral_Phi_bsd1_mul_exp_gaussianReal` evaluates the limit). -/
theorem gsDividendSensitivity {S K r σ T t : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (ht : 0 < t) (htT : t < T) :
    HasDerivAt
      (fun C : ℝ ↦ rexp (-r * t) * ∫ u, bsCallFormula K r σ (S * rexp u - C) (T - t)
        ∂(gaussianReal ((r - σ ^ 2 / 2) * t) ⟨σ ^ 2 * t, by positivity⟩))
      (-(rexp (-r * t) * Phi (gsD S K r σ T t))) 0 := by
  have hmain : ∀ v : ℝ≥0, (v : ℝ) = σ ^ 2 * t →
      HasDerivAt
        (fun C : ℝ ↦ rexp (-r * t) * ∫ u, bsCallFormula K r σ (S * rexp u - C) (T - t)
          ∂(gaussianReal ((r - σ ^ 2 / 2) * t) v))
        (-(rexp (-r * t) * Phi (gsD S K r σ T t))) 0 := by
    intro v hveq
    set m : ℝ := (r - σ ^ 2 / 2) * t with hmdef
    set τ : ℝ := T - t with hτdef
    have hτ : 0 < τ := by rw [hτdef]; linarith
    have hSexp : ∀ u : ℝ, 0 < S * rexp u := fun u ↦ mul_pos hS (Real.exp_pos u)
    -- measurability and integrability of the integrand families
    have hmeasF : ∀ C : ℝ, Measurable
        (fun u : ℝ ↦ bsCallFormula K r σ (S * rexp u - C) τ) := by
      intro C
      have hspot : Measurable (fun u : ℝ ↦ S * rexp u - C) := by fun_prop
      have hd1 : Measurable (fun u : ℝ ↦ bsd1 (S * rexp u - C) K r σ τ) := by
        simp only [bsd1]
        exact ((Real.measurable_log.comp
          (by fun_prop : Measurable fun u : ℝ ↦ (S * rexp u - C) / K)).add
          measurable_const).div_const (σ * Real.sqrt τ)
      have hd2 : Measurable (fun u : ℝ ↦ bsd2 (S * rexp u - C) K r σ τ) := by
        simp only [bsd2, bsd1]
        exact hd1.sub_const (σ * Real.sqrt τ)
      have hPhi : Measurable (fun w : ℝ ↦ Phi w) := continuous_Phi.measurable
      unfold bsCallFormula
      exact (hspot.mul (hPhi.comp hd1)).sub
        (measurable_const.mul (hPhi.comp hd2))
    have hintF : ∀ C : ℝ, Integrable
        (fun u : ℝ ↦ bsCallFormula K r σ (S * rexp u - C) τ) (gaussianReal m v) := by
      intro C
      have hb : ∀ u : ℝ,
          |bsCallFormula K r σ (S * rexp u - C) τ| ≤ S * rexp u + |C| + K * rexp (-(r * τ)) := by
        intro u
        have h1 := abs_bsCallFormula_le (K := K) (r := r) (σ := σ) (τ := τ)
          (s := S * rexp u - C) hK
        have h2 : |S * rexp u - C| ≤ S * rexp u + |C| := by
          calc |S * rexp u - C| = |S * rexp u + (-C)| := by rw [sub_eq_add_neg]
            _ ≤ |S * rexp u| + |-C| := abs_add_le _ _
            _ = S * rexp u + |C| := by rw [abs_of_pos (hSexp u), abs_neg]
        linarith
      have hmeasA : AEStronglyMeasurable
          (fun u : ℝ ↦ bsCallFormula K r σ (S * rexp u - C) τ) (gaussianReal m v) :=
        (hmeasF C).stronglyMeasurable.aestronglyMeasurable
      refine Integrable.mono
        (g := fun u : ℝ ↦ S * rexp u + |C| + K * rexp (-(r * τ))) ?_ hmeasA
        (Filter.Eventually.of_forall fun u ↦ ?_)
      · have hexp : Integrable (fun u : ℝ ↦ rexp u) (gaussianReal m v) :=
          (integrable_exp_mul_gaussianReal (μ := m) (v := v) (1 : ℝ)).congr
            (Filter.Eventually.of_forall fun u ↦ by simp)
        have hcon := (hexp.const_mul (S : ℝ)).add
          (integrable_const (|C| + K * rexp (-(r * τ))))
        refine hcon.congr ?_
        exact Filter.Eventually.of_forall fun u ↦ by simp only [Pi.add_apply]; ring
      · rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ S * rexp u + |C| + K * rexp (-(r * τ)))]
        exact hb u
    have hintF0 : Integrable (fun u : ℝ ↦ bsCallFormula K r σ (S * rexp u) τ)
        (gaussianReal m v) := hintF 0 |>.congr (Filter.Eventually.of_forall fun u ↦ by simp)
    -- the pointwise `C`-derivative at `C = 0`: the smoothed delta
    have hpt : ∀ u : ℝ, HasDerivAt
        (fun C : ℝ ↦ bsCallFormula K r σ (S * rexp u - C) τ)
        (-(Phi (bsd1 (S * rexp u) K r σ τ))) 0 := by
      intro u
      have hlin : HasDerivAt (fun C : ℝ ↦ S * rexp u - C) (-1) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).neg).add_const (S * rexp u)
        refine h0.congr_of_eventuallyEq ?_
        filter_upwards with C
        simp only [Pi.neg_apply, id_eq]
        ring
      have hBS : HasDerivAt
          (fun s : ℝ ↦ bsCallFormula K r σ s τ)
          (Phi (bsd1 (S * rexp u) K r σ τ)) (S * rexp u) :=
        hasDerivAt_bsCallFormula_S hK hσ (hSexp u) hτ
      rw [show (S * rexp u : ℝ) = S * rexp u - 0 from by rw [sub_zero]] at hBS
      have hcomp := hBS.comp 0 hlin
      rw [sub_zero] at hcomp
      rw [show Phi (bsd1 (S * rexp u) K r σ τ) * (-1 : ℝ)
          = -(Phi (bsd1 (S * rexp u) K r σ τ)) from by ring] at hcomp
      exact hcomp
    -- the limit evaluates to `Φ` of the shifted quotient (`gsD`)
    have hinner : ∫ u, Phi (bsd1 (S * rexp u) K r σ τ) ∂(gaussianReal m v)
        = Phi (gsD S K r σ T t) := by
      rw [integral_Phi_bsd1_mul_exp_gaussianReal hS hK hσ hτ m v, gsD, bsd1]
      refine congrArg Phi ?_
      rw [hmdef, hτdef, hveq]
      have hsTne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      have hsT : Real.sqrt (σ ^ 2 * (T - t) + σ ^ 2 * t) = σ * Real.sqrt T := by
        rw [show σ ^ 2 * (T - t) + σ ^ 2 * t = σ ^ 2 * T from by ring,
          show σ ^ 2 * T = (σ * Real.sqrt T) ^ 2 from by
            rw [mul_pow, Real.sq_sqrt hT.le],
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ σ * Real.sqrt T)]
      rw [hsT]
      field_simp [hσ.ne', hsTne]
      ring
    -- the global dominator: `3 + (2K/S)·e^{−rτ}·e^{−u}`, integrable under the Gaussian
    have hbound : ∀ C : ℝ, C ≠ 0 → ∀ u : ℝ,
        ‖(bsCallFormula K r σ (S * rexp u - C) τ - bsCallFormula K r σ (S * rexp u) τ) / C‖
        ≤ 3 + (2 * K / S) * rexp (-(r * τ)) * rexp (-u) := by
      intro C hC u
      rw [Real.norm_eq_abs, abs_div]
      by_cases hgood : S * rexp u ≤ |C|
      · -- outside the spot's positivity window: the raw formula bound over `|C| ≥ S e^u`
        have hx := abs_bsCallFormula_le (K := K) (r := r) (σ := σ) (τ := τ)
          (s := S * rexp u - C) hK
        have hy := abs_bsCallFormula_le (K := K) (r := r) (σ := σ) (τ := τ)
          (s := S * rexp u) hK
        have hy' : |bsCallFormula K r σ (S * rexp u) τ| ≤ S * rexp u + K * rexp (-(r * τ)) := by
          rw [abs_of_pos (hSexp u)] at hy
          exact hy
        have h2 : |S * rexp u - C| ≤ S * rexp u + |C| := by
          calc |S * rexp u - C| = |S * rexp u + (-C)| := by rw [sub_eq_add_neg]
            _ ≤ |S * rexp u| + |-C| := abs_add_le _ _
            _ = S * rexp u + |C| := by rw [abs_of_pos (hSexp u), abs_neg]
        have hx' : |bsCallFormula K r σ (S * rexp u - C) τ|
            ≤ S * rexp u + |C| + K * rexp (-(r * τ)) := by
          calc |bsCallFormula K r σ (S * rexp u - C) τ|
              ≤ |S * rexp u - C| + K * rexp (-(r * τ)) := hx
            _ = K * rexp (-(r * τ)) + |S * rexp u - C| := by ring
            _ ≤ K * rexp (-(r * τ)) + (S * rexp u + |C|) := add_le_add_right h2 _
            _ = S * rexp u + |C| + K * rexp (-(r * τ)) := by ring
        have htri : |bsCallFormula K r σ (S * rexp u - C) τ
            - bsCallFormula K r σ (S * rexp u) τ|
            ≤ S * rexp u + |C| + K * rexp (-(r * τ))
              + (S * rexp u + K * rexp (-(r * τ))) := by
          calc |bsCallFormula K r σ (S * rexp u - C) τ - bsCallFormula K r σ (S * rexp u) τ|
              = |bsCallFormula K r σ (S * rexp u - C) τ
                + (-bsCallFormula K r σ (S * rexp u) τ)| := by rw [sub_eq_add_neg]
            _ ≤ |bsCallFormula K r σ (S * rexp u - C) τ|
                + |-(bsCallFormula K r σ (S * rexp u) τ)| := abs_add_le _ _
            _ = |bsCallFormula K r σ (S * rexp u - C) τ|
                + |bsCallFormula K r σ (S * rexp u) τ| := by rw [abs_neg]
            _ ≤ S * rexp u + |C| + K * rexp (-(r * τ))
              + (S * rexp u + K * rexp (-(r * τ))) := add_le_add hx' hy'
        have hkey : 2 * K * rexp (-(r * τ))
            ≤ (2 * K / S) * rexp (-(r * τ)) * rexp (-u) * |C| := by
          have h1 : rexp (-u) * (S * rexp u) ≤ rexp (-u) * |C| :=
            mul_le_mul_of_nonneg_left hgood (le_of_lt (Real.exp_pos (-u)))
          have h3 : rexp u * rexp (-u) = 1 := by
            rw [← Real.exp_add, show u + (-u : ℝ) = 0 from by ring, Real.exp_zero]
          have h2 : rexp (-u) * (S * rexp u) = S := by
            rw [show rexp (-u) * (S * rexp u) = S * (rexp u * rexp (-u)) from by ring, h3,
              mul_one]
          have h4 : ((2 * K / S) * rexp (-(r * τ))) * S = 2 * K * rexp (-(r * τ)) := by
            field_simp
          have h5 := mul_le_mul_of_nonneg_left h1
            (by positivity : (0 : ℝ) ≤ (2 * K / S) * rexp (-(r * τ)))
          have h6 : ((2 * K / S) * rexp (-(r * τ))) * (rexp (-u) * |C|)
              = (2 * K / S) * rexp (-(r * τ)) * rexp (-u) * |C| := by ring
          rw [h2, h4, h6] at h5
          exact h5
        have hCabs : 0 < |C| := abs_pos.mpr hC
        rw [div_le_iff₀ hCabs]
        have h7 : S * rexp u + |C| + K * rexp (-(r * τ))
              + (S * rexp u + K * rexp (-(r * τ)))
            ≤ 3 * |C| + 2 * K * rexp (-(r * τ)) := by linarith
        calc |bsCallFormula K r σ (S * rexp u - C) τ - bsCallFormula K r σ (S * rexp u) τ|
            ≤ S * rexp u + |C| + K * rexp (-(r * τ))
              + (S * rexp u + K * rexp (-(r * τ))) := htri
          _ ≤ 3 * |C| + (2 * K / S) * rexp (-(r * τ)) * rexp (-u) * |C| := by linarith
          _ = (3 + (2 * K / S) * rexp (-(r * τ)) * rexp (-u)) * |C| := by ring
      · -- the shifted spot stays positive on the segment: the delta is at most `1`
        have hltC : |C| < S * rexp u := lt_of_not_ge hgood
        have hCabs : 0 < |C| := abs_pos.mpr hC
        set f : ℝ → ℝ := fun s' : ℝ ↦ bsCallFormula K r σ s' τ with hfdef
        have hdiff : ∀ x ∈ {x : ℝ | 0 < x}, DifferentiableAt ℝ f x := fun x hx ↦
          (hasDerivAt_bsCallFormula_S hK hσ hx hτ).differentiableAt
        have hdb : ∀ x ∈ {x : ℝ | 0 < x}, ‖deriv f x‖ ≤ (1 : ℝ) := by
          intro x hx
          rw [(hasDerivAt_bsCallFormula_S hK hσ hx hτ).deriv, Real.norm_eq_abs]
          exact abs_Phi_le_one _
        have hconv : Convex ℝ {x : ℝ | 0 < x} := convex_Ioi 0
        have hm : (S * rexp u : ℝ) ∈ {x : ℝ | 0 < x} := by
          exact Set.mem_Ioi.mpr (hSexp u)
        have hyy : (S * rexp u - C : ℝ) ∈ {x : ℝ | 0 < x} := by
          have hlt := abs_lt.mp hltC
          exact Set.mem_Ioi.mpr (by linarith)
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hdb hconv hm hyy
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hfdef] at hmv
        simp only at hmv
        have hc : |(S * rexp u - C) - S * rexp u| = |C| := by
          rw [show (S * rexp u - C) - S * rexp u = (-C : ℝ) from by ring, abs_neg]
        have h1' : |bsCallFormula K r σ (S * rexp u - C) τ
            - bsCallFormula K r σ (S * rexp u) τ| ≤ |C| := by linarith [hmv, hc]
        have hb2 : (1 : ℝ) ≤ 3 + (2 * K / S) * rexp (-(r * τ)) * rexp (-u) := by
          linarith [show (0 : ℝ) ≤ (2 * K / S) * rexp (-(r * τ)) * rexp (-u) from by positivity]
        exact (div_le_one hCabs).2 h1' |>.trans hb2
    -- dominated convergence on the difference quotients along `𝓝[≠] 0`
    have hmeasQ : ∀ C : ℝ, Measurable (fun u : ℝ ↦
        (bsCallFormula K r σ (S * rexp u - C) τ - bsCallFormula K r σ (S * rexp u) τ) / C) := by
      intro C
      have h0 : (fun u : ℝ ↦ bsCallFormula K r σ (S * rexp u - 0) τ)
          = (fun u : ℝ ↦ bsCallFormula K r σ (S * rexp u) τ) := by
        funext u; rw [sub_zero]
      have hm0 := hmeasF 0
      rw [h0] at hm0
      exact ((hmeasF C).sub hm0).div_const C
    have hdct : Tendsto (fun C : ℝ ↦ ∫ u,
        (bsCallFormula K r σ (S * rexp u - C) τ - bsCallFormula K r σ (S * rexp u) τ) / C
        ∂(gaussianReal m v)) (𝓝[≠] 0)
        (𝓝 (∫ u, -(Phi (bsd1 (S * rexp u) K r σ τ)) ∂(gaussianReal m v))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ ↦ 3 + (2 * K / S) * rexp (-(r * τ)) * rexp (-u)) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun C ↦ (hmeasQ C).stronglyMeasurable.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun C ↦ Filter.Eventually.of_forall fun u ↦ by
          rcases eq_or_ne C 0 with rfl | hC
          · simp only [Real.norm_eq_abs, sub_zero, div_zero, abs_zero]
            positivity
          · simpa only [Real.norm_eq_abs] using hbound C hC u
      · refine Integrable.add (integrable_const (3 : ℝ)) ?_
        exact (integrable_exp_mul_gaussianReal (μ := m) (v := v) (-1 : ℝ)).const_mul
          ((2 * K / S) * rexp (-(r * τ))) |>.congr (Filter.Eventually.of_forall fun u ↦ by
            simp)
      · filter_upwards with u
        have hlim := hpt u
        rw [hasDerivAt_iff_tendsto_slope] at hlim
        refine hlim.congr' ?_
        filter_upwards with C
        simp [slope, sub_zero, inv_mul_eq_div]
    -- assemble: the slope of the smoothing converges to the discounted shifted delta
    have hint : HasDerivAt
        (fun C : ℝ ↦ ∫ u, bsCallFormula K r σ (S * rexp u - C) τ ∂(gaussianReal m v))
        (-(Phi (gsD S K r σ T t))) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      rw [integral_neg, hinner] at hdct
      refine hdct.congr' (Filter.Eventually.of_forall fun C ↦ ?_)
      rcases eq_or_ne C 0 with rfl | hC
      · simp only [slope, sub_self, inv_zero, div_zero, integral_zero]
        simp [sub_self]
      · simp only [slope, sub_zero, smul_eq_mul, inv_mul_eq_div]
        field_simp
        rw [← integral_const_mul]
        simp only [mul_div_cancel₀ _ hC]
        rw [integral_sub (hintF C) hintF0]
        rfl
    have hfin := hint.const_mul (rexp (-r * t))
    rw [show rexp (-r * t) * -(Phi (gsD S K r σ T t))
        = -(rexp (-r * t) * Phi (gsD S K r σ T t)) from by ring] at hfin
    exact hfin
  exact hmain ⟨σ ^ 2 * t, by positivity⟩ rfl

/-! ### The market price of the proxy contract -/

/-- The `C`-derivative of the closed-form call along the proxy curve
`C ↦ BS(K + bC, S + aC)` at `C = 0`: `Φ(d₁)·a − e^{-rτ}·Φ(d₂)·b`. Along the curve both
`d₁` and `d₂` move at the same rate `ρ = (a/S − b/K)/(σ√τ)`, and the `ρ`-terms
`S·φ(d₁) − K·e^{-rτ}·φ(d₂)` cancel against the magic identity (`bs_identity`). -/
private lemma hasDerivAt_bsCallFormula_proxyCurve {S K r σ τ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hτ : 0 < τ) (a b : ℝ) :
    HasDerivAt
      (fun c : ℝ ↦ bsCallFormula (K + b * c) r σ (S + a * c) τ)
      (Phi (bsd1 S K r σ τ) * a - rexp (-(r * τ)) * Phi (bsd2 S K r σ τ) * b) 0 := by
  have hid : HasDerivAt (fun c : ℝ ↦ c) 1 0 := hasDerivAt_id 0
  have hnum : HasDerivAt (fun c : ℝ ↦ S + a * c) a 0 := by
    have h0 := (hasDerivAt_const 0 S).add (hid.const_mul a)
    rw [zero_add, mul_one] at h0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards with c
    simp only [Pi.add_apply]
  have hden : HasDerivAt (fun c : ℝ ↦ K + b * c) b 0 := by
    have h0 := (hasDerivAt_const 0 K).add (hid.const_mul b)
    rw [zero_add, mul_one] at h0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards with c
    simp only [Pi.add_apply]
  have hK0 : K + b * 0 ≠ 0 := by rw [mul_zero, add_zero]; exact hK.ne'
  -- the log-quotient along the curve and its derivative
  have hlog : HasDerivAt (fun c : ℝ ↦ Real.log ((S + a * c) / (K + b * c)))
      (a / S - b / K) 0 := by
    have hquot : HasDerivAt (fun c : ℝ ↦ (S + a * c) / (K + b * c))
        ((a * K - S * b) / (K ^ 2)) 0 := by
      have h0 := hnum.div hden hK0
      simp only [mul_zero, add_zero] at h0
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards with c
      simp only [Pi.div_apply]
    have hzero : (S + a * 0) / (K + b * 0) ≠ 0 := by
      rw [mul_zero, add_zero, mul_zero, add_zero]
      exact div_ne_zero hS.ne' hK.ne'
    have hcomp := (Real.hasDerivAt_log hzero).comp 0 hquot
    simp only [mul_zero, add_zero] at hcomp
    rw [show ((S / K)⁻¹ * ((a * K - S * b) / (K ^ 2)) : ℝ) = a / S - b / K from by
      field_simp] at hcomp
    exact hcomp
  -- `d₁` along the curve, and `d₂` = it minus the volatility term
  have hd1 : HasDerivAt
      (fun c : ℝ ↦ bsd1 (S + a * c) (K + b * c) r σ τ)
      ((a / S - b / K) / (σ * Real.sqrt τ)) 0 := by
    have hlogdiv : HasDerivAt
        (fun c : ℝ ↦ (Real.log ((S + a * c) / (K + b * c)) + (r + σ ^ 2 / 2) * τ)
          / (σ * Real.sqrt τ)) ((a / S - b / K) / (σ * Real.sqrt τ)) 0 :=
      (hlog.add_const ((r + σ ^ 2 / 2) * τ)).div_const (σ * Real.sqrt τ)
    have hfunEq : (fun c : ℝ ↦ (Real.log ((S + a * c) / (K + b * c))
          + (r + σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ))
        = (fun c : ℝ ↦ bsd1 (S + a * c) (K + b * c) r σ τ) := by
      funext c; rfl
    exact hlogdiv
  have hd2 : HasDerivAt
      (fun c : ℝ ↦ bsd2 (S + a * c) (K + b * c) r σ τ)
      ((a / S - b / K) / (σ * Real.sqrt τ)) 0 := by
    have hsub : HasDerivAt
        (fun c : ℝ ↦ bsd1 (S + a * c) (K + b * c) r σ τ - σ * Real.sqrt τ)
        ((a / S - b / K) / (σ * Real.sqrt τ)) 0 := hd1.sub_const (σ * Real.sqrt τ)
    have hfunEq : (fun c : ℝ ↦ bsd1 (S + a * c) (K + b * c) r σ τ - σ * Real.sqrt τ)
        = (fun c : ℝ ↦ bsd2 (S + a * c) (K + b * c) r σ τ) := by
      funext c; rw [bsd2]
    rw [hfunEq] at hsub
    exact hsub
  have hPhi1 := (hasDerivAt_Phi (bsd1 (S + a * 0) (K + b * 0) r σ τ)).comp 0 hd1
  rw [show bsd1 (S + a * 0) (K + b * 0) r σ τ = bsd1 S K r σ τ from by simp] at hPhi1
  have hPhi1 : HasDerivAt (fun c : ℝ ↦ Phi (bsd1 (S + a * c) (K + b * c) r σ τ))
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ)
        * ((a / S - b / K) / (σ * Real.sqrt τ))) 0 := hPhi1
  have hPhi2 := (hasDerivAt_Phi (bsd2 (S + a * 0) (K + b * 0) r σ τ)).comp 0 hd2
  rw [show bsd2 (S + a * 0) (K + b * 0) r σ τ = bsd2 S K r σ τ from by simp] at hPhi2
  have hPhi2 : HasDerivAt (fun c : ℝ ↦ Phi (bsd2 (S + a * c) (K + b * c) r σ τ))
      (gaussianPDFReal 0 1 (bsd2 S K r σ τ)
        * ((a / S - b / K) / (σ * Real.sqrt τ))) 0 := hPhi2
  have hprice := hnum.mul hPhi1 |>.sub ((hden.mul hPhi2).const_mul (Real.exp (-(r * τ))))
  simp only [show S + a * 0 = S from by ring,
    show K + b * 0 = K from by ring] at hprice
  -- the function matches the closed form along the curve
  have hfunEq : (fun c : ℝ ↦ (S + a * c) * Phi (bsd1 (S + a * c) (K + b * c) r σ τ)
      - Real.exp (-(r * τ)) * ((K + b * c) * Phi (bsd2 (S + a * c) (K + b * c) r σ τ)))
      = (fun c : ℝ ↦ bsCallFormula (K + b * c) r σ (S + a * c) τ) := by
    funext c
    unfold bsCallFormula
    ring
  -- the derivative value collapses to the canonical form via the magic identity
  have hval : Phi (bsd1 S K r σ τ) * a - rexp (-(r * τ)) * Phi (bsd2 S K r σ τ) * b
      = a * Phi (bsd1 S K r σ τ)
          + S * (gaussianPDFReal 0 1 (bsd1 S K r σ τ)
            * ((a / S - b / K) / (σ * Real.sqrt τ)))
        - rexp (-(r * τ)) * (b * Phi (bsd2 S K r σ τ)
          + K * (gaussianPDFReal 0 1 (bsd2 S K r σ τ)
            * ((a / S - b / K) / (σ * Real.sqrt τ)))) := by
    linear_combination -(((a / S - b / K) / (σ * Real.sqrt τ))
      * (bs_identity (r := r) hS hK hσ hτ))
  rw [← hval] at hprice
  refine hprice.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only [Pi.mul_apply, Pi.sub_apply]
  exact congrFun hfunEq.symm c

/-- **The market price of the proxy contract**: in the Black-Scholes market with initial
spot `S + aC`, the call contract at strike `K + bC` has `C`-derivative at zero
`Φ(d₁)·a − e^{-rT}·Φ(d₂)·b` — the chain rule through the formula bridge
`price_europeanCall_eq_bsCallFormula` (positive on a neighborhood of `C = 0`). -/
theorem marketPrice_gsProxy {T H : ℝ≥0} (hTH : T ≤ H) {S K r σ : ℝ} (hS : 0 < S)
    (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) (a b : ℝ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {m : ℝ} :
    HasDerivAt
      (fun C : ℝ ↦ MathFin.Contracts.BlackScholes.market μ hWmeas (S + a * C) m r σ |>.price
        (MathFin.Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (MathFin.Contracts.europeanCall (K + b * C) T))
      (Phi (bsd1 S K r σ T) * a - rexp (-(r * T)) * Phi (bsd2 S K r σ T) * b) 0 := by
  have hpt : HasDerivAt
      (fun c : ℝ ↦ bsCallFormula (K + b * c) r σ (S + a * c) T)
      (Phi (bsd1 S K r σ T) * a - rexp (-(r * T)) * Phi (bsd2 S K r σ T) * b) 0 :=
    hasDerivAt_bsCallFormula_proxyCurve hS hK hσ hT a b
  refine hpt.congr_of_eventuallyEq ?_
  have hmem : {C : ℝ | 0 < S + a * C ∧ 0 < K + b * C} ∈ 𝓝 (0 : ℝ) := by
    have h1 : ((fun C : ℝ ↦ S + a * C) ⁻¹' {y : ℝ | 0 < y}) ∈ 𝓝 (0 : ℝ) := by
      refine ContinuousAt.preimage_mem_nhds
        (by fun_prop : ContinuousAt (fun C : ℝ ↦ S + a * C) 0) ?_
      rw [show S + a * 0 = S from by ring]
      exact IsOpen.mem_nhds isOpen_Ioi hS
    have h2 : ((fun C : ℝ ↦ K + b * C) ⁻¹' {y : ℝ | 0 < y}) ∈ 𝓝 (0 : ℝ) := by
      refine ContinuousAt.preimage_mem_nhds
        (by fun_prop : ContinuousAt (fun C : ℝ ↦ K + b * C) 0) ?_
      rw [show K + b * 0 = K from by ring]
      exact IsOpen.mem_nhds isOpen_Ioi hK
    have heq : ((fun C : ℝ ↦ S + a * C) ⁻¹' {y : ℝ | 0 < y})
        ∩ ((fun C : ℝ ↦ K + b * C) ⁻¹' {y : ℝ | 0 < y})
        = {C : ℝ | 0 < S + a * C ∧ 0 < K + b * C} := by
      ext C
      simp [Set.mem_inter_iff]
    rw [← heq]
    exact inter_mem h1 h2
  filter_upwards [hmem] with C hC
  have hC' : 0 < S + a * C ∧ 0 < K + b * C := hC
  exact MathFin.Contracts.BlackScholes.price_europeanCall_eq_bsCallFormula hW hWmeas hTH
    hC'.1 hC'.2 hσ hT

/-- **The proxy's first-order dividend sensitivity**: at the closed-form coefficients
`a = gsProxyCoefA`, `b = gsProxyCoefB`, the delta-matching equation of the 2×2 system
turns the market-price derivative into the dividend sensitivity itself — the paper's
first-order statement. -/
theorem spotStrikeProxy_firstOrder {T H : ℝ≥0} (hTH : T ≤ H) {S K r σ t : ℝ} (hS : 0 < S)
    (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {m : ℝ} :
    HasDerivAt
      (fun C : ℝ ↦ MathFin.Contracts.BlackScholes.market μ hWmeas
        (S + gsProxyCoefA S K r σ T t * C) m r σ |>.price
        (MathFin.Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (MathFin.Contracts.europeanCall (K + gsProxyCoefB S K r σ T t * C) T))
      (-rexp (-(r * t)) * Phi (gsD S K r σ T t)) 0 := by
  have hmp : HasDerivAt
      (fun C : ℝ ↦ MathFin.Contracts.BlackScholes.market μ hWmeas
        (S + gsProxyCoefA S K r σ T t * C) m r σ |>.price
        (MathFin.Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (MathFin.Contracts.europeanCall (K + gsProxyCoefB S K r σ T t * C) T))
      (Phi (bsd1 S K r σ T) * gsProxyCoefA S K r σ T t
        - rexp (-(r * T)) * Phi (bsd2 S K r σ T) * gsProxyCoefB S K r σ T t) 0 :=
    marketPrice_gsProxy hTH hS hK hσ hT (gsProxyCoefA S K r σ T t)
      (gsProxyCoefB S K r σ T t) hW hWmeas
  rw [(gsProxyCoef_solve hσ hT).1] at hmp
  exact hmp

end MathFin
