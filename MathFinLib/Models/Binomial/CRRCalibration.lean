/-
Copyright (c) 2026 Adam Benenson, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson, Raphael Coelho
-/
module

public import MathFinLib.Models.Binomial.Model
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative calibration of the Cox–Ross–Rubinstein cash row

For positive volatility and maturity and any real interest rate, the CRR risk-neutral up
probability lies in `[1/4, 3/4]` at every step count at or above the explicit cutoff. The
mean and variance of the discrete CRR log-return row differ from those of the Black–Scholes
log return by explicit bounds of order `1/n`.

## Main definitions

* `crrStep` is the time elapsed in one step of the tree.
* `crrUp` is the stock-price multiplier on an up move.
* `crrDown` is the stock-price multiplier on a down move.
* `crrPerStepRate` is the continuously compounded rate over one time step.
* `crrProb` is the risk-neutral probability of an up move.
* `crrCalibrationScale` bounds the magnitude of the signed weight relative to the log step.
* `crrCalibrationDrift` bounds the cubic remainder in the signed weight.
* `crrCalibrationCutoff` is the natural step cutoff.
* `CRRCalibration` records the resulting finite-row bounds.

## Main results

* `crr_calibration` proves the bounds at every step count at or above the cutoff.

## References

* [J. C. Cox et al., *Option pricing*][CoxRossRubinstein1979], §3, for the CRR model.
* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], §1.2
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 21.1

## Tags

Cox–Ross–Rubinstein, no arbitrage, binomial convergence, MSC 91G20, MSC 60F05
-/

@[expose] public section

namespace MathFinLib

/-- CRR step size: `Δt = T / n`. -/
noncomputable def crrStep (T : ℝ) (n : ℕ) : ℝ := T / n

/-- CRR up-factor: `u_n = exp(σ √(T/n))`. -/
noncomputable def crrUp (σ T : ℝ) (n : ℕ) : ℝ := Real.exp (σ * Real.sqrt (crrStep T n))

/-- CRR down-factor: `d_n = exp(-σ √(T/n))`. -/
noncomputable def crrDown (σ T : ℝ) (n : ℕ) : ℝ := Real.exp (-(σ * Real.sqrt (crrStep T n)))

/-- CRR per-step continuously-compounded rate: `r · Δt = r T / n`. -/
noncomputable def crrPerStepRate (r T : ℝ) (n : ℕ) : ℝ := r * crrStep T n

/-- CRR risk-neutral up-probability: the one-period `crrUpProb` of the CRR factors and per-step
rate. -/
noncomputable abbrev crrProb (r σ T : ℝ) (n : ℕ) : ℝ :=
  crrUpProb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)

/-- Linear envelope for the magnitude of the centered signed CRR step weight. -/
noncomputable def crrCalibrationScale (r σ : ℝ) : ℝ := 2 * |r / σ ^ 2| + 1

/-- Cubic remainder constant for the centered signed CRR step weight. -/
noncomputable def crrCalibrationDrift (r σ : ℝ) : ℝ :=
  (r / σ ^ 2) ^ 2 + 1 / 12 + (|r / σ ^ 2| + 1 / 2) / 3

/-- A positive cutoff ensuring that the CRR cash row has bounded Bernoulli probabilities. -/
noncomputable def crrCalibrationCutoff (r σ T : ℝ) : ℕ :=
  max 1 ⌈4 * (crrCalibrationScale r σ) ^ 2 * (σ ^ 2 * T)⌉₊

/-- The variance-envelope multiplier is at least one. -/
theorem one_le_crrCalibrationScale (r σ : ℝ) : 1 ≤ crrCalibrationScale r σ := by
  unfold crrCalibrationScale
  linarith only [abs_nonneg (r / σ ^ 2)]

/-- The drift-envelope multiplier is nonnegative. -/
theorem crrCalibrationDrift_nonneg (r σ : ℝ) : 0 ≤ crrCalibrationDrift r σ := by
  unfold crrCalibrationDrift
  linarith only [sq_nonneg (r / σ ^ 2), abs_nonneg (r / σ ^ 2)]

/-- The calibration cutoff is strictly positive. -/
theorem crrCalibrationCutoff_pos (r σ T : ℝ) : 0 < crrCalibrationCutoff r σ T := by
  change 1 ≤ max 1 _
  exact le_max_left 1 _

/-- Quantitative parameters of the CRR cash row with positive volatility and maturity.
The variance is the square of the affine scale of the standardized Bernoulli sum. -/
structure CRRCalibration (r σ T : ℝ) (n : ℕ) : Prop where
  steps_pos : 0 < n
  noArb : BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
  prob_lower : 1 / 4 ≤ crrProb r σ T n
  prob_upper : crrProb r σ T n ≤ 3 / 4
  drift_error :
    |(n : ℝ) * (σ * Real.sqrt (crrStep T n)) * (2 * crrProb r σ T n - 1) -
      (r - σ ^ 2 / 2) * T| ≤ crrCalibrationDrift r σ * (σ ^ 2 * T) ^ 2 / (n : ℝ)
  variance_lower : 3 / 4 * (σ ^ 2 * T) ≤
    (2 * (σ * Real.sqrt (crrStep T n)) *
      Real.sqrt ((n : ℝ) * crrProb r σ T n * (1 - crrProb r σ T n))) ^ 2
  variance_deficit_nonneg : 0 ≤ σ ^ 2 * T -
    (2 * (σ * Real.sqrt (crrStep T n)) *
      Real.sqrt ((n : ℝ) * crrProb r σ T n * (1 - crrProb r σ T n))) ^ 2
  variance_deficit_le : σ ^ 2 * T -
    (2 * (σ * Real.sqrt (crrStep T n)) *
      Real.sqrt ((n : ℝ) * crrProb r σ T n * (1 - crrProb r σ T n))) ^ 2 ≤
    (crrCalibrationScale r σ) ^ 2 * (σ ^ 2 * T) ^ 2 / (n : ℝ)

/-- Linear and cubic bounds for the centered CRR up weight on a symmetric log step. -/
private theorem crrUpProb_signed_weight_bounds {a b rateRatio : ℝ} (ha1 : a ≤ 1)
    (hb1 : |b| ≤ 1) (hb : b = rateRatio * a ^ 2)
    (hna : BinomialNoArb (Real.exp a) (Real.exp (-a)) b) :
    let m := 2 * crrUpProb (Real.exp a) (Real.exp (-a)) b - 1
    |m| ≤ (2 * |rateRatio| + 1) * a ∧
      |m - (rateRatio - 1 / 2) * a| ≤
        (rateRatio ^ 2 + 1 / 12 + (|rateRatio| + 1 / 2) / 3) * a ^ 3 := by
  intro m
  have ha0 : 0 < a := by linarith only [Real.exp_lt_exp.mp hna.d_lt_u]
  have hm : m * Real.sinh a = Real.exp b - Real.cosh a := by
    dsimp only [m]
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith only [crrUpProb_mul_up_add _ _ _ hna]
  have hsa : a ≤ Real.sinh a := Real.self_le_sinh_iff.mpr ha0.le
  -- The even and odd parts of the same two Taylor expansions control both hyperbolic terms.
  have haAbs : |a| ≤ 1 := by rwa [abs_of_pos ha0]
  have hTaylorPos := Real.exp_bound (n := 4) haAbs (by decide)
  have hTaylorNeg := Real.exp_bound (n := 4) (x := -a) (by rwa [abs_neg]) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos ha0] at hTaylorPos hTaylorNeg
  rw [abs_le] at hTaylorPos hTaylorNeg
  have hcosh : |Real.cosh a - 1 - a ^ 2 / 2| ≤ a ^ 4 / 12 := by
    rw [Real.cosh_eq, abs_le]
    constructor
    · linarith only [hTaylorPos.1, hTaylorNeg.1, pow_nonneg ha0.le 4]
    · linarith only [hTaylorPos.2, hTaylorNeg.2, pow_nonneg ha0.le 4]
  have hcosh_unit : |Real.cosh a - 1| ≤ a ^ 2 := by
    have hpow : a ^ 4 ≤ a ^ 2 := pow_le_pow_of_le_one ha0.le ha1 (by decide)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh a))]
    linarith only [(abs_le.mp hcosh).2, hpow, sq_nonneg a]
  have hsinh : |Real.sinh a - a| ≤ a ^ 3 / 3 := by
    have hpow : a ^ 4 ≤ a ^ 3 := pow_le_pow_of_le_one ha0.le ha1 (by decide)
    rw [abs_of_nonneg (sub_nonneg.mpr hsa), Real.sinh_eq]
    linarith only [hTaylorPos.2, hTaylorNeg.1, hpow, pow_nonneg ha0.le 3]
  have hs0 : 0 ≤ Real.sinh a := ha0.le.trans hsa
  have hab : |b| = |rateRatio| * a ^ 2 := by rw [hb, abs_mul, abs_of_nonneg (sq_nonneg a)]
  constructor
  · refine le_of_mul_le_mul_right ?_ ha0
    calc
      |m| * a ≤ |m| * Real.sinh a := mul_le_mul_of_nonneg_left hsa (abs_nonneg m)
      _ = |Real.exp b - Real.cosh a| := by rw [← abs_of_nonneg hs0, ← abs_mul, hm]
      _ ≤ |Real.exp b - 1| + |Real.cosh a - 1| := by
        simpa only [abs_sub_comm (1 : ℝ)] using abs_sub_le (Real.exp b) 1 (Real.cosh a)
      _ ≤ 2 * |b| + a ^ 2 := add_le_add (Real.abs_exp_sub_one_le hb1)
        hcosh_unit
      _ = ((2 * |rateRatio| + 1) * a) * a := by rw [hab]; ring
  let c := rateRatio - 1 / 2
  let D := rateRatio ^ 2 + 1 / 12 + (|rateRatio| + 1 / 2) / 3
  have hcl : |c| ≤ |rateRatio| + 1 / 2 := by
    simpa [c, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      (abs_sub rateRatio (1 / 2 : ℝ))
  have hfactor : (m - c * a) * Real.sinh a =
      (Real.exp b - 1 - b) - (Real.cosh a - 1 - a ^ 2 / 2) - c * a * (Real.sinh a - a) := by
    rw [sub_mul, hm, hb]
    dsimp [c]
    ring
  have hexp : |Real.exp b - 1 - b| ≤ rateRatio ^ 2 * a ^ 4 := by
    calc
      |Real.exp b - 1 - b| ≤ b ^ 2 := Real.abs_exp_sub_one_sub_id_le hb1
      _ = rateRatio ^ 2 * a ^ 4 := by rw [hb]; ring
  have hprod : |c * a * (Real.sinh a - a)| ≤ ((|rateRatio| + 1 / 2) / 3) * a ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0.le]
    calc
      |c| * a * |Real.sinh a - a| ≤ (|rateRatio| + 1 / 2) * a * (a ^ 3 / 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcl ha0.le) hsinh
          (abs_nonneg _) (mul_nonneg (add_nonneg (abs_nonneg _) (by norm_num)) ha0.le)
      _ = ((|rateRatio| + 1 / 2) / 3) * a ^ 4 := by ring
  refine le_of_mul_le_mul_right ?_ ha0
  calc
    |m - c * a| * a ≤ |m - c * a| * Real.sinh a :=
      mul_le_mul_of_nonneg_left hsa (abs_nonneg _)
    _ = |(Real.exp b - 1 - b) - (Real.cosh a - 1 - a ^ 2 / 2) -
        c * a * (Real.sinh a - a)| := by
      calc
        |m - c * a| * Real.sinh a = |(m - c * a) * Real.sinh a| := by
          rw [abs_mul, abs_of_nonneg hs0]
        _ = _ := congrArg abs hfactor
    _ ≤ |Real.exp b - 1 - b| + |Real.cosh a - 1 - a ^ 2 / 2| +
        |c * a * (Real.sinh a - a)| := by
      refine (abs_sub _ _).trans ?_
      exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ rateRatio ^ 2 * a ^ 4 + a ^ 4 / 12 + ((|rateRatio| + 1 / 2) / 3) * a ^ 4 :=
      add_le_add (add_le_add hexp hcosh) hprod
    _ = (D * a ^ 3) * a := by dsimp [D]; ring

/-- From the explicit cutoff onward, the CRR row is arbitrage-free. The mean and variance
of its discrete log return approximate those of the Black–Scholes log return within the displayed
inverse-step bounds. The estimates apply to every real interest rate. -/
theorem crr_calibration {r σ T : ℝ} {n : ℕ} (hσ : 0 < σ) (hT : 0 < T)
    (hn : crrCalibrationCutoff r σ T ≤ n) : CRRCalibration r σ T n := by
  let a := σ * Real.sqrt (crrStep T n)
  let b := crrPerStepRate r T n
  let p := crrProb r σ T n
  let m := 2 * p - 1
  let V := σ ^ 2 * T
  let rateRatio := r / σ ^ 2
  let M := crrCalibrationScale r σ
  let D := crrCalibrationDrift r σ
  have hn0 : 0 < n := (crrCalibrationCutoff_pos r σ T).trans_le hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hV : 0 < V := mul_pos (pow_pos hσ 2) hT
  have hM : 1 ≤ M := one_le_crrCalibrationScale r σ
  have ha : 0 < a := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hT hnR))
  have ha2 : a ^ 2 = σ ^ 2 * crrStep T n := by
    have hstep : 0 ≤ crrStep T n := div_nonneg hT.le hnR.le
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hstep]
  have hb : b = rateRatio * a ^ 2 := by
    rw [ha2]
    dsimp [b, crrPerStepRate, rateRatio]
    field_simp [hσ.ne']
  have hVscale : (n : ℝ) * a ^ 2 = V := by
    rw [ha2]
    dsimp [crrStep, V]
    field_simp [hnR.ne']
  have hcut : 4 * M ^ 2 * V ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hMa : M * a ≤ 1 / 2 := by
    apply (sq_le_sq₀ (mul_nonneg hM0 ha.le) (by norm_num)).1
    have hsquare : (n : ℝ) * (4 * (M * a) ^ 2) = 4 * M ^ 2 * V := by
      rw [← hVscale]
      ring
    have hcut' : (n : ℝ) * (4 * (M * a) ^ 2) ≤ (n : ℝ) * 1 := by
      rwa [hsquare, mul_one]
    have hdiv := le_of_mul_le_mul_left hcut' hnR
    linarith only [hdiv]
  have ha_half : a ≤ 1 / 2 := by
    calc
      a = 1 * a := (one_mul _).symm
      _ ≤ M * a := mul_le_mul_of_nonneg_right hM ha.le
      _ ≤ 1 / 2 := hMa
  have hba : |b| ≤ a / 4 := by
    have hrateRatioa : |rateRatio| * a ≤ 1 / 4 := by
      change (2 * |rateRatio| + 1) * a ≤ 1 / 2 at hMa
      linarith only [hMa, ha.le]
    rw [hb, abs_mul, abs_of_nonneg (sq_nonneg a)]
    calc
      |rateRatio| * a ^ 2 = (|rateRatio| * a) * a := by ring
      _ ≤ (1 / 4) * a := mul_le_mul_of_nonneg_right hrateRatioa ha.le
      _ = a / 4 := by ring
  have hb1 : |b| ≤ 1 := by linarith only [hba, ha_half]
  have hba' := abs_le.mp hba
  have hna : BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) :=
    ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by change -a < b; linarith only [hba'.1, ha]),
      Real.exp_lt_exp.mpr (by change b < a; linarith only [hba'.2, ha])⟩
  obtain ⟨hmscale, hmdrift⟩ :=
    crrUpProb_signed_weight_bounds (by linarith only [ha_half]) hb1 hb hna
  have hmhalf : |m| ≤ 1 / 2 := hmscale.trans hMa
  have hmsigns := abs_le.mp hmhalf
  have hp0 : 1 / 4 ≤ p := by dsimp [m] at hmsigns; linarith only [hmsigns.1]
  have hp1 : p ≤ 3 / 4 := by dsimp [m] at hmsigns; linarith only [hmsigns.2]
  have hmean : (rateRatio - 1 / 2) * V = (r - σ ^ 2 / 2) * T := by
    dsimp [rateRatio, V]
    field_simp [hσ.ne']
  have hdrift : |(n : ℝ) * a * m - (r - σ ^ 2 / 2) * T| ≤ D * V ^ 2 / (n : ℝ) := by
    rw [← hmean, ← hVscale]
    have hscaling : (n : ℝ) * a * m - (rateRatio - 1 / 2) * ((n : ℝ) * a ^ 2) =
        ((n : ℝ) * a) * (m - (rateRatio - 1 / 2) * a) := by ring
    rw [hscaling, abs_mul, abs_of_nonneg (mul_nonneg hnR.le ha.le)]
    calc
      (n : ℝ) * a * |m - (rateRatio - 1 / 2) * a| ≤ (n : ℝ) * a * (D * a ^ 3) :=
        mul_le_mul_of_nonneg_left hmdrift (mul_nonneg hnR.le ha.le)
      _ = D * ((n : ℝ) * a ^ 2) ^ 2 / (n : ℝ) := (eq_div_iff hnR.ne').2 (by ring)
  have hs0 : 0 ≤ (n : ℝ) * p * (1 - p) :=
    mul_nonneg (mul_nonneg hnR.le (by linarith only [hp0])) (by linarith only [hp1])
  have hvariance : (2 * a * Real.sqrt ((n : ℝ) * p * (1 - p))) ^ 2 = V * (1 - m ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hs0, ← hVscale]
    dsimp [m]
    ring
  have hm2 : m ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs m]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hmhalf
  have hvar_lower : 3 / 4 * V ≤ V * (1 - m ^ 2) := by
    rw [mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm2]) hV.le
  have hdeficit : V - V * (1 - m ^ 2) = V * m ^ 2 := by ring
  have hdeficit_le : V - V * (1 - m ^ 2) ≤ M ^ 2 * V ^ 2 / (n : ℝ) := by
    rw [hdeficit]
    have hmscale2 : m ^ 2 ≤ (M * a) ^ 2 := by
      rw [← sq_abs m]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM0 ha.le)).2 hmscale
    calc
      V * m ^ 2 ≤ V * (M * a) ^ 2 := mul_le_mul_of_nonneg_left hmscale2 hV.le
      _ = M ^ 2 * V ^ 2 / (n : ℝ) := by
        apply (eq_div_iff hnR.ne').2
        rw [← hVscale]
        ring
  refine ⟨hn0, hna, hp0, hp1, hdrift, ?_, ?_, ?_⟩
  · change 3 / 4 * V ≤ (2 * a * Real.sqrt ((n : ℝ) * p * (1 - p))) ^ 2
    rwa [hvariance]
  · change 0 ≤ V - (2 * a * Real.sqrt ((n : ℝ) * p * (1 - p))) ^ 2
    rw [hvariance, hdeficit]
    exact mul_nonneg hV.le (sq_nonneg _)
  · change V - (2 * a * Real.sqrt ((n : ℝ) * p * (1 - p))) ^ 2 ≤ M ^ 2 * V ^ 2 / (n : ℝ)
    rwa [hvariance]

end MathFinLib
