/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import MathFin.Choice.Performance.Ratios
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Backtest statistics: sample Sharpe ratio, CAGR, annualized volatility

Three performance statistics computed from a finite return sample or wealth path, stated as
exact deterministic identities over the sample. They live beside the drawdown cluster of
`MathFin.maximumDrawdown` and relate to the population Sharpe ratio `MathFin.sharpeRatio`.

The sample convention here is the *population* standard deviation (the denominator is the
number of observations `n`), matching the identities below; the unbiased `n - 1` estimator
is a different statistic and is not formalized.

This module records definitions and exact identities only. No distribution theory is
claimed: the sampling distribution of the sample Sharpe ratio and its standard error are out
of scope, and the `√p` annualization is an identity of definitions, not a sampling theorem.

Junk values are stated at the boundary: at the empty sample the mean and standard deviation
are `0` (`sampleMeanReturn_empty`, `sampleStdReturn_empty`); at a zero-variance sample the standard
deviation is `0` and the sample Sharpe is the junk `0`, not a Sharpe ratio of anything
(`sampleStdReturn_eq_zero_of_const`, `sampleSharpe_junk_of_std_zero`); at a non-positive
frequency `p` the annualized volatility and the sample Sharpe are the junk `0`
(`annualizedVol_junk_of_p_nonpos`, `sampleSharpe_junk_of_p_nonpos`); at zero
initial wealth CAGR is the junk `-1`, not a growth rate (`cagr_junk_of_E_init_zero`, at
nonzero `p` and positive `n`); at zero observed periods CAGR is the junk `0`, a growth rate
of no path (`cagr_junk_of_n_zero`).

## Main definitions

* `sampleMeanReturn`: the sample mean `(∑ i, r i) / n` of a finite return sample `r : Fin n → ℝ`.
* `sampleStdReturn`: the sample standard deviation, population convention
  `√((∑ i, (r i - m) ^ 2) / n)` with `m = sampleMeanReturn r`.
* `annualizedVol`: the annualized volatility `√p · sampleStdReturn r` at `p` periods per year.
* `sampleSharpe`: the sample Sharpe ratio `√p · mean(r - r_f) / std(r - r_f)`.
* `cagr`: the compound annual growth rate `(E_final / E_init) ^ (p / n) - 1` over `n`
  observed periods at `p` periods per year.

## Main results

* `sampleSharpe_eq_sharpeRatio_sample`: the sample Sharpe ratio equals `√p · sharpeRatio`
  evaluated at the sample's own mean and standard deviation, at a nonempty sample — the
  bridge to the population Sharpe ratio of `MathFin.Choice.Performance.Ratios`.
* `annualizedVol_freq_rescale`: reinterpreting the same sample at a new period frequency
  multiplies the annualized volatility by `√(p' / p)`, at positive frequencies `p` and `p'`.
* `annualizedVol_scale`: scaling every return by `c ≥ 0` scales the annualized volatility
  by `c`.
* `sampleMeanReturn_const_sub`, `sampleStdReturn_const_sub`: the mean-shift identities the
  bridge rests on. `sampleStdReturn_scale`: the homogeneity identity behind
  `annualizedVol_scale`.
* `sampleStdReturn_eq_zero_of_const`, `sampleStdReturn_one`: every zero-variance sample, the
  single-observation sample included, has standard deviation `0`.
* `sampleStdReturn_two_points`: the two-point sample's standard deviation is `|a - b| / 2`,
  which pins the population convention the identities use.
* `cagr_eq_log_form`: CAGR equals its log form `exp((p / n) * (ln E_final - ln E_init)) - 1`
  at positive wealth levels.
* `cagr_one_period`: over one observed period the exponent is `p`.
* `cagr_total_loss_of_E_final_zero`: at zero final wealth the CAGR is `-1` — the
  total-loss rate at positive initial wealth (the same value the zero-wealth junk corner
  gives at `E_init = 0`).
* `sampleMeanReturn_empty`, `sampleStdReturn_empty`, `annualizedVol_junk_of_p_nonpos`,
  `sampleSharpe_junk_of_p_nonpos`, `sampleSharpe_junk_of_std_zero`,
  `cagr_junk_of_E_init_zero`, `cagr_junk_of_n_zero`: the junk values at the boundary.

## References

* [W. F. Sharpe, *The Sharpe Ratio*][Sharpe1994]
* [A. W. Lo, *The Statistics of Sharpe Ratios*][Lo2002]
* [C. Bacon, *Practical Portfolio Performance Measurement and Attribution*][Bacon2008]

## Tags

Sharpe ratio, CAGR, compound annual growth rate, annualized volatility, backtest statistics,
performance measurement, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFin

/-- Sample mean of a finite return sample: `(∑ i, r i) / n`. At the empty sample this is
the junk `0` (`sampleMeanReturn_empty`). -/
noncomputable def sampleMeanReturn {n : ℕ} (r : Fin n → ℝ) : ℝ := (∑ i, r i) / n

/-- Sample standard deviation of a finite return sample, population convention (the
denominator is the number of observations `n`): `√((∑ i, (r i - m) ^ 2) / n)` with
`m = sampleMeanReturn r`. At the empty sample this is the junk `0` (`sampleStdReturn_empty`); every
zero-variance sample, the single-observation sample included, has standard deviation `0`
(`sampleStdReturn_eq_zero_of_const`, `sampleStdReturn_one`). -/
noncomputable def sampleStdReturn {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i, (r i - sampleMeanReturn r) ^ 2) / n)

/-- Annualized volatility of a finite return sample: `√p · sampleStdReturn r` at `p` periods per
year. The `√p` factor annualizes a per-period standard deviation; here it is a definition,
not a sampling theorem. At a non-positive `p` the value is the junk `0`
(`annualizedVol_junk_of_p_nonpos`). -/
noncomputable def annualizedVol (p : ℝ) {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  Real.sqrt p * sampleStdReturn r

/-- Sample Sharpe ratio of a finite return sample at the risk-free rate `r_f` and `p`
periods per year: `√p · mean(r - r_f) / std(r - r_f)`. At a zero-variance sample the
denominator is `0` and the value is the junk `0`, not a Sharpe ratio of anything
(`sampleSharpe_junk_of_std_zero`); at a non-positive frequency `p` the value is the junk
`0` for every sample (`sampleSharpe_junk_of_p_nonpos`);
`sampleSharpe_eq_sharpeRatio_sample` is the bridge to the population `sharpeRatio`. -/
noncomputable def sampleSharpe (p r_f : ℝ) {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  Real.sqrt p * (sampleMeanReturn (fun i => r i - r_f) / sampleStdReturn (fun i => r i - r_f))

/-- Compound annual growth rate of a wealth level moving from `E_init` to `E_final` over
`n` observed periods at `p` periods per year: `(E_final / E_init) ^ (p / n) - 1`. At
`E_init = 0` with nonzero `p` and positive `n` the value is the junk `-1`, not a growth rate
(`cagr_junk_of_E_init_zero`); at `n = 0` the value is the junk `0` for every base
(`cagr_junk_of_n_zero`); at a negative base the real power is junk, so the identities
carry positivity hypotheses; at the zero base `E_final = 0` the value is `-1` — the honest
total-loss rate at positive `E_init`, the junk value of the zero-wealth corner otherwise
(`cagr_total_loss_of_E_final_zero`). -/
noncomputable def cagr (p : ℝ) (n : ℕ) (E_init E_final : ℝ) : ℝ :=
  (E_final / E_init) ^ (p / n) - 1

/-- Subtracting a constant `c` from every observation subtracts `c` from the sample mean
of a nonempty sample (at the empty sample the mean is the junk `0`, so the identity needs
`0 < n`). -/
theorem sampleMeanReturn_const_sub {n : ℕ} (r : Fin n → ℝ) (hn : 0 < n) (c : ℝ) :
    sampleMeanReturn (fun i => r i - c) = sampleMeanReturn r - c := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hcn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hsum : ∑ i, (r i - c) = (∑ i, r i) - n * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
  unfold sampleMeanReturn
  rw [hsum, sub_div]
  field_simp

/-- Subtracting a constant `c` from every observation leaves the sample standard deviation
unchanged: the deviations from the mean, `r i - sampleMeanReturn r`, do not move. -/
theorem sampleStdReturn_const_sub {n : ℕ} (r : Fin n → ℝ) (c : ℝ) :
    sampleStdReturn (fun i => r i - c) = sampleStdReturn r := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    simp [sampleStdReturn, sampleMeanReturn]
  · have hsum : ∑ i, ((r i - c) - (sampleMeanReturn r - c)) ^ 2
        = ∑ i, (r i - sampleMeanReturn r) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    unfold sampleStdReturn
    rw [sampleMeanReturn_const_sub r hn0 c, hsum]

/-- Scaling every return by `c` scales the sample standard deviation by `|c|`. -/
theorem sampleStdReturn_scale {n : ℕ} (r : Fin n → ℝ) (c : ℝ) :
    sampleStdReturn (fun i => c * r i) = |c| * sampleStdReturn r := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    simp [sampleStdReturn, sampleMeanReturn]
  · have hmean : sampleMeanReturn (fun i => c * r i) = c * sampleMeanReturn r := by
      unfold sampleMeanReturn
      simp only []
      rw [mul_div_assoc', Finset.mul_sum]
    have hsum : ∑ i, (c * r i - c * sampleMeanReturn r) ^ 2
        = c ^ 2 * ∑ i, (r i - sampleMeanReturn r) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold sampleStdReturn
    rw [hmean, hsum, ← mul_div_assoc', Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- A constant (zero-variance) return sample has standard deviation `0` — the degenerate
case where a Sharpe ratio carries no information. Any single-observation sample is such a
sample (`sampleStdReturn_one`). -/
theorem sampleStdReturn_eq_zero_of_const {n : ℕ} {c : ℝ} (r : Fin n → ℝ) (hc : ∀ i, r i = c) :
    sampleStdReturn r = 0 := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    simp [sampleStdReturn, sampleMeanReturn]
  · have hm : sampleMeanReturn r = c := by
      unfold sampleMeanReturn
      rw [Finset.sum_congr rfl fun i _ => by rw [hc i], Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin]
      field_simp
    unfold sampleStdReturn
    rw [hm]
    have hsum : ∑ i, (r i - c) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hc i, sub_self, zero_pow (by norm_num)]
    rw [hsum, zero_div, Real.sqrt_zero]

/-- A single observation has standard deviation `0` under the population convention. -/
theorem sampleStdReturn_one (r : Fin 1 → ℝ) : sampleStdReturn r = 0 := by
  have h : ∀ i, r i = r 0 := fun i => by rw [Subsingleton.elim i 0]
  exact sampleStdReturn_eq_zero_of_const r h

/-- The sample standard deviation of a two-point sample `a, b` is `|a - b| / 2` — the
population convention (dividing by the observation count `n = 2`) in action. Under the
unbiased `n - 1` convention the value would be `|a - b| / √2`, so this theorem pins the
convention. -/
theorem sampleStdReturn_two_points (a b : ℝ) :
    sampleStdReturn (fun i : Fin 2 => if i = 0 then a else b) = |a - b| / 2 := by
  have hm : sampleMeanReturn (fun i : Fin 2 => if i = 0 then a else b) = (a + b) / 2 := by
    unfold sampleMeanReturn
    simp only []
    rw [Fin.sum_univ_two]
    norm_num
  have hsq : ∑ i : Fin 2,
      ((fun i : Fin 2 => if i = 0 then a else b) i - (a + b) / 2) ^ 2 = (a - b) ^ 2 / 2 := by
    simp only []
    rw [Fin.sum_univ_two]
    simp
    ring
  unfold sampleStdReturn
  rw [hm, hsq]
  have hq : (a - b) ^ 2 / 2 / (2 : ℕ) = ((a - b) / 2) ^ 2 := by ring
  rw [hq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The empty sample's mean is the junk `0` (division by zero), not a statistic. -/
theorem sampleMeanReturn_empty (r : Fin 0 → ℝ) : sampleMeanReturn r = 0 := by
  simp [sampleMeanReturn]

/-- The empty sample's standard deviation is the junk `0`, not a statistic. -/
theorem sampleStdReturn_empty (r : Fin 0 → ℝ) : sampleStdReturn r = 0 := by
  simp [sampleStdReturn, sampleMeanReturn]

/-- Scaling every return by `c ≥ 0` scales the annualized volatility by `c`. -/
theorem annualizedVol_scale {n : ℕ} (p : ℝ) (r : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    annualizedVol p (fun i => c * r i) = c * annualizedVol p r := by
  unfold annualizedVol
  rw [sampleStdReturn_scale, abs_of_nonneg hc]
  ring

/-- Reinterpreting the same return sample at a new period frequency `p'` instead of `p`
multiplies the annualized volatility by `√(p' / p)` — the frequency-rescaling identity
behind the `√p` annualization, at positive frequencies `p` and `p'`. -/
theorem annualizedVol_freq_rescale {n : ℕ} {p p' : ℝ} (hp : 0 < p) (hp' : 0 < p')
    (r : Fin n → ℝ) :
    annualizedVol p' r = Real.sqrt (p' / p) * annualizedVol p r := by
  have hpp : p' / p * p = p' := by field_simp
  unfold annualizedVol
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hp'.le hp.le), hpp]

/-- At a non-positive frequency `p` the annualized volatility is the junk `0`. -/
theorem annualizedVol_junk_of_p_nonpos {n : ℕ} {p : ℝ} (hp : p ≤ 0) (r : Fin n → ℝ) :
    annualizedVol p r = 0 := by
  unfold annualizedVol
  rw [Real.sqrt_eq_zero_of_nonpos hp, zero_mul]

/-- The sample Sharpe ratio equals `√p` times the population `sharpeRatio` evaluated at
the sample's own mean and standard deviation: the sample statistic is the population
formula applied to the sample estimates, at a nonempty sample (the shift identity the
proof consumes needs `0 < n`). At a zero-variance sample both sides are the junk `0`. -/
theorem sampleSharpe_eq_sharpeRatio_sample {n : ℕ} (r : Fin n → ℝ) (p r_f : ℝ) (hn : 0 < n) :
    sampleSharpe p r_f r =
      Real.sqrt p * sharpeRatio (sampleMeanReturn r) r_f (sampleStdReturn r) := by
  unfold sampleSharpe sharpeRatio
  rw [sampleMeanReturn_const_sub r hn r_f, sampleStdReturn_const_sub]

/-- At a zero-variance sample the sample Sharpe ratio is the junk `0`: the denominator is
`0` and the value carries no Sharpe-ratio meaning. -/
theorem sampleSharpe_junk_of_std_zero {n : ℕ} (r : Fin n → ℝ) (p r_f : ℝ)
    (h : sampleStdReturn r = 0) : sampleSharpe p r_f r = 0 := by
  unfold sampleSharpe
  rw [sampleStdReturn_const_sub r r_f, h, div_zero, mul_zero]

/-- At a non-positive frequency `p` the sample Sharpe ratio is the junk `0`: `√p = 0`
kills the product for every sample, whatever its variance. -/
theorem sampleSharpe_junk_of_p_nonpos {n : ℕ} {p : ℝ} (hp : p ≤ 0) (r_f : ℝ)
    (r : Fin n → ℝ) : sampleSharpe p r_f r = 0 := by
  unfold sampleSharpe
  rw [Real.sqrt_eq_zero_of_nonpos hp, zero_mul]

/-- CAGR equals its log form: for positive wealth levels,
`(E_final / E_init) ^ (p / n) - 1 = exp((p / n) * (ln E_final - ln E_init)) - 1`. -/
theorem cagr_eq_log_form {p : ℝ} {n : ℕ} {E_init E_final : ℝ} (hEi : 0 < E_init)
    (hEf : 0 < E_final) :
    cagr p n E_init E_final =
      Real.exp ((p / n) * (Real.log E_final - Real.log E_init)) - 1 := by
  unfold cagr
  rw [Real.rpow_def_of_pos (div_pos hEf hEi),
    Real.log_div (ne_of_gt hEf) (ne_of_gt hEi),
    mul_comm (Real.log E_final - Real.log E_init) (p / n)]

/-- At zero initial wealth, with nonzero `p` and positive `n`, CAGR is the junk `-1`: the
division-by-zero convention makes the base `0` and the value `-1`, not a growth rate of
anything (at `p = 0` the exponent is `0` and the value is `0`). -/
theorem cagr_junk_of_E_init_zero {p : ℝ} {n : ℕ} (hp : p ≠ 0) (hn : 0 < n) (E_final : ℝ) :
    cagr p n 0 E_final = -1 := by
  have hcn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hn)
  unfold cagr
  rw [div_zero, Real.zero_rpow (div_ne_zero hp hcn), zero_sub]

/-- At zero final wealth, nonzero `p` and positive `n`, CAGR is `-1`: the base is `0` and
`0 ^ (p / n) = 0`. At positive initial wealth this is the honest total-loss rate, not a
junk value; at zero initial wealth the same value arises from the junk division of
`cagr_junk_of_E_init_zero`. -/
theorem cagr_total_loss_of_E_final_zero {p : ℝ} {n : ℕ} (hp : p ≠ 0) (hn : 0 < n)
    (E_init : ℝ) : cagr p n E_init 0 = -1 := by
  have hcn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hn)
  unfold cagr
  rw [zero_div, Real.zero_rpow (div_ne_zero hp hcn), zero_sub]

/-- At zero observed periods CAGR is the junk `0` for every base: the exponent `p / n`
is `0` and `x ^ 0 = 1`, so the value is `1 - 1` — a growth rate of no path. -/
theorem cagr_junk_of_n_zero (p : ℝ) (E_init E_final : ℝ) :
    cagr p 0 E_init E_final = 0 := by
  unfold cagr
  rw [Nat.cast_zero, div_zero, Real.rpow_zero, sub_self]

/-- Over one observed period the CAGR exponent is `p`. -/
theorem cagr_one_period (p : ℝ) (E_init E_final : ℝ) :
    cagr p 1 E_init E_final = (E_final / E_init) ^ p - 1 := by
  unfold cagr
  rw [Nat.cast_one, div_one]

end MathFin
