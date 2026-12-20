/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.StockSeries

/-!
# Finite coefficient formula for the scaled exponential increment

For a power series `a` with zero constant term, the `n`-th coefficient of `s (exp a - 1)` with
`n > 0` is the finite sum `s ∑_{k = 1}^{n} coeff n (a ^ k) / k!`: powers of order above `n` do
not contribute.

## Main results

* `coeff_stockSeries_sub_one`: the finite formula for `coeff n (C s * (stockSeries a - 1))`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

power series, formal exponential, coefficient formula, MSC 12H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open PowerSeries

/-- For `coeff 0 a = 0` and `n > 0`, the `n`-th coefficient of `s (exp a - 1)` is
`s ∑_{k = 1}^{n} coeff n (a ^ k) / k!`: only powers of order one through `n` contribute. -/
theorem coeff_stockSeries_sub_one {a : PowerSeries ℂ} (ha : coeff 0 a = 0)
    (s : ℂ) {n : ℕ} (hn : 0 < n) :
    coeff n (C s * (stockSeries a - 1)) =
      s * ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℂ)⁻¹ * coeff n (a ^ k) := by
  rw [coeff_zero_eq_constantCoeff] at ha
  rw [coeff_C_mul, map_sub, coeff_one, ite_eq_right hn.ne', sub_zero, stockSeries,
    coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  simp only [coeff_exp, one_div, map_inv₀, map_natCast, smul_eq_mul]
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra! h
    have : k = 0 := by omega
    simp [this, coeff_one, hn.ne'] at hk
  · by_contra! h
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ha) k) n h
    exact hk (by rw [hz, mul_zero])

end MathFinLib.BlackScholes.AmericanPut.Hyper
