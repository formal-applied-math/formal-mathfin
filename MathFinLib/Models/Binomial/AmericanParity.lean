/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Binomial.Binomial
public import MathFinLib.Models.Binomial.MertonAmericanCallTree

/-!
# American put–call parity bounds in the binomial tree

Put–call parity is an equality for European options only. For American options on an underlying
without dividends it becomes two inequalities. In the binomial tree with a nonnegative rate `r` per
step, a strike `K ≥ 0` and `n` steps,

  `S − K ≤ C − P ≤ S − K e^{−nr}`.

* **Upper bound.** The American call is worth the European call
  (`bermudanCallPrice_eq_binomialPrice`) and the American put at least the European put
  (`bermudanPrice_mono`), so `C − P` is at most the European difference, which parity gives
  (`binomialPrice_callPut_parity`).
* **Lower bound.** The European call plus `K` in cash minus the stock is worth at least the put's
  payoff at every node, and its one-period price is at most its current value, since cash that earns
  no interest loses `K (1 − e^{−r}) ≥ 0`. So it dominates the put with any exercise dates
  (`bermudanPrice_le_of_supermartingale_dominating`).

Both arguments work for every set `E` of numbers of steps remaining at which early exercise is
allowed, so the bounds are proved for the Bermudan pair; `E = univ` is the American pair.

## Main results

* `bermudanPrice_call_sub_put_mem_Icc` — `S − K ≤ C − P ≤ S − K e^{−nr}` for the call and the put
  with the same set `E` of numbers of steps remaining at which early exercise is allowed.
* `americanPrice_call_sub_put_mem_Icc` — the American case.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 11, eq. (11.7)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 5 (European put–call
  parity, used in the upper bound)

## Tags

American put–call parity, American option bounds, Bermudan option, early exercise, binomial tree,
supermartingale domination, MSC 91G20, MSC 60G40, JEL G13
-/

@[expose] public section

namespace MathFinLib

/-- **Put–call parity bounds for Bermudan options in the binomial tree.** Without arbitrage, with
`r ≥ 0` and `K ≥ 0`, the call and the put on an underlying without dividends that can be exercised
early when the number of steps remaining lies in the same set `E` satisfy
`S − K ≤ C − P ≤ S − K e^{−nr}` with `n` steps to maturity. -/
theorem bermudanPrice_call_sub_put_mem_Icc {u d r K : ℝ} (h : BinomialNoArb u d r)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (E : Set ℕ) (n : ℕ) (S : ℝ) :
    bermudanPrice E u d r (fun x ↦ max (x - K) 0) n S
        - bermudanPrice E u d r (fun x ↦ max (K - x) 0) n S
      ∈ Set.Icc (S - K) (S - K * Real.exp (-(n : ℝ) * r)) := by
  rw [bermudanCallPrice_eq_binomialPrice h hr hK]
  constructor
  · have hdom := bermudanPrice_le_of_supermartingale_dominating h E (fun x ↦ max (K - x) 0)
      (fun n S ↦ binomialPrice u d r (fun x ↦ max (x - K) 0) n S + K - S)
      (fun n _ S ↦ by
        have := call_intrinsic_le_binomialPrice h hr hK n S
        exact max_le (by linarith [(le_max_right _ _).trans this])
          (by linarith [(le_max_left _ _).trans this]))
      (fun n S ↦ by
        have hK' : Real.exp (-r) * K ≤ K :=
          mul_le_of_le_one_left hK (Real.exp_le_one_iff.2 (neg_nonpos.2 hr))
        rw [binomialPrice_succ_eq_onePeriod, binomialOptionPriceOnePeriod_eq_formula,
          binomialOptionPriceOnePeriod_eq_formula]
        linear_combination hK' - Real.exp (-r) * S * crrUpProb_mul_up_add u d r h
          - S * exp_neg_mul_exp r) n S
    linarith
  · linarith [binomialPrice_callPut_parity (K := K) h n S,
      (binomialPrice_le_bermudanPrice_le_americanPrice h (fun x ↦ max (K - x) 0) E n S).1]

/-- **American put–call parity bounds in the binomial tree** (Hull, eq. (11.7)): on an underlying
without dividends, with `r ≥ 0` and `K ≥ 0`, the American call and put satisfy
`S − K ≤ C − P ≤ S − K e^{−nr}` with `n` steps to maturity. This is
`bermudanPrice_call_sub_put_mem_Icc` with every date an exercise date. -/
theorem americanPrice_call_sub_put_mem_Icc {u d r K : ℝ} (h : BinomialNoArb u d r)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (n : ℕ) (S : ℝ) :
    americanPrice u d r (fun x ↦ max (x - K) 0) n S
        - americanPrice u d r (fun x ↦ max (K - x) 0) n S
      ∈ Set.Icc (S - K) (S - K * Real.exp (-(n : ℝ) * r)) :=
  bermudanPrice_call_sub_put_mem_Icc h hr hK Set.univ n S

end MathFinLib
