/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Forced conversion, and what the issuer's call is worth

An issuer calls a convertible bond to force conversion: once the shares are worth at least the call
price, the holder of a called bond takes the shares. On the tree with default the bond is then,
before maturity, worth exactly the shares (`convertibleBondPrice_eq_of_call_le`), and calling at
once is optimal for the issuer (`call_at_once_optimal`, from the saddle point
`convertibleBondPrice_saddle`).

The issuer's call is worth the straight bond plus American calls, less the callable bond
(`issuerCall`). The first two together are the same bond with a call price out of reach
(`issuerCall_eq_sub_of_unreachable`). The difference is never negative (`issuerCall_nonneg`), and at
a node of forced conversion it is the whole premium over the shares (`issuerCall_eq_of_call_le`).

**A tree in numbers.** In each of two steps the stock doubles, halves, or the issuer defaults, with
probabilities `8/15`, `4/15` and `1/5` (`e^r = 6/5`, `e^λ = 5/4`). The bond pays `63` at maturity
and `36` on default, and converts into two shares of `45`. Callable at `80`, it is worth `90`, and
the issuer should call at once (`sample_game`). Callable only at `228`, it is worth `102`
(`sample_unreachable`). So the issuer's call is worth `12` (`sample_issuerCall`).

Inputs: a tree with `0 < d < e^{r+λ} < u` and `0 ≤ λ`. The sign of the issuer's call also takes a
positive conversion ratio and a non-negative recovery, and the comparison with a call price out of
reach takes in addition `0 ≤ r + λ`, a non-negative face and a non-negative stock price.
Limits: no coupon, no dividend, no notice period for the call, and a constant default intensity.
-/

@[expose] public section

namespace MathFinLib.Examples.ConvertibleForcedConversion

open MeasureTheory MathFinLib

variable {u d r lam : ℝ} (b : ConvertibleTerms)

/-- **Forced conversion**: before maturity, at a stock price where the shares are worth at least the
call price, the bond is worth the shares. -/
theorem convertibleBondPrice_eq_of_call_le (n : ℕ) {S : ℝ} (hS : b.call ≤ b.ratio * S) :
    convertibleBondPrice u d r lam b (n + 1) S = b.ratio * S :=
  le_antisymm ((convertibleBondPrice_succ_le b n S).trans_eq (max_eq_right hS))
    (ratio_mul_le_convertibleBondPrice b _ S)

/-- **Calling at once is optimal for the issuer when the shares are worth the call price.** The
issuer who calls at step `0` pays at most the shares, whatever stopping time the holder converts at,
and no stopping time of the issuer brings the holder who converts at `conversionTime` below that. -/
theorem call_at_once_optimal (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam) (n : ℕ) {S₀ : ℝ}
    (hS : b.call ≤ b.ratio * S₀) :
    (∀ τ, IsStoppingTime flipFiltration τ →
        convertibleGameValue S₀ u d r lam b (n + 1) τ 0 ≤ b.ratio * S₀) ∧
      ∀ σ, IsStoppingTime flipFiltration σ → b.ratio * S₀ ≤
        convertibleGameValue S₀ u d r lam b (n + 1) (conversionTime S₀ u d r lam b (n + 1)) σ := by
  have hcall : callTime S₀ u d r lam b (n + 1) = 0 := funext fun ω ↦
    nonpos_iff_eq_zero.1 (hittingAfter_le_of_mem le_rfl (by
      simp [creditSpot, convertibleBondPrice_eq_of_call_le b n hS, hS]))
  have h := convertibleBondPrice_saddle b hna hlam S₀ (n + 1)
  rw [hcall, convertibleBondPrice_eq_of_call_le b n hS] at h
  exact h.symm

/-- What the issuer's call takes from the holder: the straight bond plus American calls, less the
callable bond. -/
noncomputable def issuerCall (u d r lam : ℝ) (b : ConvertibleTerms) (n : ℕ) (S : ℝ) : ℝ :=
  defaultableBondPrice r lam b.face b.recovery n
    + b.ratio * americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) n S
    - convertibleBondPrice u d r lam b n S

/-- The issuer's call is what the holder loses against the same bond with a call price `C` out of
reach. -/
theorem issuerCall_eq_sub_of_unreachable (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    (hr : 0 ≤ r + lam) (hκ : 0 < b.ratio) (hF : 0 ≤ b.face) (hR : 0 ≤ b.recovery) (n : ℕ)
    {S C : ℝ} (hS : 0 ≤ S)
    (hC : ∀ m, 1 ≤ m → m ≤ n → defaultableBondPrice r lam b.face b.recovery m
      + b.ratio * (S * u ^ (n - m)) ≤ C) :
    issuerCall u d r lam b n S
      = convertibleBondPrice u d r lam { b with call := C } n S
        - convertibleBondPrice u d r lam b n S := by
  rw [issuerCall, convertibleBondPrice_eq_bond_add_americanCall { b with call := C } hna hlam hr hκ
    hF hR n hS hC]

/-- The issuer's call is worth at least zero. -/
theorem issuerCall_nonneg (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    (hκ : 0 < b.ratio) (hR : 0 ≤ b.recovery) (n : ℕ) (S : ℝ) :
    0 ≤ issuerCall u d r lam b n S :=
  sub_nonneg.2 (convertibleBondPrice_le_bond_add_americanCall b hna hlam hκ hR n S)

/-- At a node of forced conversion the issuer's call is worth the whole premium of the straight bond
plus American calls over the shares. -/
theorem issuerCall_eq_of_call_le (n : ℕ) {S : ℝ} (hS : b.call ≤ b.ratio * S) :
    issuerCall u d r lam b (n + 1) S
      = defaultableBondPrice r lam b.face b.recovery (n + 1)
        + b.ratio * americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) (n + 1) S
        - b.ratio * S := by
  rw [issuerCall, convertibleBondPrice_eq_of_call_le b n hS]

/-! ### A two-step tree in numbers -/

/-- The rate per step: money grows by `6/5`. -/
noncomputable def rate : ℝ := Real.log (6 / 5)

/-- The default intensity per step: the issuer survives a step with probability `4/5`. -/
noncomputable def intensity : ℝ := Real.log (5 / 4)

/-- Two shares, face `63`, callable at `80`, recovery `36`. -/
def terms : ConvertibleTerms := ⟨2, 63, 80, 36⟩

private lemma exp_rate_add : Real.exp (rate + intensity) = 3 / 2 := by
  rw [rate, intensity, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  norm_num

private lemma sample_noArb : BinomialNoArb 2 (1 / 2) (rate + intensity) := by
  constructor <;> norm_num [exp_rate_add]

private lemma intensity_nonneg : 0 ≤ intensity := Real.log_nonneg (by norm_num)

private lemma rate_add_nonneg : 0 ≤ rate + intensity :=
  add_nonneg (Real.log_nonneg (by norm_num)) intensity_nonneg

private lemma rollback (Vu Vd R : ℝ) :
    creditOnePeriodPrice 2 (1 / 2) rate intensity Vu Vd R = (4 * Vu + 2 * Vd) / 9 + R / 6 := by
  rw [creditOnePeriodPrice_eq (by norm_num), binomialOptionPriceOnePeriod_eq_formula, crrUpProb,
    Real.exp_neg (rate + intensity), exp_rate_add, Real.exp_neg, Real.exp_neg, rate, intensity,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  ring

/-- **The issuer should call at once.** Two shares are worth `90`, more than the call price `80`.
Calling at step `0` costs the issuer at most `90` whatever the holder does, and no other stopping
time costs less against the holder's rule. -/
theorem sample_game :
    (∀ τ, IsStoppingTime flipFiltration τ →
        convertibleGameValue 45 2 (1 / 2) rate intensity terms 2 τ 0 ≤ 90) ∧
      ∀ σ, IsStoppingTime flipFiltration σ → 90
        ≤ convertibleGameValue 45 2 (1 / 2) rate intensity terms 2
          (conversionTime 45 2 (1 / 2) rate intensity terms 2) σ := by
  have h := call_at_once_optimal terms sample_noArb intensity_nonneg 1 (S₀ := 45)
    (by norm_num [terms])
  rwa [show terms.ratio * 45 = 90 by norm_num [terms]] at h

/-- With the call price at `228`, out of reach, the bond is worth `102`. -/
theorem sample_unreachable :
    convertibleBondPrice 2 (1 / 2) rate intensity { terms with call := 228 } 2 45 = 102 := by
  norm_num [convertibleBondPrice, rollback, terms]

private lemma straight_zero : defaultableBondPrice rate intensity 63 36 0 = 63 := by
  simp [defaultableBondPrice, zcbPrice_eq_formula, constantRateFactor,
    hazardSurvival_eq_const_survival, survivalProbability]

private lemma straight_succ (n : ℕ) : defaultableBondPrice rate intensity 63 36 (n + 1)
    = 2 / 3 * defaultableBondPrice rate intensity 63 36 n + 6 := by
  rw [defaultableBondPrice_succ (u := 2) (d := 1 / 2) (by norm_num), rollback]
  ring

/-- **The issuer's call is worth `12`**: `102` for the bond whose call price is out of reach, less
`90` for the callable one. -/
theorem sample_issuerCall : issuerCall 2 (1 / 2) rate intensity terms 2 45 = 12 := by
  rw [issuerCall_eq_sub_of_unreachable terms sample_noArb intensity_nonneg rate_add_nonneg
    (by norm_num [terms]) (by norm_num [terms]) (by norm_num [terms]) 2 (C := 228) (by norm_num) ?_,
    sample_unreachable, convertibleBondPrice_eq_of_call_le terms 1 (by norm_num [terms])]
  · norm_num [terms]
  · intro m h1 hm
    interval_cases m <;> norm_num [terms, straight_succ, straight_zero]

end MathFinLib.Examples.ConvertibleForcedConversion
