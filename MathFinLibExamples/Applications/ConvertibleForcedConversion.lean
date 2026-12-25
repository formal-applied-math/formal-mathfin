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
price, the holder of a called bond takes the shares. On the tree with default the bond is then worth
exactly the shares (`convertibleBondPrice_eq_of_call_le`), so the premium over conversion is gone.

The issuer's call is worth the difference between the bond that cannot be called, which is the
straight bond plus American calls, and the callable one. This difference is never negative
(`issuerCall_nonneg`), and at a node of forced conversion it is the whole premium over the shares
(`issuerCall_eq_of_call_le`).

Inputs: a tree with `d < e^{r+λ} < u`, `0 ≤ λ`, `0 ≤ r + λ`, a positive conversion ratio, and
non-negative face and recovery. Limits: no coupon, no dividend, no notice period for the call, and a
constant default intensity.
-/

@[expose] public section

namespace MathFinLib.Examples.ConvertibleForcedConversion

open MathFinLib

variable {u d r lam : ℝ} (b : ConvertibleTerms)

/-- **Forced conversion**: before maturity, at a stock price where the shares are worth at least the
call price, the bond is worth the shares. -/
theorem convertibleBondPrice_eq_of_call_le (n : ℕ) {S : ℝ} (hS : b.call ≤ b.ratio * S) :
    convertibleBondPrice u d r lam b (n + 1) S = b.ratio * S :=
  le_antisymm ((convertibleBondPrice_succ_le b n S).trans_eq (max_eq_right hS))
    (ratio_mul_le_convertibleBondPrice b _ S)

/-- What the issuer's call takes from the holder: the bond that cannot be called, less the callable
one. -/
noncomputable def issuerCall (u d r lam : ℝ) (b : ConvertibleTerms) (n : ℕ) (S : ℝ) : ℝ :=
  defaultableBondPrice r lam b.face b.recovery n
    + b.ratio * americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) n S
    - convertibleBondPrice u d r lam b n S

/-- The issuer's call is worth at least zero. -/
theorem issuerCall_nonneg (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam) (hr : 0 ≤ r + lam)
    (hκ : 0 < b.ratio) (hF : 0 ≤ b.face) (hR : 0 ≤ b.recovery) (n : ℕ) (S : ℝ) :
    0 ≤ issuerCall u d r lam b n S :=
  sub_nonneg.2 (convertibleBondPrice_le_bond_add_americanCall b hna hlam hr hκ hF hR n S)

/-- At a node of forced conversion the issuer's call is worth the whole premium of the bond that
cannot be called over the shares. -/
theorem issuerCall_eq_of_call_le (n : ℕ) {S : ℝ} (hS : b.call ≤ b.ratio * S) :
    issuerCall u d r lam b (n + 1) S
      = defaultableBondPrice r lam b.face b.recovery (n + 1)
        + b.ratio * americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) (n + 1) S
        - b.ratio * S := by
  rw [issuerCall, convertibleBondPrice_eq_of_call_le b n hS]

end MathFinLib.Examples.ConvertibleForcedConversion
