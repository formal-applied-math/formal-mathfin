/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Which settlement of a swaption is worth more?

A one-year option on a two-year annual payer swap, on a fair coin. If the coin shows tails, rates at
the expiry are zero. If it shows heads, the two-year swap rate is 25 %, and the one-year bond costs
`p`. The swap rate then fixes the two-year bond at `(4 - p)/5`. At `p = 4/5` the curve in this state
is flat; a larger `p` gives a rising curve, a smaller `p` a falling one. There is no discounting
before the expiry.

The cash annuity in the state heads is `36/25` whatever `p` is, since it reads the swap rate only.
The annuity of the bonds is `4(1 + p)/5`. So a rising curve favours physical settlement and a
falling curve cash settlement (`cash_le_physical`, `physical_le_cash`), for every strike `K ≥ 0`.

At `p = 3/4` and the forward swap rate `7/68` as the strike, cash settlement is worth more by the
factor `36/35` (`physical_lt_cash_at_forward`). The cash annuity decreases in the swap rate here as
always, so this property alone does not make the cash-settled swaption at the forward the cheaper
one.

The numbers are chosen for short fractions and not for realism. The example does not impose
Bagaria's remark that the cash annuity agrees with the bond annuity on average, and imposing it does
not rescue the claim: with the swap rate `1/20` on tails, a one-year bond `10441/10500` and a
two-year bond `199559/220500`, both annuities average `18188/11025`, the forward rate is
`24529/181880`, and cash settlement is still worth `36/35` times physical settlement.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §15.4

## Tags

cash-settled swaption, physical settlement, annuity, yield curve slope, MSC 91G30, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib MathFinLib.Contracts MathFinLib.Examples.FairCoin
open scoped NNReal

namespace MathFinLib.Examples.CashOrPhysicalSettlement

/-- The one-year and the two-year bond at the expiry. -/
noncomputable def bondAtExpiry (p : ℝ) : ℕ → Bool → ℝ
  | 1, true => p
  | 2, true => (4 - p) / 5
  | _, _ => 1

/-- The swap rate at the expiry: 25 % on heads, zero on tails. -/
noncomputable def swapRate : Bool → ℝ
  | true => 1 / 4
  | false => 0

/-- The stochastic discount factor: one up to the expiry at year one, then the bond prices. -/
noncomputable def discount (p : ℝ) (t : ℝ≥0) : Bool → ℝ :=
  if t ≤ 1 then fun _ ↦ 1 else if t ≤ 2 then bondAtExpiry p 1 else bondAtExpiry p 2

/-- The observed quantities: the swap rate (`0`), the bonds (`1`, `2`) and the cash annuity
(`3`). -/
noncomputable def observed (p : ℝ) : ℕ → ℝ≥0 → Bool → ℝ
  | 0, _ => swapRate
  | 3, _ => fun ω ↦ annCash 2 1 (swapRate ω)
  | i, _ => bondAtExpiry p i

/-- The expiry (`0`) and the payment dates (`1`, `2`). -/
noncomputable def date (i : ℕ) : ℝ≥0 := i + 1

/-- The physically settled payer swaption. -/
noncomputable abbrev physical (K : ℝ) : Contract ℕ := payerSwaption id (date 0) 2 1 K

/-- The cash-settled payer swaption. -/
noncomputable abbrev cash (K : ℝ) : Contract ℕ := cashSettledPayerSwaption 0 3 (date 0) K

private lemma discount_zero (p : ℝ) : discount p (date 0) = fun _ ↦ 1 := by simp [discount, date]

private lemma discount_one (p : ℝ) : discount p (date 1) = bondAtExpiry p 1 := by
  norm_num [discount, date]

private lemma discount_two (p : ℝ) : discount p (date 2) = bondAtExpiry p 2 := by
  norm_num [discount, date]

/-- The fair coin with these bonds is a swap model: the bonds are the conditional expectations of
the discount factor, and `swapRate` is their par swap rate. -/
theorem swapModel {p : ℝ} (hp : 0 < p) (hp4 : p < 4) :
    SwapModel law (Filtration.const ℝ≥0 ⊤ le_rfl) (discount p) (observed p) 0 id date 2 1 where
  δ_pos := one_pos
  n_pos := two_pos
  hasBondPrice i hi := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by have := Finset.mem_Icc.1 hi; omega
    all_goals
      refine ⟨fun ω ↦ by simp [discount_zero], .of_finite, ae_of_all _ fun ω ↦ ?_⟩
      rw [bondPrice, discount_zero, div_one, Filtration.const_apply,
        condExp_of_stronglyMeasurable le_rfl (StronglyMeasurable.of_discrete) .of_finite]
      simp [discount_one, discount_two, observed]
  D_meas := .of_discrete
  integrable_D0 := .of_finite
  bond_pos ω i hi := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by have := Finset.mem_Icc.1 hi; omega
    all_goals
      cases ω
      · simp [observed, bondAtExpiry]
      · simp [observed, bondAtExpiry]
        linarith
  bond_meas _ _ := .of_discrete
  rate_eq := ae_of_all _ fun ω ↦ by
    cases ω
    · simp [observed, swapRate, bondAtExpiry, parSwapRate]
    · have : 1 + p ≠ 0 := by positivity
      simp [observed, swapRate, bondAtExpiry, parSwapRate, CMS.annuityRandom, annuity, swapCurve,
        Finset.sum_Icc_succ_top]
      field_simp
      ring

/-- **A curve that is flat or rising on heads favours physical settlement**, at every strike
`K ≥ 0`. -/
theorem cash_le_physical {p K : ℝ} (hp : 4 / 5 ≤ p) (hp4 : p < 4) (hK : 0 ≤ K) :
    (cash K).value law (discount p) (observed p)
      ≤ (physical K).value law (discount p) (observed p) := by
  refine (swapModel (by linarith) hp4).value_cashSettledPayerSwaption_le (ae_of_all _ fun _ ↦ rfl)
    hK (ae_of_all _ fun ω hω ↦ ?_)
  cases ω
  · exact absurd hω hK.not_gt
  · change 1 * (1 / 4 : ℝ) ≤ discYield 2 ((4 - p) / 5)
    rw [le_discYield_iff two_ne_zero (by linarith) (by norm_num), zcbPriceDisc_eq]
    norm_num
    linarith

/-- **A curve that is flat or falling on heads favours cash settlement**, at every strike
`K ≥ 0`. -/
theorem physical_le_cash {p K : ℝ} (hp : 0 < p) (hp4 : p ≤ 4 / 5) (hK : 0 ≤ K) :
    (physical K).value law (discount p) (observed p)
      ≤ (cash K).value law (discount p) (observed p) := by
  refine (swapModel hp (by linarith)).le_value_cashSettledPayerSwaption (ae_of_all _ fun _ ↦ rfl)
    hK (ae_of_all _ fun ω hω ↦ ?_)
  cases ω
  · exact absurd hω hK.not_gt
  · change discYield 2 ((4 - p) / 5) ≤ 1 * (1 / 4 : ℝ)
    rw [discYield_le_iff two_ne_zero (by linarith) (by norm_num), zcbPriceDisc_eq]
    norm_num
    linarith

/-- The forward swap rate: the par swap rate of the zero curve. -/
noncomputable def forwardRate (p : ℝ) : ℝ :=
  parSwapRate (zeroCurve law (discount p) (date 0)) (zeroCurve law (discount p) (date 2))
    (annuity 1 (fun i ↦ zeroCurve law (discount p) (date i)) (Finset.Icc 1 2))

/-- With the one-year bond at `3/4` on heads, the forward swap rate is `7/68`. -/
theorem forwardRate_eq : forwardRate (3 / 4) = 7 / 68 := by
  simp only [forwardRate, parSwapRate, annuity, zeroCurve, integral_eq,
    Finset.sum_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num), Finset.Icc_self, Finset.sum_singleton,
    Nat.reduceAdd, discount_zero, discount_one, discount_two, bondAtExpiry]
  norm_num

/-- **Struck at the forward, cash settlement can be worth more.** With the one-year bond at `3/4` on
heads the cash-settled swaption is worth `36/35` times the physically settled one. -/
theorem cash_eq_mul_physical_at_forward :
    (cash (forwardRate (3 / 4))).value law (discount (3 / 4)) (observed (3 / 4))
      = 36 / 35 * (physical (forwardRate (3 / 4))).value law (discount (3 / 4))
          (observed (3 / 4)) := by
  simp only [forwardRate_eq, cash, physical, cashSettledPayerSwaption, payerSwaption,
    Contract.value_pay, integral_eq]
  norm_num [Payoff.eval, Payoff.eval_obsSum, scenarioAt, discount_zero, observed, swapRate,
    bondAtExpiry, annCash, annuity, zcbPriceDisc_eq, Finset.sum_Icc_succ_top]

/-- The cash-settled swaption at the forward is worth strictly more than the physically settled
one. -/
theorem physical_lt_cash_at_forward :
    (physical (forwardRate (3 / 4))).value law (discount (3 / 4)) (observed (3 / 4))
      < (cash (forwardRate (3 / 4))).value law (discount (3 / 4)) (observed (3 / 4)) := by
  have h : 0 < (physical (forwardRate (3 / 4))).value law (discount (3 / 4))
      (observed (3 / 4)) := by
    simp only [forwardRate_eq, physical, payerSwaption, Contract.value_pay, integral_eq]
    norm_num [Payoff.eval, Payoff.eval_obsSum, scenarioAt, discount_zero, observed, bondAtExpiry,
      Finset.sum_Icc_succ_top]
  rw [cash_eq_mul_physical_at_forward]
  linarith

end MathFinLib.Examples.CashOrPhysicalSettlement
