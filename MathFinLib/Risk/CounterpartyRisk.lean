/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Credit.JointCVA
public import MathFinLib.Risk.ContractExposure

/-!
# Counterparty adjustments for netted cashflow contracts

At close-out we take the clean ex-dividend mark of the book less signed cash collateral
available for offset. Positive residual exposure is subject to loss on counterparty
default. Its negative counterpart is subject to loss on the bank's default, a benefit to
the bank. Both default times and the exposure are on the market's own outcome space.

The first default terminates the book. In this convention only strictly earlier defaults
trigger an adjustment, and defaults after the horizon or simultaneous defaults contribute
zero. Date-`t` payments are treated as settled before a date-`t` close-out. The collateral
input is the balance available at close-out. The model uses a clean mark, full offset of
signed collateral and an inclusive maturity date. Market interpretation uses a pricing law
through the trade dates, with sigma-finite valuation-date restrictions and integrable
deflated remaining payments.

## Main definitions

* `Market.counterpartyCloseout`: the bank's signed adjustment for both default times.

## Main results

* `Market.counterpartyCloseout_eq_grid`: the signed first-to-default adjustment (DVA less
  CVA) is a difference of finite sums over date and first-default events. Integrability
  follows from the deflated remaining payments and the deflated collateral at each grid date.
* `Market.counterpartyCloseout_eq_neg_unilateral_of_no_bank_default`: if the bank survives
  through the horizon, the adjustment is the negative of the counterparty loss value.
* `Market.counterpartyCloseout_mono_margin`: with nonnegative losses given default, the signed
  adjustment does not decrease when the signed collateral balance increases.
* `Market.neg_unilateral_le_counterpartyCloseout`: the adjustment is at least the negative of the
  unilateral counterparty loss value.

The two inequalities compare integrals under one law `Q`. They are inequalities between prices
when `Q` prices the trades and the discounted losses are integrable. The second inequality asks
only for the integrability of the unilateral loss, so its right side is a price only when the
own-default benefit is integrable too: a benefit that is not integrable enters as zero.

## References

* [A. Pallavicini, D. Perini and D. Brigo, *Funding Valuation Adjustment: a consistent framework
  including CVA, DVA, collateral, netting rules and re-hypothecation*][PallaviciniPeriniBrigo2011],
  §3.3, equations (4) and (5), for valuation at default and the first-to-default signs. Equation
  (4) uses a strict pre-maturity cutoff, and (5) uses a broader close-out and collateral model.

## Tags

counterparty credit risk, first-to-default, credit valuation adjustment, debt valuation
adjustment, netting, collateral, MSC 91G40, JEL G32
-/

@[expose] public section

namespace MathFinLib.Market

open Contracts MeasureTheory Set
open scoped NNReal

variable {ι Ω C κ : Type*} {mΩ : MeasurableSpace Ω} [HasCashflows ι C]
  {M : Market ι Ω} {Q : Measure Ω}

/-- The own-default benefit less the counterparty default loss, using the clean value
of the netted book after collateral. A first default at or before `T` is included. The
time `T + 1` suppresses the losing clock, and simultaneous defaults suppress both legs. -/
noncomputable def counterpartyCloseout (M : Market ι Ω) (Q : Measure Ω)
    (book : Finset κ) (trade : κ → C) (margin : ℝ≥0 → Ω → ℝ)
    (τBank τCP : Ω → ℝ≥0) (T : ℝ≥0) (LGDBank LGDCP : ℝ) : ℝ :=
  CVA.valueOfDefaultLoss Q M.deflator (margin - M.netExDividendValue Q book trade)
      (fun ω ↦ if τBank ω < τCP ω then τBank ω else T + 1) T LGDBank -
    CVA.valueOfDefaultLoss Q M.deflator (M.netExDividendValue Q book trade - margin)
      (fun ω ↦ if τCP ω < τBank ω then τCP ω else T + 1) T LGDCP

private theorem valueOfDefaultLoss_first_eq_grid
    {D V : ℝ≥0 → Ω → ℝ} {τ τOther : Ω → ℝ≥0} {T : ℝ≥0} (LGD : ℝ)
    (grid : Finset ℝ≥0) (hτ : Measurable τ) (hOther : Measurable τOther)
    (hT : ∀ t ∈ grid, t ≤ T) (hgrid : ∀ᵐ ω ∂Q, τ ω ≤ T → τ ω ∈ grid)
    (hint : ∀ t ∈ grid, Integrable (fun ω ↦ D t ω * max (V t ω) 0) Q) :
    CVA.valueOfDefaultLoss Q D V (fun ω ↦ if τ ω < τOther ω then τ ω else T + 1) T LGD =
      LGD * ∑ t ∈ grid, ∫ ω in {v | τ v = t ∧ τ v < τOther v}, D t ω * max (V t ω) 0 ∂Q := by
  have hlate : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  rw [CVA.valueOfDefaultLoss_eq_grid LGD grid
    (Measurable.ite (measurableSet_lt hτ hOther) hτ measurable_const) hT _ hint]
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : T + 1 ≠ t := ((hT t ht).trans_lt hlate).ne'
    have hset : {ω | (if τ ω < τOther ω then τ ω else T + 1) = t} =
        {ω | τ ω = t ∧ τ ω < τOther ω} := by
      ext ω
      by_cases hω : τ ω < τOther ω <;> simp [hω, hne]
    rw [hset]
  · filter_upwards [hgrid] with ω hω
    by_cases hs : τ ω < τOther ω
    · simpa only [ite_eq_left hs] using hω
    · simp only [ite_eq_right hs, hlate.not_ge, false_implies]

/-- DVA less CVA for a finite book of actual cashflow contracts, with signed collateral
and both default times on the same space. A grid event uses the corresponding first
default at the actual date. Deflated collateral and remaining payments are integrable
at each grid date. For market pricing, `Q` prices the clean trades through their horizon
and its restriction to the valuation information is sigma-finite at each grid date. -/
theorem counterpartyCloseout_eq_grid
    (book : Finset κ) (trade : κ → C) (margin : ℝ≥0 → Ω → ℝ)
    {τBank τCP : Ω → ℝ≥0} {T : ℝ≥0} (LGDBank LGDCP : ℝ)
    (grid : Finset ℝ≥0) (hBank : Measurable τBank) (hCP : Measurable τCP)
    (hT : ∀ t ∈ grid, t ≤ T)
    (hgridBank : ∀ᵐ ω ∂Q, τBank ω ≤ T → τBank ω ∈ grid)
    (hgridCP : ∀ᵐ ω ∂Q, τCP ω ≤ T → τCP ω ∈ grid)
    (hint : ∀ t ∈ grid, ∀ i ∈ book, Integrable (M.remainingPV t (trade i)) Q)
    (hm : ∀ t ∈ grid, Integrable (fun ω ↦ M.deflator t ω * margin t ω) Q) :
    M.counterpartyCloseout Q book trade margin τBank τCP T LGDBank LGDCP =
      LGDBank * (∑ t ∈ grid, ∫ ω in {v | τBank v = t ∧ τBank v < τCP v},
        M.deflator t ω * max (margin t ω - M.netExDividendValue Q book trade t ω) 0 ∂Q) -
      LGDCP * (∑ t ∈ grid, ∫ ω in {v | τCP v = t ∧ τCP v < τBank v},
        M.deflator t ω * max (M.netExDividendValue Q book trade t ω - margin t ω) 0 ∂Q) := by
  have hiBank (t : ℝ≥0) (ht : t ∈ grid) :
      Integrable (fun ω ↦ M.deflator t ω *
        max ((margin - M.netExDividendValue Q book trade) t ω) 0) Q := by
    have h := (hm t ht).sub (integrable_deflator_mul_netExDividendValue book trade t (hint t ht))
    refine h.pos_part.congr (ae_of_all _ fun ω ↦ ?_)
    change max (M.deflator t ω * margin t ω -
      M.deflator t ω * M.netExDividendValue Q book trade t ω) 0 =
      M.deflator t ω * max (margin t ω - M.netExDividendValue Q book trade t ω) 0
    rw [← mul_sub, mul_max_of_nonneg _ _ (M.deflator_pos t ω).le, mul_zero]
  have hiCP (t : ℝ≥0) (ht : t ∈ grid) :
      Integrable (fun ω ↦ M.deflator t ω *
        max ((M.netExDividendValue Q book trade - margin) t ω) 0) Q :=
    integrable_deflator_mul_positiveResidual book trade t (hint t ht) (hm t ht)
  rw [counterpartyCloseout,
    valueOfDefaultLoss_first_eq_grid LGDBank grid hBank hCP hT hgridBank hiBank,
    valueOfDefaultLoss_first_eq_grid LGDCP grid hCP hBank hT hgridCP hiCP]
  simp only [Pi.sub_apply]

/-- If the bank survives through maturity, its own-default leg vanishes and the signed
adjustment is the negative of the unilateral counterparty default-loss value.
Both sides use the same clean mark and signed collateral. A CVA interpretation requires
a pricing law, integrable deflated trade remainders and an integrable discounted loss. -/
theorem counterpartyCloseout_eq_neg_unilateral_of_no_bank_default
    (book : Finset κ) (trade : κ → C) (margin : ℝ≥0 → Ω → ℝ)
    {τBank τCP : Ω → ℝ≥0} {T : ℝ≥0} (LGDBank LGDCP : ℝ)
    (hBank : ∀ᵐ ω ∂Q, T < τBank ω) :
    M.counterpartyCloseout Q book trade margin τBank τCP T LGDBank LGDCP =
      -CVA.valueOfDefaultLoss Q M.deflator (M.netExDividendValue Q book trade - margin) τCP T
        LGDCP := by
  let mark := M.netExDividendValue Q book trade
  let bank := fun ω ↦ if τBank ω < τCP ω then τBank ω else T + 1
  let cp := fun ω ↦ if τCP ω < τBank ω then τCP ω else T + 1
  have hlate : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  have hb : CVA.valueOfDefaultLoss Q M.deflator (margin - mark) bank T LGDBank = 0 := by
    rw [CVA.valueOfDefaultLoss_eq_integral]
    suffices h :
        (∫ ω, {v | bank v ≤ T}.indicator
          (fun v ↦ M.deflator (bank v) v * max ((margin - mark) (bank v) v) 0) ω ∂Q) = 0 by
      rw [h, mul_zero]
    rw [← integral_zero Ω ℝ]
    refine integral_congr_ae ?_
    filter_upwards [hBank] with ω hω
    have hn : ¬ bank ω ≤ T := by
      unfold bank
      split_ifs
      · exact hω.not_ge
      · exact hlate.not_ge
    exact indicator_of_notMem hn _
  have hc : CVA.valueOfDefaultLoss Q M.deflator (mark - margin) cp T LGDCP =
      CVA.valueOfDefaultLoss Q M.deflator (mark - margin) τCP T LGDCP := by
    rw [CVA.valueOfDefaultLoss_eq_integral, CVA.valueOfDefaultLoss_eq_integral]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hBank] with ω hω
    by_cases hd : τCP ω ≤ T
    · have heq : cp ω = τCP ω := ite_eq_left (hd.trans_lt hω)
      have hm : ω ∈ {v | cp v ≤ T} := by
        change cp ω ≤ T
        rwa [heq]
      have hn : ω ∈ {v | τCP v ≤ T} := hd
      simp only [indicator_of_mem hm, indicator_of_mem hn, heq]
    · have hno : ¬ cp ω ≤ T := by
        unfold cp
        split_ifs
        · exact hd
        · exact hlate.not_ge
      rw [indicator_of_notMem hno, indicator_of_notMem hd]
  change CVA.valueOfDefaultLoss Q M.deflator (margin - mark) bank T LGDBank -
    CVA.valueOfDefaultLoss Q M.deflator (mark - margin) cp T LGDCP = _
  rw [hb, hc, zero_sub]

/-- **More collateral raises the signed adjustment.** It lowers the counterparty's loss and
raises the own-default benefit. -/
theorem counterpartyCloseout_mono_margin (book : Finset κ) (trade : κ → C)
    {margin margin' : ℝ≥0 → Ω → ℝ} {τBank τCP : Ω → ℝ≥0} {T : ℝ≥0} {LGDBank LGDCP : ℝ}
    (hBank : 0 ≤ LGDBank) (hCP : 0 ≤ LGDCP)
    (hle : ∀ᵐ ω ∂Q, ∀ t ≤ T, margin t ω ≤ margin' t ω)
    (hintBank : Integrable ({v | (if τBank v < τCP v then τBank v else T + 1) ≤ T}.indicator
      fun v ↦ M.deflator (if τBank v < τCP v then τBank v else T + 1) v *
        max ((margin' - M.netExDividendValue Q book trade)
          (if τBank v < τCP v then τBank v else T + 1) v) 0) Q)
    (hintCP : Integrable ({v | (if τCP v < τBank v then τCP v else T + 1) ≤ T}.indicator
      fun v ↦ M.deflator (if τCP v < τBank v then τCP v else T + 1) v *
        max ((M.netExDividendValue Q book trade - margin)
          (if τCP v < τBank v then τCP v else T + 1) v) 0) Q) :
    M.counterpartyCloseout Q book trade margin τBank τCP T LGDBank LGDCP ≤
      M.counterpartyCloseout Q book trade margin' τBank τCP T LGDBank LGDCP := by
  refine sub_le_sub
    (CVA.valueOfDefaultLoss_mono (fun t ω ↦ (M.deflator_pos t ω).le) hBank
      (.of_forall fun _ _ ↦ rfl) ?_ hintBank)
    (CVA.valueOfDefaultLoss_mono (fun t ω ↦ (M.deflator_pos t ω).le) hCP
      (.of_forall fun _ _ ↦ rfl) ?_ hintCP)
  · filter_upwards [hle] with ω hω h
    exact sub_le_sub_right (hω _ h) _
  · filter_upwards [hle] with ω hω h
    exact sub_le_sub_left (hω _ h) _

/-- **The unilateral charge bounds the signed adjustment.** Counting the counterparty's default
only when it comes first lowers the loss, and the own-default benefit is nonnegative. No
integrability of the benefit is assumed: where it fails the benefit term is zero and is not a
price. -/
theorem neg_unilateral_le_counterpartyCloseout (book : Finset κ) (trade : κ → C)
    (margin : ℝ≥0 → Ω → ℝ) {τBank τCP : Ω → ℝ≥0} {T : ℝ≥0} {LGDBank LGDCP : ℝ}
    (hBank : 0 ≤ LGDBank) (hCP : 0 ≤ LGDCP)
    (hint : Integrable ({v | τCP v ≤ T}.indicator fun v ↦ M.deflator (τCP v) v *
      max ((M.netExDividendValue Q book trade - margin) (τCP v) v) 0) Q) :
    -CVA.valueOfDefaultLoss Q M.deflator (M.netExDividendValue Q book trade - margin) τCP T
        LGDCP ≤
      M.counterpartyCloseout Q book trade margin τBank τCP T LGDBank LGDCP := by
  have hbenefit : 0 ≤ CVA.valueOfDefaultLoss Q M.deflator
      (margin - M.netExDividendValue Q book trade)
      (fun ω ↦ if τBank ω < τCP ω then τBank ω else T + 1) T LGDBank := by
    rw [CVA.valueOfDefaultLoss_eq_integral]
    exact mul_nonneg hBank (integral_nonneg fun ω ↦ indicator_nonneg
      (fun v _ ↦ mul_nonneg (M.deflator_pos _ v).le (le_max_right _ _)) ω)
  have hfirst : CVA.valueOfDefaultLoss Q M.deflator (M.netExDividendValue Q book trade - margin)
        (fun ω ↦ if τCP ω < τBank ω then τCP ω else T + 1) T LGDCP ≤
      CVA.valueOfDefaultLoss Q M.deflator (M.netExDividendValue Q book trade - margin) τCP T
        LGDCP := by
    refine CVA.valueOfDefaultLoss_mono (fun t ω ↦ (M.deflator_pos t ω).le) hCP
      (.of_forall fun ω h ↦ ?_) (.of_forall fun _ _ ↦ le_rfl) hint
    by_cases hd : τCP ω < τBank ω
    · exact (ite_eq_left hd).symm
    · rw [ite_eq_right hd] at h
      exact absurd h (lt_add_of_pos_right T zero_lt_one).not_ge
  rw [counterpartyCloseout, ← zero_sub]
  exact sub_le_sub hbenefit hfirst

end MathFinLib.Market
