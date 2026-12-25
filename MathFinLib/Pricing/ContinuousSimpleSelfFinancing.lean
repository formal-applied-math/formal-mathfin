/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContinuousMarket
public import MathFinLib.Pricing.ContinuousSelfFinancing
public import MathFinLib.Probability.Brownian.Ito.Filtered.AdaptedMultiplier

/-!
# Simple holdings as self-financing continuous-time strategies

A simple strategy buys shares at the start of each trading interval and sells them at its end.
The purchase debits the bank in units of the current numéraire, and the sale credits it in the
same units. Stock and bank positions use predictable intervals that are open on the left.

## Main definitions

* `SimpleStrategy.shares` and `SimpleStrategy.bankUnits` give the two holdings at each date.

## Main results

* `SimpleStrategy.isSelfFinancingPortfolio`, `SimpleStrategy.isSelfFinancing`: in a market with
  Itô prices this trade requires only its initial bank units.
* `SimpleStrategy.terminalValue_eq_martingaleTransform` shows that the strategy's final wealth
  in bank units is its initial endowment plus the discrete martingale transform of the sampled
  discounted stock.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.3
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

simple strategy, predictable process, self-financing strategy, martingale transform, MSC 91G20,
MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto.CommonLocality MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

namespace MathFinLib.ContinuousMarket.SimpleStrategy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {M : Market Unit Ω}
  (A : SimpleStrategy M.𝓕 ℝ)

/-- The holding on each `(a,b]` is bought just after `a` and sold just after `b`. -/
noncomputable def shares (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin A.N, (afterFactor (A.time i.castSucc) (A.hold i) (t, ω)
    - afterFactor (A.time i.succ) (A.hold i) (t, ω))

/-- In bank units, at each purchase the stock cost is debited and at each sale the
proceeds are credited. The strategy begins with `p` bank units. -/
noncomputable def bankUnits (p : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  p + ∑ i : Fin A.N,
    (afterFactor (A.time i.succ) (fun w ↦ A.hold i w * M.deflated () (A.time i.succ) w) (t, ω)
    - afterFactor (A.time i.castSucc)
      (fun w ↦ A.hold i w * M.deflated () (A.time i.castSucc) w) (t, ω))

/-- The bank debit at a purchase and credit at a sale are financed at the current prices. -/
private theorem afterFactor_value (M : Market Unit Ω) (Z : Ω → ℝ) (a t : ℝ≥0) (ω : Ω) :
    afterFactor a Z (t, ω) * M.asset () t ω
        - afterFactor a (fun w ↦ Z w * M.deflated () a w) (t, ω) * M.numeraire t ω
      = Z ω * (M.asset () t ω - M.asset () (min t a) ω)
        - Z ω * M.deflated () a ω * (M.numeraire t ω - M.numeraire (min t a) ω) := by
  by_cases ha : a < t
  · have hN : M.deflated () a ω * M.numeraire a ω = M.asset () a ω :=
      div_mul_cancel₀ _ (M.numeraire_pos a ω).ne'
    simp only [afterFactor, ha, ite_true, min_eq_right ha.le]
    linear_combination -(Z ω) * hN
  · simp [afterFactor, ha, min_eq_left (not_lt.mp ha)]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {a ν : ℝ≥0 → Ω → ℝ}
  {σ η : J → ℝ≥0 → Ω → ℝ}

/-- **A simple strategy is self-financing** in every market whose stock and numéraire have Itô
differentials: it holds the shares of the strategy and passes the proceeds of each rebalance through
the numéraire. The numéraire may have noise of its own. The information `ℱ` of the Brownian family
contains the information of the market; it may contain the null events in addition.

Each purchase is a position opened at a date, so its gain is given by
`HasItoDifferential.mul_sub_min`. -/
theorem isSelfFinancingPortfolio (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hle : ∀ t, M.𝓕 t ≤ ℱ t) (hS : HasItoDifferential hB T (M.asset ()) a σ)
    (hN : HasItoDifferential hB T M.numeraire ν η) (p : ℝ) :
    IsSelfFinancingPortfolio hB T (fun k : Option Unit ↦ k.elim M.numeraire M.asset)
      (fun k ↦ k.elim (A.bankUnits p) fun _ ↦ A.shares) := by
  have hab (i : Fin A.N) : A.time i.castSucc ≤ A.time i.succ := A.mono (Fin.castSucc_le_succ i)
  have hm (i : Fin A.N) {t : ℝ≥0} (ht : A.time i.castSucc ≤ t) : Measurable[ℱ t] (A.hold i) :=
    ((A.meas i).mono ((M.𝓕.mono ht).trans (hle t))).measurable
  have hcost (i : Fin A.N) {t : ℝ≥0} (ht : A.time i.castSucc ≤ t) :
      Measurable[ℱ t] fun w ↦ A.hold i w * M.deflated () t w :=
    (hm i ht).mul ((M.stronglyAdapted_deflated () t).mono (hle t)).measurable
  have hpred {t : ℝ≥0} {Z : Ω → ℝ} (hZ : Measurable[ℱ t] Z) :
      StronglyMeasurable[ℱ.predictable] (afterFactor t Z) :=
    (measurable_afterFactor hZ).stronglyMeasurable
  have hshares : IsStronglyPredictable ℱ A.shares := by
    change StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ∑ i : Fin A.N,
      (afterFactor (A.time i.castSucc) (A.hold i) z - afterFactor (A.time i.succ) (A.hold i) z)
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (hpred (hm i le_rfl)).sub (hpred (hm i (hab i)))
  have hbank : IsStronglyPredictable ℱ (A.bankUnits p) := by
    change StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ p + ∑ i : Fin A.N,
      (afterFactor (A.time i.succ) (fun w ↦ A.hold i w * M.deflated () (A.time i.succ) w) z
        - afterFactor (A.time i.castSucc)
          (fun w ↦ A.hold i w * M.deflated () (A.time i.castSucc) w) z)
    exact stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (hpred (hcost i (hab i))).sub (hpred (hcost i le_rfl)))
  -- the wealth is `p` bank units and, for each interval, a purchase and a sale
  have hV := (hN.const_mul hBc p).add (HasItoDifferential.sum hBc Finset.univ fun i _ ↦
    ((hS.mul_sub_min hBc (hm i le_rfl)).sub (hS.mul_sub_min hBc (hm i (hab i))) hBc).sub
      ((hN.mul_sub_min hBc (hcost i le_rfl)).sub (hN.mul_sub_min hBc (hcost i (hab i))) hBc)
        hBc) hBc
  have hcoeff (x y : ℝ) (s : ℝ≥0) (ω : Ω) : p * y + ∑ i : Fin A.N,
      ((Ioi (A.time i.castSucc)).indicator (fun _ ↦ A.hold i ω * x) s
        - (Ioi (A.time i.succ)).indicator (fun _ ↦ A.hold i ω * x) s
        - ((Ioi (A.time i.castSucc)).indicator
            (fun _ ↦ A.hold i ω * M.deflated () (A.time i.castSucc) ω * y) s
          - (Ioi (A.time i.succ)).indicator
            (fun _ ↦ A.hold i ω * M.deflated () (A.time i.succ) ω * y) s))
      = A.bankUnits p s ω * y + A.shares s ω * x := by
    rw [bankUnits, shares, add_mul, add_assoc, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine congrArg (p * y + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [afterFactor, indicator_apply, mem_Ioi]
    split_ifs <;> ring
  refine (isSelfFinancingPortfolio_pair_iff hBc hN hS).mpr ⟨⟨hbank, hshares⟩, hV.congr
    (ae_of_all _ fun ω t _ ↦ ?_)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ hcoeff (a s ω) (ν s ω) s ω)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ hcoeff (σ j s ω) (η j s ω) s ω⟩
  rw [shares, bankUnits, add_mul, add_assoc, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine congrArg (p * M.numeraire t ω + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  linear_combination afterFactor_value M (A.hold i) (A.time i.succ) t ω
    - afterFactor_value M (A.hold i) (A.time i.castSucc) t ω

/-- **A simple strategy is self-financing in its market**, read with a noise of the market: the
measure of the Brownian family has the null events of `M.P` among the events known at `T`
(`isSelfFinancingPortfolio`). -/
theorem isSelfFinancing (hac : μ.trim (M.𝓕.le T) ≪ M.P.trim (M.𝓕.le T))
    (hac' : M.P.trim (M.𝓕.le T) ≪ μ.trim (M.𝓕.le T))
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hle : ∀ t, M.𝓕 t ≤ ℱ t)
    (hS : HasItoDifferential hB T (M.asset ()) a σ) (hN : HasItoDifferential hB T M.numeraire ν η)
    (p : ℝ) : IsSelfFinancing M hB T (fun _ ↦ A.shares) (A.bankUnits p) :=
  { toIsSelfFinancingPortfolio := A.isSelfFinancingPortfolio hBc hle hS hN p
    ac := hac
    ac' := hac'
    le_filtration := hle }

/-- At the horizon the bank-unit wealth has earned the martingale transform of the sampled
discounted stock, with the initial bank units added. This accounting identity is pathwise. -/
theorem terminalValue_eq_martingaleTransform {T : ℝ≥0}
    (hT : A.time (Fin.last A.N) ≤ T) (p : ℝ) (ω : Ω) :
    portfolioValue M (fun _ ↦ A.shares) (A.bankUnits p) T ω / M.numeraire T ω =
      p + martingaleTransform A.toDiscrete (fun n ↦ M.deflated () (A.schedule n)) A.N ω := by
  rw [← A.gains_eq_martingaleTransform]
  have h (i : Fin A.N) : (A.time i.succ ≤ T) := (A.mono (Fin.le_last _)).trans hT
  have hab (i : Fin A.N) := A.mono (Fin.castSucc_le_succ i)
  have hunit (f : Unit → ℝ) : ∑ i, f i = f () := Fintype.sum_unique f
  rw [portfolioValue, hunit, add_div, mul_div_assoc _ (M.asset _ _ _),
    mul_div_cancel_right₀ _ (M.numeraire_pos T ω).ne',
    shares, bankUnits, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  rw [SimpleStrategy.gains]
  refine congrArg (fun x ↦ p + x) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [afterFactor, RCLike.inner_apply, conj_trivial, Market.deflated]
  rcases lt_or_eq_of_le (h i) with hb | hb
  · simp [hb, (hab i).trans_lt hb]; ring
  rcases lt_or_eq_of_le (hab i) with ha | ha
  · simp [hb, ha.trans_eq hb]; ring
  · simp [hb, ha]

end MathFinLib.ContinuousMarket.SimpleStrategy
