/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Market
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Upper and lower prices from market pricing measures

The attainable prices of a claim are its values under the pricing measures of the market.
Taking their supremum gives the upper price, and the infimum gives the lower price. The
same definitions allow a restriction to an admissible family of pricing measures when an
application has stronger integrability or gains hypotheses.

The supremum is justified by a nonempty bounded-above range. Pricing through `T` concerns
cashflows observable and settled by `T`. The order and additivity arguments use integrability
of the discounted cashflows under each admitted measure.

## Main definitions

* `Market.pricingMeasures`, `Market.priceRange`: the admissible laws and their prices.
* `Market.superPrice`, `Market.lowerPrice`: the endpoints of the price range.

## Main results

* `Market.lowerPrice_le_price`, `Market.price_le_superPrice`: an admitted price lies between the
  endpoints under the respective boundedness hypotheses.
* `Market.superPrice_mono`, `Market.superPrice_both_le`, `Market.superPrice_scale` and
  `Market.superPrice_add_cash`: monotonicity, subadditivity, positive homogeneity and cash
  invariance of the upper price on integrable claims.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.3.

## Tags

pricing measures, upper price, lower price, superhedging, coherent risk, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Market

open MeasureTheory Contracts
open scoped NNReal

variable {ι Ω C : Type*} [MeasurableSpace Ω] (M : Market ι Ω)

/-- The set of pricing measures of the market up to `T`. -/
def pricingMeasures (T : ℝ≥0) : Set (Measure Ω) := {Q | M.IsPricingMeasure T Q}

/-- The prices of a claim under the pricing measures that belong to `A`. -/
noncomputable def priceRange [HasCashflows ι C] (T : ℝ≥0) (c : C)
    (A : Set (Measure Ω) := Set.univ) :
    Set ℝ :=
  (fun Q ↦ M.price Q c) '' (M.pricingMeasures T ∩ A)

/-- The upper price. Its financial interpretation requires a nonempty bounded-above range
and integrability of the deflated claim under its pricing measures. -/
noncomputable def superPrice [HasCashflows ι C] (T : ℝ≥0) (c : C)
    (A : Set (Measure Ω) := Set.univ) : ℝ :=
  sSup (M.priceRange T c A)

/-- The lower price. Its financial interpretation requires a nonempty bounded-below range
and integrability of the deflated claim under its pricing measures. -/
noncomputable def lowerPrice [HasCashflows ι C] (T : ℝ≥0) (c : C)
    (A : Set (Measure Ω) := Set.univ) : ℝ :=
  sInf (M.priceRange T c A)

variable {M} {T : ℝ≥0} {A : Set (Measure Ω)}

section Cashflows

variable [HasCashflows ι C] {c : C} {Q : Measure Ω}

/-- Every admitted pricing measure contributes its price to the range. -/
theorem price_mem_priceRange (hQ : Q ∈ M.pricingMeasures T ∩ A) :
    M.price Q c ∈ M.priceRange T c A :=
  ⟨Q, hQ, rfl⟩

/-- Any admitted price lies below the upper price when the range is bounded above. -/
theorem price_le_superPrice (hQ : Q ∈ M.pricingMeasures T ∩ A)
    (hb : BddAbove (M.priceRange T c A)) : M.price Q c ≤ M.superPrice T c A :=
  le_csSup hb (price_mem_priceRange hQ)

/-- Any admitted price lies above the lower price when the range is bounded below. -/
theorem lowerPrice_le_price (hQ : Q ∈ M.pricingMeasures T ∩ A)
    (hb : BddBelow (M.priceRange T c A)) : M.lowerPrice T c A ≤ M.price Q c :=
  csInf_le hb (price_mem_priceRange hQ)

/-- A uniform upper bound on prices bounds the upper price of a nonempty family. -/
theorem superPrice_le (hne : (M.pricingMeasures T ∩ A).Nonempty) {u : ℝ}
    (hu : ∀ Q ∈ M.pricingMeasures T ∩ A, M.price Q c ≤ u) :
    M.superPrice T c A ≤ u :=
  csSup_le (hne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hu Q hQ)

/-- When all admitted pricing measures give the same value, their range is a singleton. -/
theorem priceRange_eq_singleton (hne : (M.pricingMeasures T ∩ A).Nonempty) {p : ℝ}
    (hp : ∀ Q ∈ M.pricingMeasures T ∩ A, M.price Q c = p) :
    M.priceRange T c A = {p} := by
  obtain ⟨Q, hQ⟩ := hne
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨Q, hQ, hp Q hQ⟩)
  rintro _ ⟨Q', hQ', rfl⟩
  exact Set.mem_singleton_iff.2 (hp Q' hQ')

/-- When all admitted pricing measures give the same value, it is the upper price. -/
theorem superPrice_eq_of_price_eq (hne : (M.pricingMeasures T ∩ A).Nonempty) {p : ℝ}
    (hp : ∀ Q ∈ M.pricingMeasures T ∩ A, M.price Q c = p) :
    M.superPrice T c A = p := by
  rw [superPrice, priceRange_eq_singleton hne hp, csSup_singleton]

/-- The upper price respects almost-sure order of discounted claims under the admitted laws. -/
theorem superPrice_mono {a b : C} (hne : (M.pricingMeasures T ∩ A).Nonempty)
    (hb : BddAbove (M.priceRange T b A))
    (ha : ∀ Q ∈ M.pricingMeasures T ∩ A, Integrable (fun ω ↦
      HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) a) Q)
    (hi : ∀ Q ∈ M.pricingMeasures T ∩ A, Integrable (fun ω ↦
      HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) b) Q)
    (hab : ∀ Q ∈ M.pricingMeasures T ∩ A, ∀ᵐ ω ∂Q,
      HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) a ≤
      HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) b) :
    M.superPrice T a A ≤ M.superPrice T b A :=
  superPrice_le hne fun Q hQ ↦
    (integral_mono_ae (ha Q hQ) (hi Q hQ) (hab Q hQ)).trans (price_le_superPrice hQ hb)

end Cashflows

variable {a b c : Contract ι}

/-- The upper price is subadditive on integrable contracts with bounded-above price ranges. -/
theorem superPrice_both_le (hne : (M.pricingMeasures T ∩ A).Nonempty)
    (ha : BddAbove (M.priceRange T a A)) (hb : BddAbove (M.priceRange T b A))
    (hia : ∀ Q ∈ M.pricingMeasures T ∩ A,
      Integrable (fun ω ↦ a.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q)
    (hib : ∀ Q ∈ M.pricingMeasures T ∩ A,
      Integrable (fun ω ↦ b.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q) :
    M.superPrice T (.both a b) A ≤ M.superPrice T a A + M.superPrice T b A := by
  refine superPrice_le hne fun Q hQ ↦ ?_
  rw [price_contract, Contract.value_both Q _ _ _ _ (hia Q hQ) (hib Q hQ)]
  exact add_le_add (price_le_superPrice hQ ha) (price_le_superPrice hQ hb)

private theorem priceRange_eq_image (f : ℝ → ℝ)
    (h : ∀ Q ∈ M.pricingMeasures T ∩ A, M.price Q a = f (M.price Q b)) :
    M.priceRange T a A = f '' M.priceRange T b A := by
  rw [priceRange, priceRange, Set.image_image]
  exact Set.image_congr (by intro Q hQ; exact h Q hQ)

/-- Scaling by a nonnegative constant scales the upper price. -/
theorem superPrice_scale (hne : (M.pricingMeasures T ∩ A).Nonempty)
    (hb : BddAbove (M.priceRange T c A)) {k : ℝ} (hk : 0 ≤ k) :
    M.superPrice T (.scale k c) A = k * M.superPrice T c A := by
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · rw [zero_mul]
    exact superPrice_eq_of_price_eq hne fun Q _ ↦ by
      simp only [price_contract, Contract.value_scale, zero_mul]
  · have hr : M.priceRange T (.scale k c) A = (fun x ↦ k * x) '' M.priceRange T c A :=
      priceRange_eq_image _ fun Q _ ↦ Contract.value_scale Q _ _ k c
    rw [superPrice, hr, superPrice]
    exact ((OrderIso.mulLeft₀ k hkpos).map_csSup' (hne.image _) hb).symm

/-- Cash paid at time zero increases the upper price by that amount. -/
theorem superPrice_add_cash (hne : (M.pricingMeasures T ∩ A).Nonempty)
    (hb : BddAbove (M.priceRange T c A))
    (hc : ∀ Q ∈ M.pricingMeasures T ∩ A,
      Integrable (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q) (k : ℝ) :
    M.superPrice T (.both c (.pay 0 (.const k))) A = M.superPrice T c A + k := by
  have hcash (ω : Ω) :
      (Contract.pay 0 (.const k)).pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) = k := by
    rw [Contract.pathPV_pay]
    simp [Payoff.eval, deflator, (M.numeraire_pos 0 ω).ne']
  have hr : M.priceRange T (.both c (.pay 0 (.const k))) A =
      (fun x ↦ x + k) '' M.priceRange T c A := by
    refine priceRange_eq_image _ fun Q hQ ↦ ?_
    have hprob := hQ.1.isProb
    have hint : Integrable (fun ω ↦ (Contract.pay 0 (.const k)).pathPV
        (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q := by
      simpa only [hcash] using (integrable_const k : Integrable (fun _ : Ω ↦ k) Q)
    rw [price_contract, Contract.value_both Q _ _ _ _ (hc Q hQ) hint]
    simp only [Contract.value_eq_integral, hcash, integral_const, probReal_univ, one_smul,
      price_contract]
  rw [superPrice, hr, superPrice]
  exact ((OrderIso.addRight k).map_csSup' (hne.image _) hb).symm

/-- The upper price of a convex combination is at most the convex combination of upper prices. -/
theorem superPrice_convex (hne : (M.pricingMeasures T ∩ A).Nonempty)
    (ha : BddAbove (M.priceRange T a A)) (hb : BddAbove (M.priceRange T b A))
    (hia : ∀ Q ∈ M.pricingMeasures T ∩ A,
      Integrable (fun ω ↦ a.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q)
    (hib : ∀ Q ∈ M.pricingMeasures T ∩ A,
      Integrable (fun ω ↦ b.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q)
    {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1) :
    M.superPrice T (.both (.scale w a) (.scale (1 - w) b)) A ≤
      w * M.superPrice T a A + (1 - w) * M.superPrice T b A := by
  refine superPrice_le hne fun Q hQ ↦ ?_
  have hwa : Integrable (fun ω ↦ (.scale w a : Contract ι).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q := by
    simpa only [Contract.pathPV_scale] using (hia Q hQ).const_mul w
  have hwb : Integrable (fun ω ↦ (.scale (1 - w) b : Contract ι).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q := by
    simpa only [Contract.pathPV_scale] using (hib Q hQ).const_mul (1 - w)
  rw [price_contract, Contract.value_both Q _ _ _ _ hwa hwb, Contract.value_scale,
    Contract.value_scale]
  exact add_le_add (mul_le_mul_of_nonneg_left (price_le_superPrice hQ ha) hw)
    (mul_le_mul_of_nonneg_left (price_le_superPrice hQ hb) (sub_nonneg.2 hw₁))

end MathFinLib.Market
