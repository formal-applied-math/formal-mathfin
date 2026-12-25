/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.ShadowPrice
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Real

/-!
# A market with transaction costs, an optimal plan and no shadow price

The constraint qualification of `ShadowPrice.lean` cannot be dropped, even with deterministic
utilities and nonnegative holdings. Two states of probability `1/2`, dates `0` and `1`, nothing
known at `0`. One asset, bid `1/2` and ask `10` at date `0`, and price `2` or `1/2` at date `1`.
The agent holds one share and no cash. Utility is `√(c − 1/2)` at date `0`, so that consumption
must be at least `1/2` there, and `√c` at date `1`.

Consuming `1/2` at date `0` forces the agent to keep the share and leaves nothing in the bad state:
the optimum is to borrow `1/2`, consume it and sell at date `1`. In a frictionless market with a
price `s > 1/2` at date `0`, selling a little of the share pays for a little more consumption at
date `0`, where the marginal utility is infinite. With `s = 1/2` buying a second share is free of
risk. So no price between bid and ask keeps the plan optimal.

## Main definitions

* `MathFinLib.ShadowPriceCounterexample.P`, `𝓕`, `bid`, `ask`: the market on two states.
* `MathFinLib.ShadowPriceCounterexample.D`, `u`: the domains and utilities of consumption.
* `MathFinLib.ShadowPriceCounterexample.sell`, `c`: the optimal sales and consumption.

## Main results

* `MathFinLib.ShadowPriceCounterexample.isOptimalPlan`: the optimal plan with transaction costs.
* `MathFinLib.ShadowPriceCounterexample.exists_better_frictionless_plan`: at every adapted price in
  the spread a frictionless plan does strictly better than the optimum with costs.
* `MathFinLib.ShadowPriceCounterexample.not_exists_shadowPrice`: there is no shadow price.

## References

* [J. Kallsen and J. Muhle-Karbe, *Existence of shadow prices in finite probability
  spaces*][KallsenMuhleKarbe2011], §2 (the market, the plans and the utilities) and
  Definition 3.1 (the shadow price). The example is not in the paper.
* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], §28: Lagrange multipliers need a
  constraint qualification.

## Tags

shadow price, transaction costs, counterexample, constraint qualification, subsistence
consumption, MSC 91G10, MSC 91B16, JEL G11, JEL D81
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathFinLib.ShadowPriceCounterexample

/-- The two equally likely states; `true` is the good one. -/
noncomputable def P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure P := ⟨by
  rw [P, smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    Fintype.card_bool, smul_eq_mul, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- Nothing is known at date `0`, the state from date `1` on. -/
def 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else ⊤
  mono' a b hab := by
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  le' _ := le_top

/-- The bid price: `1/2` at date `0`, then `2` or `1/2`. -/
noncomputable def bid (t : ℕ) (ω : Bool) (_ : Unit) : ℝ :=
  if t = 0 then 1 / 2 else if ω then 2 else 1 / 2

/-- The ask price: `10` at date `0`, then equal to the bid. -/
noncomputable def ask (t : ℕ) (ω : Bool) (_ : Unit) : ℝ :=
  if t = 0 then 10 else if ω then 2 else 1 / 2

/-- The least consumption allowed: `1/2` at date `0`, none later. -/
noncomputable def floor (t : ℕ) : ℝ := if t = 0 then 1 / 2 else 0

/-- The domain of the utility at each date. -/
noncomputable def D (t : ℕ) (_ : Bool) : Set ℝ := Ici (floor t)

/-- The utility `√(c − floor)`. -/
noncomputable def u (t : ℕ) (_ : Bool) (c : ℝ) : ℝ := √(c - floor t)

/-- The optimal plan sells the share at date `1` and at no other. -/
def sell (t : ℕ) (_ : Bool) (_ : Unit) : ℝ := if t = 1 then 1 else 0

/-- The optimal consumption: `1/2`, then `3/2` in the good state and `0` in the bad one. -/
noncomputable def c (t : ℕ) (ω : Bool) : ℝ := if t = 0 then 1 / 2 else if ω then 3 / 2 else 0

theorem measureReal_singleton (ω : Bool) : P.real {ω} = 1 / 2 := by
  simp [P, measureReal_def]

private theorem expected (X : Bool → ℝ) : ∫ ω, X ω ∂P = (X true + X false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, measureReal_singleton,
    measureReal_singleton, smul_eq_mul, smul_eq_mul]
  ring

private theorem stronglyMeasurable_of_const {E : Type*} [TopologicalSpace E] (t : ℕ)
    (f : ℕ → Bool → E) (h : t = 0 → f t true = f t false) : StronglyMeasurable[𝓕 t] (f t) := by
  by_cases ht : t = 0
  · have hf : f t = fun _ ↦ f t false := by
      funext ω
      cases ω
      exacts [rfl, h ht]
    rw [hf]
    exact stronglyMeasurable_const
  · have : 𝓕 t = ⊤ := ite_eq_right ht
    rw [this]
    exact .of_discrete

theorem stronglyAdapted_bid : StronglyAdapted 𝓕 bid := fun t ↦
  stronglyMeasurable_of_const t bid fun ht ↦ by subst ht; rfl

theorem stronglyAdapted_ask : StronglyAdapted 𝓕 ask := fun t ↦
  stronglyMeasurable_of_const t ask fun ht ↦ by subst ht; rfl

theorem bid_pos (t : ℕ) (ω : Bool) (i : Unit) : 0 < bid t ω i := by
  unfold bid
  split_ifs <;> norm_num

theorem bid_le_ask (t : ℕ) (ω : Bool) (i : Unit) : bid t ω i ≤ ask t ω i := by
  unfold bid ask
  split_ifs <;> norm_num

/-- The domains are closed upwards and closed, and the utilities are continuous, concave and
strictly increasing on them: every hypothesis on the utilities holds, with strict monotonicity at
all dates. -/
theorem utility (t : ℕ) (ω : Bool) :
    IsUpperSet (D t ω) ∧ IsClosed (D t ω) ∧ ContinuousOn (u t ω) (D t ω) ∧
      ConcaveOn ℝ (D t ω) (u t ω) ∧ StrictMonoOn (u t ω) (D t ω) := by
  refine ⟨IsUpperSet.Ici _, isClosed_Ici, by unfold u; fun_prop, ?_, fun x hx y _ hxy ↦
    Real.sqrt_lt_sqrt (sub_nonneg.2 hx) (by linarith)⟩
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := Real.strictConcaveOn_sqrt.concaveOn.2 (sub_nonneg.2 (mem_Ici.1 hx))
    (sub_nonneg.2 (mem_Ici.1 hy)) ha hb hab
  simp only [u, smul_eq_mul] at h ⊢
  rwa [show a * (x - floor t) + b * (y - floor t) = a * x + b * y - floor t by
    linear_combination -floor t * hab] at h

/-- The expected utility of a consumption over the two dates. -/
private theorem expectedUtility_eq (c' : ℕ → Bool → ℝ) :
    ∫ ω, ∑ t ∈ Finset.range (1 + 1), u t ω (c' t ω) ∂P
      = (√(c' 0 true - 1 / 2) + √(c' 1 true)
          + (√(c' 0 false - 1 / 2) + √(c' 1 false))) / 2 := by
  rw [expected]
  simp [Finset.sum_range_succ, u, floor]

private theorem value :
    ∫ ω, ∑ t ∈ Finset.range (1 + 1), u t ω (c t ω) ∂P = √(3 / 2) / 2 := by
  rw [expectedUtility_eq]
  simp [c]

/-- **The plan is optimal with transaction costs.** The bad state forces consumption `1/2` at date
`0`, no purchase then and nothing left at date `1`. -/
theorem isOptimalPlan : IsOptimalPlan P 𝓕 1 bid ask 0 (fun _ ↦ 1) D u 0 sell c := by
  refine ⟨⟨stronglyAdapted_const' _ _,
    fun t ↦ stronglyMeasurable_of_const t sell fun _ ↦ rfl,
    fun t ↦ stronglyMeasurable_of_const t c fun ht ↦ by simp [c, ht],
    fun _ _ _ ↦ le_rfl, fun t _ _ ↦ by unfold sell; split_ifs <;> norm_num,
    fun _ _ ↦ by simp [sell],
    fun ω ↦ by cases ω <;> norm_num [Finset.sum_range_succ, sell, bid, ask, c]⟩,
    fun t _ ω ↦ by
      simp only [D, floor, c, mem_Ici]
      split_ifs <;> norm_num, fun buy' sell' c' h hD ↦ ?_⟩
  rw [value, expectedUtility_eq]
  -- the two states share the trades and the consumption of date `0`
  have h0 {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T1Space E]
      [TopologicalSpace.PseudoMetrizableSpace E] {f : ℕ → Bool → E}
      (hf : StronglyAdapted 𝓕 f) : f 0 true = f 0 false := by
    have h := (hf 0).measurable (measurableSet_singleton (f 0 false))
    have hbot : 𝓕 0 = ⊥ := rfl
    rw [hbot, MeasurableSpace.measurableSet_bot_iff] at h
    rcases h with h | h
    · exact absurd (h ▸ show false ∈ f 0 ⁻¹' {f 0 false} from rfl) (notMem_empty _)
    · exact (h ▸ mem_univ true : true ∈ f 0 ⁻¹' {f 0 false})
  have hb := h0 h.adapted_buy
  have hs := h0 h.adapted_sell
  have hc := h0 h.adapted_consumption
  have hsT := h.shares true ()
  have hsF := h.shares false ()
  have hbT := h.bank true
  have hbF := h.bank false
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fintype.univ_punit,
    Finset.sum_singleton, bid, ask, ite_true, one_ne_zero, ite_false, Bool.false_eq_true,
    hb, hs, hc] at hsT hsF hbT hbF
  have hc0 : 1 / 2 ≤ c' 0 false := by simpa [D, floor] using hD 0 zero_le_one false
  have hc1F : 0 ≤ c' 1 false := by simpa [D, floor] using hD 1 le_rfl false
  have hbuy : 0 ≤ buy' 0 false () := h.buy_nonneg _ _ _
  have hsell : 0 ≤ sell' 0 false () := h.sell_nonneg _ _ _
  have hF : c' 1 false = -c' 0 false + 1 / 2 - 19 / 2 * buy' 0 false () := by
    linear_combination -hbF - (1 / 2 : ℝ) * hsF
  have h00 : c' 0 false = 1 / 2 := by linarith
  have hbuy0 : buy' 0 false () = 0 := by linarith
  have h1F : c' 1 false = 0 := by linarith
  have h1T : c' 1 true ≤ 3 / 2 := by
    have : c' 1 true = -c' 0 false + 2 - 3 / 2 * sell' 0 false () - 8 * buy' 0 false () := by
      linear_combination -hbT - 2 * hsT
    linarith
  rw [hc, h00, h1F]
  simp only [sub_self, Real.sqrt_zero, add_zero, zero_add]
  linarith [Real.sqrt_le_sqrt h1T]

/-- **At every adapted price in the spread some frictionless plan does strictly better** than the
optimum with transaction costs. -/
theorem exists_better_frictionless_plan {S : ℕ → Bool → Unit → ℝ} (hS : StronglyAdapted 𝓕 S)
    (hmem : ∀ t ≤ 1, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) :
    ∃ buy' sell' c', IsConsumptionPlan 𝓕 1 S S 0 (fun _ ↦ 1) buy' sell' c' ∧
      (∀ t ≤ 1, ∀ ω, c' t ω ∈ D t ω) ∧
      ∫ ω, ∑ t ∈ Finset.range (1 + 1), u t ω (c t ω) ∂P
        < ∫ ω, ∑ t ∈ Finset.range (1 + 1), u t ω (c' t ω) ∂P := by
  set s := S 0 false () with hs
  have hS0 (ω : Bool) : S 0 ω () = s := by
    cases ω
    · rfl
    have h := (hS 0).measurable (measurableSet_singleton (S 0 false))
    have hbot : 𝓕 0 = ⊥ := rfl
    rw [hbot, MeasurableSpace.measurableSet_bot_iff] at h
    rcases h with h | h
    · exact absurd (h ▸ show false ∈ S 0 ⁻¹' {S 0 false} from rfl) (notMem_empty _)
    · exact congrFun (h ▸ mem_univ true : true ∈ S 0 ⁻¹' {S 0 false}) ()
  have hS1 (ω : Bool) : S 1 ω () = if ω then 2 else 1 / 2 := by
    have h := hmem 1 le_rfl ω ()
    simp only [bid, ask, one_ne_zero, ite_false, Icc_self, mem_singleton_iff] at h
    exact h
  have hs2 : 1 / 2 ≤ s := by simpa [bid, ← hs] using (hmem 0 zero_le_one false ()).1
  -- trade `x` shares at date `0` to hold `1 - x`, and consume `c₀` then
  have hplan (b₀ s₀ c₀ cT cF : ℝ) (hb : 0 ≤ b₀) (hs₀ : 0 ≤ s₀) (hx : 0 ≤ 1 + b₀ - s₀)
      (hT : cT = -c₀ + s * (s₀ - b₀) + 2 * (1 + b₀ - s₀))
      (hF : cF = -c₀ + s * (s₀ - b₀) + 1 / 2 * (1 + b₀ - s₀))
      (h₀ : 1 / 2 ≤ c₀) (hT0 : 0 ≤ cT) (hF0 : 0 ≤ cF)
      (hbetter : √(3 / 2) / 2 < √(c₀ - 1 / 2) + (√cT + √cF) / 2) :
      ∃ buy' sell' c', IsConsumptionPlan 𝓕 1 S S 0 (fun _ ↦ 1) buy' sell' c' ∧
        (∀ t ≤ 1, ∀ ω, c' t ω ∈ D t ω) ∧
        ∫ ω, ∑ t ∈ Finset.range (1 + 1), u t ω (c t ω) ∂P
          < ∫ ω, ∑ t ∈ Finset.range (1 + 1), u t ω (c' t ω) ∂P := by
    let buy' (t : ℕ) (_ : Bool) (_ : Unit) : ℝ := if t = 0 then b₀ else 0
    let sell' (t : ℕ) (_ : Bool) (_ : Unit) : ℝ := if t = 0 then s₀ else 1 + b₀ - s₀
    let c' (t : ℕ) (ω : Bool) : ℝ := if t = 0 then c₀ else if ω then cT else cF
    refine ⟨buy', sell', c', ⟨fun t ↦ stronglyMeasurable_of_const t buy' fun _ ↦ rfl,
      fun t ↦ stronglyMeasurable_of_const t sell' fun _ ↦ rfl,
      fun t ↦ stronglyMeasurable_of_const t c' fun ht ↦ by simp [c', ht], fun t _ _ ↦ ?_,
      fun t _ _ ↦ ?_, fun _ _ ↦ ?_, fun ω ↦ ?_⟩, fun t _ ω ↦ ?_, ?_⟩
    · simp only [buy']
      split_ifs
      exacts [hb, le_rfl]
    · simp only [sell']
      split_ifs
      exacts [hs₀, hx]
    · simp [Finset.sum_range_succ, buy', sell']
    · cases ω <;>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fintype.univ_punit,
          Finset.sum_singleton, buy', sell', c', ite_true, one_ne_zero,
          ite_false, Bool.false_eq_true, hS0, hS1]
      · linear_combination -hF
      · linear_combination -hT
    · simp only [D, floor, c', mem_Ici]
      split_ifs
      exacts [h₀, hT0, hF0]
    · rw [value, expectedUtility_eq]
      simp only [c', ite_true, one_ne_zero, ite_false, Bool.false_eq_true]
      linarith
  rcases hs2.lt_or_eq with h | h
  · -- sell a little at date `0`
    set ε := min (1 / 2) (s - 1 / 2) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (sub_pos.2 h)
    have hε2 : ε ≤ 1 / 2 := min_le_left _ _
    have hεs : ε ≤ s - 1 / 2 := min_le_right _ _
    refine hplan 0 ε (1 / 2 + (s - 1 / 2) * ε) (3 / 2 * (1 - ε)) 0 le_rfl hε0.le (by linarith)
      (by ring) (by ring) (le_add_of_nonneg_right (mul_nonneg (sub_pos.2 h).le hε0.le))
      (by linarith) le_rfl ?_
    rw [add_sub_cancel_left, Real.sqrt_zero, add_zero]
    have h₁ : ε ≤ √((s - 1 / 2) * ε) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have h₂ : √(3 / 2) * (1 - ε) ≤ √(3 / 2 * (1 - ε)) := by
      rw [Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) (Real.sqrt_nonneg _)
    have h₃ : √(3 / 2) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    nlinarith [mul_lt_mul_of_pos_right h₃ hε0]
  · -- buy a second share
    refine hplan 1 0 (1 / 2) 3 0 zero_le_one le_rfl (by norm_num) (by rw [← h]; norm_num)
      (by rw [← h]; norm_num) le_rfl (by norm_num) le_rfl ?_
    rw [sub_self, Real.sqrt_zero, zero_add, add_zero]
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) two_pos

/-- **There is no shadow price**: no adapted price between bid and ask makes the optimal plan with
transaction costs optimal in the frictionless market, whatever trades are used to carry it out. -/
theorem not_exists_shadowPrice : ¬∃ S : ℕ → Bool → Unit → ℝ, StronglyAdapted 𝓕 S ∧
    (∀ t ≤ 1, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) ∧
    ∃ buy' sell', IsOptimalPlan P 𝓕 1 S S 0 (fun _ ↦ 1) D u buy' sell' c := by
  rintro ⟨S, hS, hmem, buy', sell', hopt⟩
  obtain ⟨b, s, c', h, hD, hlt⟩ := exists_better_frictionless_plan hS hmem
  exact hlt.not_ge (hopt.optimal b s c' h hD)

end MathFinLib.ShadowPriceCounterexample
