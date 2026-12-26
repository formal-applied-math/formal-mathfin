/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.Auxiliary.Martingale
public import MathFinLib.Contracts.Instruments.Options
public import MathFinLib.Models.ModelFree.CallSpreadDigital
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Martingales.MartingaleTransport

/-!
# Model-free price bounds and semistatic hedges with calls

The calls quoted at the dates `0, …, n` give the law of the price at each date and nothing else. Let
these laws have first moments and increase in convex order. The lowest price of a path payoff over
all martingale models that fit the quotes is then the supremum of the prices of its subhedges, if
the payoff is lower semicontinuous and at least `-C (1 + ‖s‖)`. The highest one is the infimum of
the prices of its superhedges, if it is upper semicontinuous and at most `C (1 + ‖s‖)`.
A hedge holds cash, the asset and finitely many calls of each date, and trades the asset between the
dates.

This is the duality of martingale optimal transport for the class of static claims spanned by cash,
the asset and the calls. The class is rich enough: `1 + |x|` and its tails are below call
portfolios, and the call prices determine a law with a first moment.

## Main definitions

* `MartingaleTransport.callPortfolios`: positions in cash, the asset and finitely many calls.

## Main results

* `MartingaleTransport.isLeast_erealIntegral_callPortfolios`: the lower price and the subhedges.
* `MartingaleTransport.isGreatest_erealIntegral_callPortfolios`: the upper price and the
  superhedges.
* `Market.IsPricingMeasure.erealIntegral_mem_Icc_of_price_europeanCall`: a pricing measure of a
  market that fits the calls prices the payoff between the two bounds.
* `MartingaleTransport.mem_callPortfolios_iff`: the static claims are affine plus calls.

## References

* [M. Beiglböck, P. Henry-Labordère and F. Penkner, *Model-independent bounds for option prices: a
  mass transport approach*][BeiglbockHenryLaborderePenkner2013], Theorem 1 and Corollary 1.1

## Tags

model-free price bounds, semistatic hedging, call prices, martingale optimal transport,
MSC 91G20, MSC 60G42
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology MathFinLib.Contracts
open scoped ENNReal NNReal

namespace MathFinLib

namespace MartingaleTransport

/-- The call payoff `(x - K)⁺` as a function of linear growth. -/
noncomputable def callClaim (K : ℝ) : linGrowth ℝ :=
  ⟨⟨fun x ↦ max (x - K) 0, by fun_prop⟩, 1 + |K|, fun x ↦ by
    rw [ContinuousMap.coe_mk, abs_of_nonneg (le_max_right (x - K) 0), Real.norm_eq_abs]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs K, le_abs_self x, mul_nonneg (abs_nonneg K) (abs_nonneg x)]⟩

/-- Cash, `x ↦ 1`. -/
def cashClaim : linGrowth ℝ := ⟨⟨fun _ ↦ 1, by fun_prop⟩, 1, fun x ↦ by simp⟩

/-- The asset, `x ↦ x`. -/
def assetClaim : linGrowth ℝ := ⟨⟨fun x ↦ x, by fun_prop⟩, 1, fun x ↦ by simp⟩

/-- The static positions in cash, the asset and finitely many calls. -/
noncomputable def callPortfolios : Submodule ℝ (linGrowth ℝ) :=
  Submodule.span ℝ ({cashClaim, assetClaim} ∪ range callClaim)

/-- Cash is a static position. -/
theorem cashClaim_mem : cashClaim ∈ callPortfolios :=
  Submodule.subset_span (Set.mem_union_left _ (Set.mem_insert _ _))

/-- The asset is a static position. -/
theorem assetClaim_mem : assetClaim ∈ callPortfolios :=
  Submodule.subset_span (Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Every call is a static position. -/
theorem callClaim_mem (K : ℝ) : callClaim K ∈ callPortfolios :=
  Submodule.subset_span (Set.mem_union_right _ (Set.mem_range_self K))

/-- The combination `4 ((x - a)⁺ + (x + a)⁺ - x - a)`, which equals `4 ((x - a)⁺ + (-x - a)⁺)`. -/
private noncomputable def pairClaim (a : ℝ) : linGrowth ℝ :=
  (4 : ℝ) • (callClaim a + callClaim (-a) - assetClaim - a • cashClaim)

/-- The value of `pairClaim` at `x`. -/
private lemma pairClaim_apply (a x : ℝ) :
    (pairClaim a).1 x = 4 * (max (x - a) 0 + max (x - -a) 0 - x - a * 1) := rfl

/-- The pair claims are static positions. -/
private lemma pairClaim_mem (a : ℝ) : pairClaim a ∈ callPortfolios :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ (callClaim_mem a) (callClaim_mem (-a))) assetClaim_mem)
    (Submodule.smul_mem _ _ cashClaim_mem))

/-- A claim dominating `1 + |x|`: cash plus twice the call at `0`, minus the asset. -/
private noncomputable def domClaim : linGrowth ℝ := cashClaim + (2 : ℝ) • callClaim 0 - assetClaim

/-- The dominating claim is a static position. -/
private lemma domClaim_mem : domClaim ∈ callPortfolios :=
  Submodule.sub_mem _ (Submodule.add_mem _ cashClaim_mem
    (Submodule.smul_mem _ _ (callClaim_mem 0))) assetClaim_mem

/-- The dominating claim dominates `1 + ‖x‖`. -/
private lemma one_add_norm_le_domClaim (x : ℝ) : 1 + ‖x‖ ≤ domClaim.1 x := by
  have h : domClaim.1 x = 1 + 2 * max (x - 0) 0 - x := rfl
  rw [h, Real.norm_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, sub_zero, max_eq_left hx]
    linarith
  · rw [abs_of_nonpos hx, sub_zero, max_eq_right hx]
    linarith

/-- The tail of the weight is at most four times the centred positive part. -/
private lemma tail_le_four (k : ℕ) (x : ℝ) :
    (1 + ‖x‖) * (1 - linGrowth.cut k x) ≤ 4 * max (‖x‖ - (k : ℝ) / 2) 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm := le_max_left (‖x‖ - (k : ℝ) / 2) 0
  have hm0 := le_max_right (‖x‖ - (k : ℝ) / 2) 0
  rcases le_total ‖x‖ k with h | h
  · have hc : linGrowth.cut k x = 1 := by
      unfold linGrowth.cut
      rw [min_eq_left (show (1 : ℝ) ≤ (k : ℝ) + 1 - ‖x‖ by linarith),
        max_eq_right zero_le_one]
    rw [hc]
    linarith
  · rcases le_total ((k : ℝ) + 1) ‖x‖ with h' | h'
    · have hc : linGrowth.cut k x = 0 := by
        unfold linGrowth.cut
        rw [min_eq_right (show (k : ℝ) + 1 - ‖x‖ ≤ 1 by linarith),
          max_eq_left (show (k : ℝ) + 1 - ‖x‖ ≤ 0 by linarith)]
      rw [hc]
      linarith
    · have hc : linGrowth.cut k x = (k : ℝ) + 1 - ‖x‖ := by
        unfold linGrowth.cut
        rw [min_eq_right (show (k : ℝ) + 1 - ‖x‖ ≤ 1 by linarith),
          max_eq_right (show (0 : ℝ) ≤ (k : ℝ) + 1 - ‖x‖ by linarith)]
      rw [hc]
      nlinarith [mul_nonneg hk (show (0 : ℝ) ≤ 2 - (‖x‖ - k) by linarith),
        mul_nonneg (show (0 : ℝ) ≤ ‖x‖ - k by linarith)
          (show (0 : ℝ) ≤ 3 - (‖x‖ - k) by linarith)]

/-- The pair claim pays at least four times the positive part of `|x| - a`. -/
private lemma four_mul_le_pairClaim (a x : ℝ) :
    4 * max (‖x‖ - a) 0 ≤ (pairClaim a).1 x := by
  suffices max (‖x‖ - a) 0 ≤ max (x - a) 0 + max (x - -a) 0 - x - a by
    rw [pairClaim_apply]; linarith
  have h1 := le_max_left (x - a) 0
  have h2 := le_max_left (x - -a) 0
  have h3 := le_max_right (x - a) 0
  have h4 := le_max_right (x - -a) 0
  rw [Real.norm_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact max_le (by linarith) (by linarith)
  · rw [abs_of_nonpos hx]
    exact max_le (by linarith) (by linarith)

/-- The pair claims are nonnegative and at most `4 ‖x‖`. -/
private lemma pairClaim_bounds (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (pairClaim a).1 x ∧ (pairClaim a).1 x ≤ 4 * ‖x‖ := by
  rw [pairClaim_apply, Real.norm_eq_abs]
  have h1 := le_max_right (x - a) 0
  have h2 := le_max_left (x - -a) 0
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hM1 : max (x - a) 0 ≤ x := max_le (by linarith) hx
    have hM2 : max (x - -a) 0 = x - -a := max_eq_left (by linarith)
    constructor <;> linarith
  · rw [abs_of_nonpos hx]
    have hM1 : max (x - a) 0 = 0 := max_eq_right (by linarith)
    have hM2 : max (x - -a) 0 ≤ a := max_le (by linarith) ha
    constructor <;> linarith

/-- The tail of the weight is dominated by the pair claim at level `k / 2`. -/
private lemma tail_le_pairClaim (k : ℕ) (x : ℝ) :
    (linGrowth.tail ℝ k).1 x ≤ (pairClaim ((k : ℝ) / 2)).1 x := by
  have h0 : (linGrowth.tail ℝ k).1 x = (1 + ‖x‖) * (1 - linGrowth.cut k x) := rfl
  rw [h0]
  exact (tail_le_four k x).trans (four_mul_le_pairClaim _ x)

/-- The integrals of the pair claims tend to zero under a measure with a first moment. -/
private lemma tendsto_integral_pairClaim {ν : Measure ℝ} (hν : Integrable id ν) :
    Tendsto (fun k : ℕ ↦ ∫ x, (pairClaim ((k : ℝ) / 2)).1 x ∂ν) atTop (𝓝 0) := by
  have hz : ∀ x : ℝ, ∀ n : ℕ, ⌈2 * ‖x‖⌉₊ ≤ n → (pairClaim ((n : ℝ) / 2)).1 x = 0 := by
    intro x n hn
    have ha : ‖x‖ ≤ (n : ℝ) / 2 := by linarith [Nat.ceil_le.1 hn]
    rw [Real.norm_eq_abs] at ha
    have h1 : x - (n : ℝ) / 2 ≤ 0 := by linarith [le_abs_self x]
    have h2 : 0 ≤ x - -((n : ℝ) / 2) := by linarith [neg_abs_le x, abs_nonneg x]
    rw [pairClaim_apply, max_eq_right h1, max_eq_left h2]
    ring
  have hlim : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ (pairClaim ((k : ℝ) / 2)).1 x) atTop (𝓝 0) :=
    fun x ↦ tendsto_const_nhds.congr' (Filter.eventually_atTop.2
      ⟨⌈2 * ‖x‖⌉₊, fun n hn ↦ (hz x n hn).symm⟩)
  have hbd : ∀ n : ℕ, ∀ᵐ x ∂ν, ‖(pairClaim ((n : ℝ) / 2)).1 x‖ ≤ 4 * ‖x‖ := fun n ↦
    ae_of_all _ fun x ↦ by
      obtain ⟨h1, h2⟩ := pairClaim_bounds x (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [norm_nonneg x], h2⟩
  have hint : Integrable (fun x : ℝ ↦ 4 * ‖x‖) ν := hν.norm.const_mul 4
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ (pairClaim ((n : ℝ) / 2)).1 x) ν :=
    fun n ↦ (pairClaim ((n : ℝ) / 2)).1.continuous.aestronglyMeasurable
  have hT := tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 4 * ‖x‖) hmeas hint hbd
    (ae_of_all _ fun x ↦ hlim x)
  simpa using hT

/-- **The call prices determine the law**: two probability laws on `ℝ` with a first moment that give
every call the same mean are equal. -/
theorem eq_of_forall_callClaim {ν μ' : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] (hν : Integrable id ν) (hμ' : Integrable id μ')
    (h : ∀ K, ∫ x, (callClaim K).1 x ∂ν = ∫ x, (callClaim K).1 x ∂μ') : ν = μ' := by
  have key : ∀ K : ℝ, ν.real {ω | K < id ω} = μ'.real {ω | K < id ω} := fun K ↦
    measureReal_lt_eq_of_call_spreads_eq measurable_id hν hμ' K fun d _ ↦
      congrArg₂ (· - ·) (h K) (h d)
  have htail : ∀ a : ℝ, ν (Ioi a) = μ' (Ioi a) := fun a ↦ by
    have heq := key a
    rw [measureReal_def, measureReal_def] at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top μ' _)).1 heq
  refine Measure.ext_of_Iic ν μ' fun a ↦ ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, htail]

/-- Positions in cash, the asset and finitely many calls form a hedging class. -/
theorem isHedgingClass_callPortfolios {T : Type*} {μ : T → ProbabilityMeasure ℝ}
    (hμ : ∀ t, Integrable id (μ t : Measure ℝ)) : IsHedgingClass callPortfolios μ :=
  ⟨⟨cashClaim, cashClaim_mem, fun _ ↦ rfl⟩, ⟨domClaim, domClaim_mem, one_add_norm_le_domClaim⟩,
    fun t ↦ ⟨fun k ↦ pairClaim ((k : ℝ) / 2), fun k ↦ ⟨pairClaim_mem _, tail_le_pairClaim k⟩,
      tendsto_integral_pairClaim (hμ t)⟩,
    fun t _ _ hX h ↦ eq_of_forall_callClaim hX (hμ t) fun K ↦ h _ (callClaim_mem K)⟩

/-- A static claim is in the class exactly when it is an affine function plus a finite combination
of call payoffs. -/
theorem mem_callPortfolios_iff {f : linGrowth ℝ} :
    f ∈ callPortfolios ↔ ∃ (a b : ℝ) (w : ℝ →₀ ℝ),
      ∀ x, f.1 x = a + b * x + w.sum fun K c ↦ c * max (x - K) 0 := by
  have hsum (w : ℝ →₀ ℝ) (x : ℝ) :
      ((w.sum fun K c ↦ c • callClaim K : linGrowth ℝ)).1 x =
        w.sum fun K c ↦ c * max (x - K) 0 := by
    simp [Finsupp.sum, callClaim]
  rw [callPortfolios, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
    exact ⟨a, b, w, fun x ↦ by rw [← hsum]; simp [cashClaim, assetClaim]⟩
  · rintro ⟨a, b, w, h⟩
    refine ⟨a • cashClaim + b • assetClaim, Submodule.mem_span_pair.2 ⟨a, b, rfl⟩,
      w.sum fun K c ↦ c • callClaim K, Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨w, rfl⟩,
      Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
    rw [h, ← hsum]
    simp [cashClaim, assetClaim]

variable {n : ℕ} {μ : Fin (n + 1) → ProbabilityMeasure ℝ} {Φ : (Fin (n + 1) → ℝ) → EReal}

/-- **The model-free lower price of a path payoff is a supremum of prices of hedges with calls.**
Let the call prices of each date `0, …, n` give the laws `μᵢ`, with a first moment and increasing in
convex order, and let `Φ` be lower semicontinuous and at least `-C (1 + ‖s‖)`. The least expectation
of `Φ` over the martingale laws with these marginals is attained, and it is the supremum of the
prices of the static positions in cash, the asset and finitely many calls which, with a trading
strategy that is bounded and continuous in the past prices, stay below `Φ` on every path. -/
theorem isLeast_erealIntegral_callPortfolios (hμ : IsPeacock μ) (hΦ : LowerSemicontinuous Φ)
    {C : ℝ} (hC : ∀ s, ((-(C * (1 + ‖s‖)) : ℝ) : EReal) ≤ Φ s) :
    IsLeast ((fun P : ProcessLaw (Fin (n + 1)) ℝ ↦ erealIntegral P.toMeasure Φ) ''
      ProcessLaw.martingaleLaws μ) (⨆ p ∈ subhedgePrices callPortfolios μ Φ, (p : EReal)) :=
  isLeast_erealIntegral_martingaleLaws hμ (isHedgingClass_callPortfolios hμ.integrable_id) hΦ hC

/-- **The model-free upper price of a path payoff is an infimum of prices of hedges with calls.**
For an upper semicontinuous payoff that is at most `C (1 + ‖s‖)` the greatest expectation over the
martingale laws with marginals `μᵢ`, with first moments and increasing in convex order, is attained,
and it is the infimum of the prices of the superhedges in cash, the asset, finitely many calls and
trading. -/
theorem isGreatest_erealIntegral_callPortfolios (hμ : IsPeacock μ) (hΦ : UpperSemicontinuous Φ)
    {C : ℝ} (hC : ∀ s, Φ s ≤ ((C * (1 + ‖s‖) : ℝ) : EReal)) :
    IsGreatest ((fun P : ProcessLaw (Fin (n + 1)) ℝ ↦ erealIntegral P.toMeasure Φ) ''
      ProcessLaw.martingaleLaws μ) (⨅ p ∈ superhedgePrices callPortfolios μ Φ, (p : EReal)) :=
  isGreatest_erealIntegral_martingaleLaws hμ (isHedgingClass_callPortfolios hμ.integrable_id) hΦ hC

end MartingaleTransport

namespace Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- **A pricing measure that fits the calls prices a path payoff between the hedges.** In a market
with unit numéraire let `Q` be a pricing measure up to `T`, and let the `Q`-prices of the calls with
maturities `τ 0 ≤ ⋯ ≤ τ n ≤ T` be the call prices of laws `μᵢ` with a first moment. Then the
expectation under `Q` of a payoff of the prices at these dates is at least the price of every
subhedge and at most the price of every superhedge in cash, the asset, finitely many calls and
trading. The filtration of the market may be larger than that of the prices. -/
theorem IsPricingMeasure.erealIntegral_mem_Icc_of_price_europeanCall (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket 0) {n : ℕ} {τ : Fin (n + 1) → ℝ≥0} (hτ : Monotone τ) (hτT : ∀ i, τ i ≤ T)
    {μ : Fin (n + 1) → ProbabilityMeasure ℝ} (hμ : ∀ i, Integrable id (μ i : Measure ℝ))
    (hcall : ∀ i K, M.price Q (europeanCall K (τ i)) = ∫ x, max (x - K) 0 ∂(μ i : Measure ℝ))
    {Φ : (Fin (n + 1) → ℝ) → EReal} (hΦ : Measurable Φ) :
    erealIntegral Q (fun ω ↦ Φ fun i ↦ M.asset () (τ i) ω) ∈
      Icc (⨆ p ∈ MartingaleTransport.subhedgePrices MartingaleTransport.callPortfolios μ Φ,
          (p : EReal))
        (⨅ p ∈ MartingaleTransport.superhedgePrices MartingaleTransport.callPortfolios μ Φ,
          (p : EReal)) := by
  have := hQ.isProb
  have hS : Martingale (fun i ↦ M.asset () (τ i)) (M.𝓕.indexComap hτ) Q := by
    have e : (fun i ↦ M.asset () (τ i)) = (fun t ↦ M.deflated () (min t T)) ∘ τ := by
      ext i ω
      simp [deflated, hN.numeraire_eq, min_eq_left (hτT i)]
    rw [e]
    exact (hQ.martingale ()).indexComap hτ
  have hm (i : Fin (n + 1)) : Measurable (M.asset () (τ i)) := M.measurable_asset () (τ i)
  have hY : Measurable fun ω i ↦ M.asset () (τ i) ω := Measurable.of_eval hm
  have hlaw (i : Fin (n + 1)) : HasLaw (M.asset () (τ i)) (μ i) Q := by
    have := (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 hQ.isProb
    refine ⟨(hm i).aemeasurable, MartingaleTransport.eq_of_forall_callClaim ?_ (hμ i) fun K ↦ ?_⟩
    · exact (integrable_map_measure aestronglyMeasurable_id (hm i).aemeasurable).2 (hS.integrable i)
    · have h := hcall i K
      rw [price_europeanCall_eq_integral_map hN] at h
      simpa [MartingaleTransport.callClaim] using h
  have := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 hQ.isProb
  let P : ProcessLaw (Fin (n + 1)) ℝ := ⟨Q.map fun ω i ↦ M.asset () (τ i) ω⟩
  have hP : P ∈ ProcessLaw.martingaleLaws μ := ProcessLaw.map_mem_martingaleLaws hS hlaw rfl
  have hE : erealIntegral P.toMeasure Φ = erealIntegral Q fun ω ↦ Φ fun i ↦ M.asset () (τ i) ω := by
    simp only [erealIntegral, P]
    rw [lintegral_map hΦ.ereal_toENNReal hY,
      lintegral_map (f := fun s ↦ (-Φ s).toENNReal) hΦ.neg.ereal_toENNReal hY]
  rw [← hE]
  exact ⟨iSup₂_le fun p hp ↦ MartingaleTransport.le_erealIntegral_of_mem_subhedgePrices hμ hP hp,
    le_iInf₂ fun p hp ↦ MartingaleTransport.erealIntegral_le_of_mem_superhedgePrices hμ hP hp⟩

end Market

end MathFinLib
