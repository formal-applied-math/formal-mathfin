/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# How dear can a call be when the stock is traded at two dates?

A stock costs one today and `exp n` at the horizon, with `n` standard Gaussian under the reference
law. Cash is the unit of account and nothing is traded in between. How high can an arbitrage-free
price of a call with strike `K > 0` be?

Buying the stock superhedges the call from capital one. `superhedges_call_iff` shows that nothing
cheaper does: a position smaller than one share fails when the stock rises far enough, and a
position of at least one share loses all its cost when the stock falls far enough. This is a
statement about hedges alone. The superhedging duality turns it into one about pricing measures:
`iSup_call_price_eq_one` says that the prices of the call under the equivalent martingale measures
have supremum one, and `exists_isEMM_call_price_gt` that some of them come within any `ε` of the
stock price. No measure of this kind is written down, and none attains the bound
(`call_price_lt_one`). The strike plays no part in the bound.

The square of the stock has no superhedge at all. Its prices under the equivalent martingale
measures are therefore unbounded (`iSup_square_price_eq_top`), although the shifted Gaussian law
prices it at a finite number (`integrable_square_gaussian`).

So trading at two dates only, the upper bound `call ≤ stock` that holds in every model cannot be
improved. The conclusion is about this family of pricing measures. It does not say that such prices
are reasonable, and continuous trading in a lognormal model gives a single price instead.

## What the library supplies

* `IsEMM.of_condExp_succ` for the Gaussian law shifted to make the stock a martingale.
* `predictablySuperhedges_const_iff_forall_integral_le` and
  `iInf_superhedgingCapital_eq_iSup_lintegral` for the passage from hedges to pricing measures.

## Source

The market is illustrative.
-/

@[expose] public section

namespace MathFinLibExamples.CallUpperPrice

open MathFinLib MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Nothing is known today, everything at the horizon. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq
    | 0 => ⊥
    | _ + 1 => inferInstance
  mono' := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | _ + 1 => le_rfl
  le'
    | 0 => bot_le
    | _ + 1 => le_rfl

/-- The stock costs one today and `exp n` at the horizon. -/
noncomputable def stock (t : ℕ) (n : ℝ) : ℝ := if t = 0 then 1 else Real.exp n

/-- The payoff of the call with strike `K`. -/
noncomputable def call (K n : ℝ) : ℝ := max (Real.exp n - K) 0

theorem stock_adapted (t : ℕ) : StronglyMeasurable[information t] (stock t) := by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ t => exact Real.measurable_exp.stronglyMeasurable

private theorem measurable_call (K : ℝ) : Measurable (call K) :=
  (Real.measurable_exp.sub_const K).max measurable_const

private theorem call_nonneg (K n : ℝ) : 0 ≤ call K n := le_max_right _ _

/-- The Gaussian law with mean `-1/2` makes the stock a martingale. -/
theorem isEMM_gaussian :
    IsEMM information (gaussianReal 0 1) stock 1 (gaussianReal (-1 / 2) 1) := by
  have hexp : Integrable Real.exp (gaussianReal (-1 / 2) 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := -1 / 2) (v := 1) 1
  refine IsEMM.of_condExp_succ ⟨inferInstance,
    (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero),
    (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero)⟩ (fun t _ ↦ stock_adapted t)
    (fun t _ ↦ ?_) fun t ht ↦ ?_
  · cases t with
    | zero => exact integrable_const 1
    | succ t => exact hexp
  · obtain rfl : t = 0 := by omega
    have hmean : ∫ n, Real.exp n ∂gaussianReal (-1 / 2) 1 = 1 := by
      have h := congrFun (mgf_id_gaussianReal (μ := -1 / 2) (v := 1)) 1
      norm_num [mgf] at h
      rwa [← neg_div] at h
    change (fun _ ↦ (1 : ℝ)) =ᵐ[_] (gaussianReal (-1 / 2) 1)[Real.exp | ⊥]
    rw [condExp_bot, hmean]

/-- The market has no arbitrage. -/
theorem noArbitrage : NoArbitrage information (gaussianReal 0 1) stock 1 :=
  isEMM_gaussian.noArbitrage

private theorem gain_eq (φ : ℕ → ℝ → ℝ) (n : ℝ) :
    martingaleTransform φ stock 1 n = φ 1 n * (Real.exp n - 1) := by
  simp [martingaleTransform_real, stock]

/-- A superhedge of a continuous payoff is a fixed number of shares, and it dominates the payoff at
every positive terminal stock price `y`, not only almost surely. -/
theorem exists_shares_of_superhedges {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (h : PredictablySuperhedges information (gaussianReal 0 1) stock 1 f fun _ ↦ x) :
    ∃ a : ℝ, ∀ y, 0 < y → f (Real.log y) ≤ x + a * (y - 1) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, φ 1 = fun _ ↦ a := stronglyMeasurable_bot_iff.1 (hφ 0 one_pos)
  refine ⟨a, fun y hy ↦ ?_⟩
  have hclosed : IsClosed {n : ℝ | f n ≤ x + a * (Real.exp n - 1)} :=
    isClosed_le hf (by fun_prop)
  have hae : {n : ℝ | f n ≤ x + a * (Real.exp n - 1)} =ᵐ[volume] Set.univ := by
    refine Filter.eventuallyEqSet_univ.2 ?_
    filter_upwards [(gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h] with n hn
    change f n ≤ x + martingaleTransform φ stock 1 n at hn
    simpa only [gain_eq, ha] using hn
  have hlog := Set.eq_univ_iff_forall.1 (hclosed.ae_eq_univ_iff_eq.1 hae) (Real.log y)
  change f (Real.log y) ≤ x + a * (Real.exp (Real.log y) - 1) at hlog
  rwa [Real.exp_log hy] at hlog

/-- **The stock is the cheapest superhedge of the call**, whatever the strike. -/
theorem superhedges_call_iff {K x : ℝ} (hK : 0 ≤ K) :
    PredictablySuperhedges information (gaussianReal 0 1) stock 1 (call K) (fun _ ↦ x) ↔ 1 ≤ x := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_shares_of_superhedges (by unfold call; fun_prop) h
    have hpos {y : ℝ} (hy : 0 < y) : y - K ≤ x + a * (y - 1) ∧ 0 ≤ x + a * (y - 1) := by
      have h := ha y hy
      rw [call, Real.exp_log hy] at h
      exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
    have ha1 : 1 ≤ a := by
      by_contra! hlt
      have h1 : 0 < 1 - a := sub_pos.2 hlt
      have := (hpos (y := (|x + K - a| + 1) / (1 - a)) (by positivity)).1
      have h2 : (1 - a) * ((|x + K - a| + 1) / (1 - a)) = |x + K - a| + 1 :=
        mul_div_cancel₀ _ h1.ne'
      linarith [le_abs_self (x + K - a)]
    by_contra! hlt
    have h1 : 0 < a - x := by linarith
    have := (hpos (y := (a - x) / (2 * a)) (by positivity)).2
    have h2 : a * ((a - x) / (2 * a)) = (a - x) / 2 := by field_simp
    linarith
  · intro hx
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ stronglyMeasurable_const, ae_of_all _ fun n ↦ ?_⟩
    change call K n ≤ x + martingaleTransform _ stock 1 n
    rw [gain_eq]
    exact max_le (by linarith) (by linarith [Real.exp_pos n])

/-- **The prices of the call under the equivalent martingale measures have supremum one**, the price
of the stock. -/
theorem iSup_call_price_eq_one {K : ℝ} (hK : 0 ≤ K) :
    ⨆ Q, ⨆ _ : IsEMM information (gaussianReal 0 1) stock 1 Q,
      ∫⁻ n, ENNReal.ofReal (call K n) ∂Q = 1 := by
  rw [← iInf_superhedgingCapital_eq_iSup_lintegral (fun t _ ↦ stock_adapted t) noArbitrage
    (measurable_call K) (ae_of_all _ (call_nonneg K))]
  simp only [superhedges_call_iff hK]
  refine le_antisymm ((iInf₂_le 1 le_rfl).trans_eq ENNReal.ofReal_one)
    (le_iInf₂ fun x hx ↦ ENNReal.one_le_ofReal.2 hx)

/-- **Some equivalent martingale measure prices the call within `ε` of the stock.** -/
theorem exists_isEMM_call_price_gt {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ Q, IsEMM information (gaussianReal 0 1) stock 1 Q ∧ Integrable (call K) Q ∧
      1 - ε < ∫ n, call K n ∂Q := by
  by_contra! h
  have := (superhedges_call_iff hK).1 ((predictablySuperhedges_const_iff_forall_integral_le
    (fun t _ ↦ stock_adapted t) noArbitrage (measurable_call K)).2 fun Q hQ hX ↦ h Q hQ hX)
  linarith

/-- **No equivalent martingale measure prices the call at the stock price** when the strike is
positive: the call then pays less than the stock in every state. -/
theorem call_price_lt_one {K : ℝ} (hK : 0 < K) {Q : Measure ℝ}
    (hQ : IsEMM information (gaussianReal 0 1) stock 1 Q) : ∫ n, call K n ∂Q < 1 := by
  have := hQ.isProb
  have hexp : Integrable Real.exp Q := hQ.integrable (t := 1) le_rfl
  have hle (n : ℝ) : call K n < Real.exp n := max_lt (sub_lt_self _ hK) (Real.exp_pos n)
  have hcall : Integrable (call K) Q := hexp.mono' (measurable_call K).aestronglyMeasurable
    (ae_of_all _ fun n ↦ by rw [Real.norm_of_nonneg (call_nonneg K n)]; exact (hle n).le)
  have hmean : ∫ n, Real.exp n ∂Q = 1 := by
    have h := hQ.martingale.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
    simpa [stock] using h.symm
  have hpos : 0 < ∫ n, (Real.exp n - call K n) ∂Q :=
    (integral_pos_iff_support_of_nonneg (fun n ↦ (sub_pos.2 (hle n)).le) (hexp.sub hcall)).2 (by
      rw [Function.support_eq_univ fun n ↦ (sub_pos.2 (hle n)).ne']
      simp)
  rw [integral_sub hexp hcall, hmean] at hpos
  linarith

/-- **A claim with an infinite superhedging price.** No capital superhedges the square of the stock,
so its prices under the equivalent martingale measures are unbounded, although the measure of
`isEMM_gaussian` prices it at a finite number. -/
theorem iSup_square_price_eq_top :
    ⨆ Q, ⨆ _ : IsEMM information (gaussianReal 0 1) stock 1 Q,
      ∫⁻ n, ENNReal.ofReal (Real.exp n ^ 2) ∂Q = ∞ := by
  rw [← iInf_superhedgingCapital_eq_iSup_lintegral (fun t _ ↦ stock_adapted t) noArbitrage
    (Real.measurable_exp.pow_const 2) (ae_of_all _ fun n ↦ sq_nonneg _), iInf₂_eq_top]
  intro x hx
  obtain ⟨a, ha⟩ := exists_shares_of_superhedges (by fun_prop) hx
  have h := ha (|x| + |a| + 1) (by positivity)
  rw [Real.exp_log (by positivity)] at h
  nlinarith [le_abs_self x, le_abs_self a, abs_nonneg x, abs_nonneg a,
    mul_nonneg (abs_nonneg x) (abs_nonneg a),
    mul_le_mul_of_nonneg_right (le_abs_self a) (add_nonneg (abs_nonneg x) (abs_nonneg a))]

/-- The Gaussian martingale law gives the square of the stock a finite price. -/
theorem integrable_square_gaussian :
    Integrable (fun n ↦ Real.exp n ^ 2) (gaussianReal (-1 / 2) 1) := by
  simpa [← Real.exp_nat_mul] using integrable_exp_mul_gaussianReal (μ := -1 / 2) (v := 1) 2

end MathFinLibExamples.CallUpperPrice
