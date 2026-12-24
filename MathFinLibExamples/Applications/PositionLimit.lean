/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Position limits and loss limits when the price can gap

A desk trades one stock against a money market account. The price may jump. Two rules are common: a
**position limit**, at most `c` shares long or short, and a **loss limit**, the account is never
more than `L` below its start. What do they imply, whatever the desk does in between?

**Position limit.** Let `Q` be a pricing measure and let `K` be the forward price of the stock for
the date `T`. The probability under `Q` that the discounted gain or loss of the desk reaches the
level `ℓ` by `T` is at most `2 c / ℓ` times the price of the straddle struck at `K`, one call
and one put. The bound needs two option quotes and no model of the jumps. With a limit of 1,000
shares and a straddle at 4 or less, a gain or loss of 40,000 has `Q`-probability at most `20%`.
Equivalently, a contract which pays 1 in discounted money when the account has moved by `ℓ` costs at
most as much as `2 c / ℓ` straddles.

**Loss limit.** If there is a local pricing law, a desk with a loss limit whose gain is positive
with positive probability also loses with positive probability. This holds under the law of the
market, not only under the pricing law.

**How good is the first bound?** A stock at 100 moves to 110 or 90 at an announcement, in discounted
money. The gain of one share reaches 10 when the announcement comes by `T`, and the bound is twice
the probability of that. If the move has mean zero given the time, `P` is a pricing measure (not
proved here), and then the factor `2` cannot be replaced by a number below `1`.

The probability is the one of the pricing measure, in which risk premia are included, and not the
historical one. Interest is constant, the holding is predictable, so it cannot react to a jump at
the time of the jump, and there are no costs.

## Main results

* `lintegral_deflated_eq_straddle`: the mean move of the discounted price is the straddle price.
* `probability_level_le_straddle`, `probability_level_le_fifth`: the position limit.
* `loss_limit_has_losses`: the loss limit.
* `one_share_announcement`: the bound for one share and one announcement.

## References

* [D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*][Burkholder1988],
  Theorem 2.3
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

position limit, loss limit, straddle, jump risk, trading gains, no arbitrage, JEL G13, MSC 60G44
-/

@[expose] public section

namespace MathFinLib.Examples.PositionLimit

open MeasureTheory ProbabilityTheory Filter Set MathFinLib MathFinLib.Contracts
open scoped NNReal ENNReal Topology

section PositionLimit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {M : Market Unit Ω} {Q : Measure Ω} {T : ℝ≥0}
  {r x₀ : ℝ} (hN : M.IsMoneyMarket r) (hx : ∀ ω, M.asset () 0 ω = x₀)
  (hQ : M.IsPricingMeasure T Q)

/-- The price of the straddle at the forward price `x₀ e^{rT}`: one call and one put. -/
noncomputable def straddle (M : Market Unit Ω) (Q : Measure Ω) (T : ℝ≥0) (r x₀ : ℝ) : ℝ :=
  M.price Q (europeanCall (x₀ * Real.exp (r * T)) T)
    + M.price Q (europeanPut (x₀ * Real.exp (r * T)) T)

include hN hx hQ

/-- **The mean absolute move of the discounted price is the price of the straddle** at the forward
price. -/
theorem lintegral_deflated_eq_straddle :
    ∫⁻ ω, ‖M.deflated () T ω - M.deflated () 0 ω‖ₑ ∂Q = ENNReal.ofReal (straddle M Q T r x₀) := by
  have := hQ.isProb
  have hN0 (ω : Ω) : M.numeraire 0 ω = 1 := by simp [hN.numeraire_eq]
  have hS : Integrable (M.asset () T) Q := hQ.integrable_asset_of_numeraire_exp hN
  set K := x₀ * Real.exp (r * T) with hK
  have hd (ω : Ω) : M.deflated () T ω - M.deflated () 0 ω
      = Real.exp (-r * T) * (M.asset () T ω - K) := by
    rw [Market.deflated, Market.deflated, hN0, hN.numeraire_eq, hx, div_one, hK, mul_sub,
      mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
      Real.exp_neg, div_eq_inv_mul]
  have hi : Integrable (fun ω ↦ M.asset () T ω - K) Q := hS.sub (integrable_const K)
  have habs (x : ℝ) : |x - K| = max (x - K) 0 + max (K - x) 0 := by
    rw [← neg_sub x K, max_zero_add_max_neg_zero_eq_abs_self]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (by simpa only [hd] using hi.const_mul _),
    straddle, Market.price_europeanCall_of_numeraire_exp hN,
    Market.price_europeanPut_of_numeraire_exp hN, ← hK, ← mul_add, ← integral_add hi.pos_part
      ((integrable_congr (.of_forall fun ω ↦ by simp)).1 hi.neg_part), ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [hd, norm_mul, Real.norm_eq_abs, Real.abs_exp, habs]

variable [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P] (hq : IsEquivProbMeasure M.P Q)
  (hc : ∀ ω, IsCadlag fun t ↦ M.deflated () (min t T) ω) {H : ℝ≥0 × Ω → ℝ}
  (hH : StronglyMeasurable[M.𝓕.predictable] H)

include hq hc hH

/-- **Position limit.** If the desk holds at most `c` shares, long or short, the `Q`-probability
that its discounted gain or loss reaches `ℓ > 0` by the date `T` is at most `2 c / ℓ` straddles. -/
theorem probability_level_le_straddle {c : ℝ≥0} (hb : ∀ z, |H z| ≤ c) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Q {ω | ∃ t ≤ T, ℓ ≤ |M.holdingGain T () H t ω|}
      ≤ ENNReal.ofReal (2 * c / ℓ * straddle M Q T r x₀) := by
  have h := Market.mul_measure_holdingGain_le hQ hq (fun _ ↦ hc) () hH hb
    (r := ENNReal.ofReal ℓ)
  rw [lintegral_deflated_eq_straddle hN hx hQ] at h
  have hsub : {ω | ∃ t ≤ T, ℓ ≤ |M.holdingGain T () H t ω|}
      ⊆ {ω | ENNReal.ofReal ℓ ≤ supUpTo T (M.holdingGain T () H) ω} := by
    rintro ω ⟨t, ht, h1⟩
    refine le_trans ?_ (enorm_le_supUpTo (M.holdingGain T () H) ht ω)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h1
  refine (measure_mono hsub).trans ?_
  rw [mul_div_right_comm, mul_assoc, mul_comm (2 / ℓ), mul_div_assoc', mul_comm _ (2 : ℝ),
    ENNReal.ofReal_div_of_pos hℓ, ENNReal.le_div_iff_mul_le (.inl (by simpa using hℓ))
      (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_coe_nnreal, mul_assoc]

/-- **In numbers**: with at most 1,000 shares and a straddle at 4 or less, the discounted gain or
loss reaches 40,000 with `Q`-probability at most `1/5`. -/
theorem probability_level_le_fifth (hb : ∀ z, |H z| ≤ 1000) (hs : straddle M Q T r x₀ ≤ 4) :
    Q {ω | ∃ t ≤ T, 40000 ≤ |M.holdingGain T () H t ω|} ≤ 1 / 5 := by
  refine (probability_level_le_straddle hN hx hQ hq hc hH (c := 1000) (by simpa using hb)
    (by norm_num)).trans ?_
  rw [show (1 / 5 : ℝ≥0∞) = ENNReal.ofReal (1 / 5) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  linarith

end PositionLimit

/-- **Loss limit.** Let the market have a local pricing law up to `T`. If the total gain of a
predictable, locally bounded strategy in finitely many assets never falls below `-L` and is positive
at `T` with positive probability, then it is negative at `T` with positive probability. Both
probabilities are those of the market. -/
theorem loss_limit_has_losses {ι Ω : Type*} [MeasurableSpace Ω] {M : Market ι Ω} {T : ℝ≥0}
    [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hM : (M.localPricingLaws T).Nonempty) (s : Finset ι)
    (hc : ∀ i ∈ s, ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) {H : ι → ℝ≥0 × Ω → ℝ}
    (hH : ∀ i ∈ s, StronglyMeasurable[M.𝓕.predictable] (H i))
    (hb : ∀ i ∈ s, IsLocallyBounded M.𝓕 M.P (H i)) {L : ℝ}
    (hL : ∀ᵐ ω ∂M.P, ∀ t ≤ T, -L ≤ ∑ i ∈ s, M.holdingGain T i (H i) t ω)
    (hwin : M.P {ω | 0 < ∑ i ∈ s, M.holdingGain T i (H i) T ω} ≠ 0) :
    M.P {ω | ∑ i ∈ s, M.holdingGain T i (H i) T ω < 0} ≠ 0 := fun h ↦ by
  obtain ⟨Q, hQ⟩ := hM
  have h0 : ∀ᵐ ω ∂M.P, 0 ≤ ∑ i ∈ s, M.holdingGain T i (H i) T ω :=
    (measure_eq_zero_iff_ae_notMem.1 h).mono fun ω hω ↦ not_lt.1 hω
  refine hwin (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [Market.no_arbitrage_sum_holdingGain hQ s hc hH hb hL h0] with ω hω
    (h1 : 0 < ∑ i ∈ s, M.holdingGain T i (H i) T ω)
  exact h1.ne' hω

/-! ### One share and one announcement -/

section Announcement

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D θ : Ω → ℝ} {hD : Measurable D}
  {hθ : Measurable θ} {s₀ r δ : ℝ} (T : ℝ≥0)

/-- **One share, one announcement.** The discounted price `s₀` moves by `δ` at the time `θ > 0`, up
or down. The gain of one share reaches `δ` by the date `T` with the probability `p` that the
announcement comes by `T`. The bound for a position limit of one share is `2 E|D_T - D_0| / δ`,
which is `2 p`. -/
theorem one_share_announcement [IsFiniteMeasure P] (hpos : ∀ ω, 0 < θ ω) (hδ : 0 < δ)
    (hD' : ∀ ω, |D ω - s₀| = δ) :
    P {ω | ∃ t ≤ T, δ ≤ |(Market.revealed P hD hθ s₀ r).holdingGain T () 1 t ω|}
        = P {ω | θ ω ≤ T} ∧
      2 * ∫⁻ ω, ‖(Market.revealed P hD hθ s₀ r).deflated () T ω
          - (Market.revealed P hD hθ s₀ r).deflated () 0 ω‖ₑ ∂P
        = ENNReal.ofReal δ * (2 * P {ω | θ ω ≤ T}) := by
  constructor
  · refine measure_congr ?_
    filter_upwards [Market.holdingGain_revealed (P := P) (hD := hD) (hθ := hθ) (s₀ := s₀) (r := r)
      (T := T) (H := 1) stronglyMeasurable_const
      (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp)] with ω h
    have h1 (t : ℝ≥0) (ht : t ≤ T) : |(Market.revealed P hD hθ s₀ r).holdingGain T () 1 t ω|
        = if θ ω ≤ t then δ else 0 := by
      simp only [h t, min_eq_left ht, hpos ω, true_and, Pi.one_apply, one_mul]
      split_ifs <;> simp [hD']
    refine ⟨fun ⟨t, ht, h2⟩ ↦ ?_, fun h2 ↦ ⟨T, le_rfl, ?_⟩⟩
    · rw [h1 t ht] at h2
      split_ifs at h2 with h3
      · exact h3.trans (NNReal.coe_le_coe.2 ht)
      · exact (hδ.not_ge h2).elim
    · rw [h1 T le_rfl, ite_eq_left (show θ ω ≤ T from h2)]
  · have e (ω : Ω) : ‖(Market.revealed P hD hθ s₀ r).deflated () T ω
        - (Market.revealed P hD hθ s₀ r).deflated () 0 ω‖ₑ
        = {ω | θ ω ≤ T}.indicator (fun _ ↦ ENNReal.ofReal δ) ω := by
      have h0 : ¬θ ω ≤ ((0 : ℝ≥0) : ℝ) := (hpos ω).not_ge
      rw [Real.eNorm_eq_ofReal_abs, Market.deflated_revealed, Market.deflated_revealed, indicator]
      simp only [ite_eq_right h0, mem_ofPred_eq]
      split_ifs <;> simp [hD']
    simp only [e]
    rw [lintegral_indicator_const (measurableSet_le hθ measurable_const)]
    ring

end Announcement

end MathFinLib.Examples.PositionLimit
