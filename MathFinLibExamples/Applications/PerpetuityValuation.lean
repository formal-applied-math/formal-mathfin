/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Checking perpetual payment values

## Main results

`payment_quote_audit` combines Andreas Löffler's bounded-price and perpetual equivalence results
from PR #857. Two rules that agree on the next payment at each date agree on every later payment
under the stated pricing recursions, equivalent laws and deterministic subjective growth.
For nonnegative prices bounded by four times the cash flow at each payment date, the next 21
payments capture at least 99 percent of the value at each valuation date, almost surely under P.

Andreas Löffler's public exit-tree model in PR #857 illustrates what can happen without
agreement on the next payment. `exit_tree_payment_sums` computes the two infinite payment
sums on each information atom. At date zero the price is 2, the subjective sum is 1 and the
pricing sum is 2. The expectations and continuation limits in this calculation are for
the model's explicit atom averages.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Chapter 1 and Theorem 2.3 (valuation background).
* [J. Laitenberger and A. Löffler, *The structure of the distributions of cash flows and
  discount rates in multiperiod valuation problems*][LaitenbergerLoeffler2006],
  Propositions 1 and 2 (the finite-horizon antecedents of Löffler's perpetual equivalences).

## Tags

discounted cash flow, transversality, continuation value, MSC 91G50, JEL G32
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace MathFinLib.Examples.PerpetuityValuation

open DCF DCF.LaitenbergerLoeffler

/-- A four-times price bound and agreement on next-payment quotes certify agreement at every
future date and a 21-payment subjective valuation with at most one percent of value omitted. -/
theorem payment_quote_audit {Ω : Type*} {m : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {g k r : ℕ → ℝ}
    (he : IsEquivProbMeasure P Q)
    (cp : ∀ i, Integrable (CF i) P) (cq : ∀ i, Integrable (CF i) Q)
    (vp : ∀ i, Integrable (V i) P) (vq : ∀ i, Integrable (V i) Q)
    (mc : ∀ i, Measurable[F i] (CF i)) (mv : ∀ i, Measurable[F i] (V i))
    (nz : ∀ i, ∀ᵐ w ∂P, CF i w ≠ 0)
    (hg : ∀ i, P[CF (i + 1) | F i] =ᵐ[P] (1 + g i) • CF i)
    (gp : ∀ i, 0 < 1 + g i) (kp : ∀ i, 0 < 1 + k i) (rp : ∀ i, 0 < 1 + r i)
    (hp : ∀ i, (1 + k i) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i])
    (hq : ∀ i, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i])
    (hn : ∀ i, 0 ≤ᵐ[Q] V i) (hb : ∀ i, V (i + 1) ≤ᵐ[Q] (4 : ℝ) • CF (i + 1))
    (quotes : ∀ i, SamePayment P Q F CF k r i (i + 1)) :
    (∀ t s, t < s → SamePayment P Q F CF k r t s) ∧
    (∀ t, ∀ᵐ w ∂P, Tendsto (fun n ↦ ∑ s ∈ Finset.Ioc t (t + n),
      (P[CF s | F t]) w / discountDenom k t s) atTop (𝓝 (V t w))) ∧
    (∀ t, ∀ᵐ w ∂P,
      let paid := ∑ s ∈ Finset.Ioc t (t + 21), (P[CF s | F t]) w / discountDenom k t s
      0 ≤ V t w - paid ∧ V t w - paid ≤ V t w / 100) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have qt : TV Q F V r := fun t ↦
    BoundedRatio.transversality h4 (fun i ↦ cq (i + 1)) vq (mv t) hn hb rp hq
  obtain ⟨_, hnext, hall, hsum⟩ :=
    perpetual_equivalences he cp cq vp vq mc mv nz hg gp kp rp hp hq qt
  have pt := hnext.mpr quotes
  have payments := hall.mp pt
  refine ⟨payments, hsum.mp pt, fun t ↦ ?_⟩
  have ht : t ≤ t + 21 := Nat.le_add_right t 21
  have hcut := valuationWithContinuation (T := t + 21) (u := t + 21)
    (fun i _ ↦ cp (i + 1)) (fun i _ ↦ vp i) (mv t)
    (fun i _ ↦ (kp i).ne') (fun i _ ↦ hp i) ht le_rfl
  have hcont := discounted_market_value_eq_of_termwise he
    (fun i ↦ cp (i + 1)) (fun i ↦ cq (i + 1)) vp vq (mv t)
    (fun i ↦ (kp i).ne') (fun i ↦ (rp i).ne') hp hq (payments t) ht
  have hbound := BoundedRatio.geometric_bound h4 (fun i ↦ cq (i + 1))
    vq (mv t) hn hb rp hq 21
  filter_upwards [hcut, he.ac'.ae_le hcont, he.ac'.ae_le hbound, he.ac'.ae_le (hn t)]
    with w hprice htransfer herror hnonneg
  have herr : V t w - (∑ s ∈ Finset.Ioc t (t + 21),
      (P[CF s | F t]) w / discountDenom k t s) =
      (Q[V (t + 21) | F t]) w / discountDenom r t (t + 21) := by
    rw [← htransfer, hprice]
    ring
  dsimp only
  rw [herr]
  have hpercent : (4 / (1 + 4) : ℝ) ^ 21 ≤ 1 / 100 := by norm_num
  refine ⟨herror.1, herror.2.trans ?_⟩
  calc
    _ ≤ (1 / 100) * V t w := mul_le_mul_of_nonneg_right hpercent hnonneg
    _ = V t w / 100 := by rw [mul_comm, div_eq_mul_one_div (V t w)]

open DCF.PositiveDCFExample

/-- At every date the subjective payments sum to the current cash flow, while the pricing
payments sum to the entire firm value. Payment `n + 1` is the `n`th summand. -/
theorem exit_tree_payment_sums (t : ℕ) (w : Path) :
    HasSum (fun n : ℕ ↦ E false t (C (t + (n + 1))) w /
      discountDenom (fun _ ↦ 1) t (t + (n + 1))) (C t w) ∧
    HasSum (fun n : ℕ ↦ E true t (C (t + (n + 1))) w /
      discountDenom (fun _ ↦ 1) t (t + (n + 1))) (V t w) := by
  have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have geometric : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have h := (hasSum_geometric_of_norm_lt_one hhalf).mul_right (1 / 2)
    norm_num at h
    simpa only [pow_succ] using h
  have weighted : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1)) 2 := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hhalf).mul_right (1 / 2)
    norm_num [Nat.choose_one_right] at h
    simpa only [pow_succ, mul_assoc] using h
  have moment (q : Bool) (n : ℕ) : E q t (C (t + n)) w =
      C t w + coeff q 1 0 n * H t w := by
    have hpay : payoff 1 0 (t + n) = C (t + n) := by
      funext v
      simp [payoff]
    simpa only [hpay, one_mul] using expectation q 1 0 t n w
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  constructor
  · have hs := geometric.mul_left (C t w)
    rw [mul_one] at hs
    refine hs.congr fun s ↦ Finset.sum_congr rfl (fun n _ ↦ ?_)
    dsimp only
    rw [moment, discountDenom_const_add, htwo]
    simp only [coeff, Bool.false_eq_true, ite_false, zero_mul, add_zero, div_eq_mul_inv,
      one_mul, inv_pow]
  · have hs := (geometric.mul_left (C t w)).add (weighted.mul_left (H t w / 2))
    have htotal : C t w * 1 + H t w / 2 * 2 = V t w := by rw [V]; ring
    rw [htotal] at hs
    refine hs.congr fun s ↦ Finset.sum_congr rfl (fun n _ ↦ ?_)
    dsimp only
    rw [moment, discountDenom_const_add, htwo]
    simp only [coeff, ite_true, one_mul, add_zero, Nat.cast_add, Nat.cast_one, div_eq_mul_inv,
      inv_pow]
    ring

/-- At date zero, the exit tree has price 2, with discounted payment sums 1 under the subjective
atom averages and 2 under the pricing atom averages. The first discounted payments are already
different. The continuation vanishes at every date under the pricing averages and tends to 1
at date zero under the subjective averages. -/
theorem exit_tree_date_zero (w : Path) :
    V 0 w = 2 ∧
    (∑' n : ℕ, E false 0 (C (n + 1)) w / (2 : ℝ) ^ (n + 1)) = 1 ∧
    (∑' n : ℕ, E true 0 (C (n + 1)) w / (2 : ℝ) ^ (n + 1)) = 2 ∧
    (E false 0 (C 1) w / 2 = 1 / 2 ∧ E true 0 (C 1) w / 2 = 3 / 4) ∧
    (∀ t v, Tendsto (discounted true t v) atTop (𝓝 0)) ∧
    Tendsto (discounted false 0 w) atTop (𝓝 1) ∧
    ¬ Tendsto (discounted false 0 w) atTop (𝓝 0) := by
  obtain ⟨hp, hq⟩ := exit_tree_payment_sums 0 w
  obtain ⟨hQ, hP⟩ := counterexample
  have hc : C 0 w = 1 := by simp [C]
  have hv : V 0 w = 2 := by norm_num [V, C, H]
  have denom (s : ℕ) : discountDenom (fun _ ↦ 1) 0 s = (2 : ℝ) ^ s := by
    rw [discountDenom_zero_eq_pow (fun _ _ ↦ rfl), show (1 : ℝ) + 1 = 2 by norm_num]
  simp only [denom, Nat.zero_add] at hp hq
  exact ⟨hv, hp.tsum_eq.trans hc, hq.tsum_eq.trans hv, first_payment w, hQ,
    by simpa [H] using (both_limits 0 w).1, hP w⟩

end MathFinLib.Examples.PerpetuityValuation
