/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler, Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.LaitenbergerLoeffler
public import MathFinLib.Pricing.DCF.TermwiseTransversality

/-!
# Valuation of a firm with an infinite life

Extension of Laitenberger and Löffler (2006), Propositions 1 and 2.
Only the implication from individual payment values to P-transversality
uses Q-transversality. All conditions concern every valuation date.

## Main definitions

* `TV`: the discounted conditional expectation of future firm values tends to zero
  at every valuation date under the specified measure and discount rates.
* `SamePayment`: the two valuation rules assign the same present value to an individual
  future cash flow.

## Main results

* `perpetual_equivalences`: five equivalent conditions given Q-transversality.
* `gordon_at_all_dates`: constant growth and cost of capital.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorems 2.2 and 2.3 (background).
* [J. Laitenberger and A. Löffler, *The structure of the distributions of cash flows and
  discount rates in multiperiod valuation problems*][LaitenbergerLoeffler2006],
  Propositions 1 and 2.

## Tags

discounted cash flow, transversality, valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology
namespace MathFinLib.DCF.LaitenbergerLoeffler

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {g k r : ℕ → ℝ}

/-- Transversality of values under measure `M` at rates `d`, at every valuation date. -/
def TV (M : Measure Ω) (F : Filtration ℕ m) (V : ℕ → Ω → ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ t, ∀ᵐ w ∂M, Tendsto (fun n =>
    (M[V (t + n) | F t]) w / discountDenom d t (t + n)) atTop (𝓝 0)

/-- The two valuation rules give the same price at `t` for the payment at `s`. -/
def SamePayment (P Q : Measure Ω) (F : Filtration ℕ m) (CF : ℕ → Ω → ℝ)
    (k r : ℕ → ℝ) (t s : ℕ) : Prop :=
  (fun w => (P[CF s | F t]) w / discountDenom k t s) =ᵐ[Q]
    fun w => (Q[CF s | F t]) w / discountDenom r t s

/-- Equal prices for the next payment at every date suffice under
deterministic conditional growth. This step uses no market values. -/
theorem all_of_next (he : IsEquivProbMeasure P Q)
    (cp : ∀ i, Integrable (CF i) P) (cq : ∀ i, Integrable (CF i) Q)
    (mc : ∀ i, Measurable[F i] (CF i))
    (hg : ∀ i, P[CF (i + 1) | F i] =ᵐ[P] (1 + g i) • CF i)
    (hk : ∀ i, 1 + k i ≠ 0) (hr : ∀ i, 1 + r i ≠ 0)
    (hn : ∀ i, SamePayment P Q F CF k r i (i + 1)) :
    ∀ t s, t < s → SamePayment P Q F CF k r t s := by
  intro t s h
  have hq : DeterministicCashFlowGrowth Q F CF
      (fun i => (1+r i)*(1+g i)/(1+k i)-1) s := by
    intro i _
    have hi := hn i
    unfold SamePayment at hi
    filter_upwards [hi, he.ac.ae_le (hg i)] with w hw hp
    change (P[CF (i + 1) | F i]) w / discountDenom k i (i + 1) =
      (Q[CF (i + 1) | F i]) w / discountDenom r i (i + 1) at hw
    rw [discountDenom_succ k le_rfl, discountDenom_succ r le_rfl,
      discountDenom_self, discountDenom_self, one_mul, one_mul] at hw
    change (P[CF (i + 1) | F i]) w = (1 + g i) * CF i w at hp
    rw [hp] at hw
    change (Q[CF (i + 1) | F i]) w = (1 + ((1 + r i) * (1 + g i) / (1 + k i) - 1)) * CF i w
    rw [(div_eq_iff (hr i)).mp hw.symm]
    ring
  have a := condExp_cashFlow_of_growth (T := s) (g := g)
    (fun i _ => cp i) (mc t) (fun i _ => hg i) h.le le_rfl
  have b := condExp_cashFlow_of_growth (fun i _ => cq i) (mc t) hq h.le le_rfl
  have d := discountDenom_growth_ratio (T := s) (g := g)
    (fun i _ => hk i) (fun i _ => hr i) h.le le_rfl
  unfold SamePayment
  filter_upwards [he.ac.ae_le a, b] with w hw hw'
  change (P[CF s | F t]) w = discountDenom g t s * CF t w at hw
  change (Q[CF s | F t]) w =
    discountDenom (fun i => (1 + r i) * (1 + g i) / (1 + k i) - 1) t s * CF t w at hw'
  rw [hw, hw']
  calc
    _ = (discountDenom g t s / discountDenom k t s) * CF t w := by ring
    _ = _ := by rw [← d]; ring

private theorem positive_limit {t : ℕ} {L : ℝ}
    (gp : ∀ i, 0 < 1 + g i) (kp : ∀ i, 0 < 1 + k i)
    (hl : Tendsto (fun n => cashFlowValueMultiplier g k t (t + n)) atTop (𝓝 L)) :
    0 < L := by
  have pos : ∀ s, 0 < discountDenom g t s / discountDenom k t s :=
    by
      intro s
      unfold discountDenom
      exact div_pos (Finset.prod_pos fun i _ => gp i) (Finset.prod_pos fun i _ => kp i)
  apply lt_of_lt_of_le (pos (t+1))
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  unfold cashFlowValueMultiplier
  refine Finset.single_le_sum (f := fun s => discountDenom g t s / discountDenom k t s)
    (fun s _ => (pos s).le) ?_
  exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩

/-- Five equivalent assertions, each compared with P-transversality. -/
theorem perpetual_equivalences
    (he : IsEquivProbMeasure P Q)
    (cp : ∀ i, Integrable (CF i) P) (cq : ∀ i, Integrable (CF i) Q)
    (vp : ∀ i, Integrable (V i) P) (vq : ∀ i, Integrable (V i) Q)
    (mc : ∀ i, Measurable[F i] (CF i)) (mv : ∀ i, Measurable[F i] (V i))
    (nz : ∀ i, ∀ᵐ w ∂P, CF i w ≠ 0)
    (hg : ∀ i, P[CF (i + 1) | F i] =ᵐ[P] (1 + g i) • CF i)
    (gp : ∀ i, 0 < 1 + g i) (kp : ∀ i, 0 < 1 + k i) (rp : ∀ i, 0 < 1 + r i)
    (hp : ∀ i, (1 + k i) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i])
    (hq : ∀ i, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i])
    (qt : TV Q F V r) :
    (TV P F V k ↔ ∃ A : ℕ → ℝ, ∀ t, 0 < A t ∧ V t =ᵐ[P] A t • CF t) ∧
    (TV P F V k ↔ ∀ t, SamePayment P Q F CF k r t (t + 1)) ∧
    (TV P F V k ↔ ∀ t s, t < s → SamePayment P Q F CF k r t s) ∧
    (TV P F V k ↔ ∀ t, ∀ᵐ w ∂P, Tendsto (fun n =>
      ∑ s ∈ Finset.Ioc t (t + n), (P[CF s | F t]) w / discountDenom k t s)
        atTop (𝓝 (V t w))) := by
  have hk := fun i => (kp i).ne'
  have hr := fun i => (rp i).ne'
  have ratio : TV P F V k → ∃ A : ℕ → ℝ, ∀ t, 0 < A t ∧ V t =ᵐ[P] A t • CF t := by
    intro ht
    have ex := fun t =>
      (perpetual_ratio_iff cp vp (mc t) (mv t) (nz t) hg hk hp).mp (ht t)
    have hA := fun t => Classical.choose_spec (ex t)
    exact ⟨fun t => Classical.choose (ex t), fun t => ⟨positive_limit gp kp (hA t).1, (hA t).2⟩⟩
  have step : (∃ A : ℕ → ℝ, ∀ t, 0 < A t ∧ V t =ᵐ[P] A t • CF t) →
      ∀ t, SamePayment P Q F CF k r t (t+1) := by
    rintro ⟨A, ha⟩ t
    exact valuation_equivalence_of_proportional_value (A := A) (T := t+1) (g := g) he
      (fun i _ => cp i) (fun i _ => cq i) (mc t) (fun i _ => hg i)
      (fun i _ => (ha (i + 1)).2) (fun i _ => (add_pos zero_lt_one (ha (i + 1)).1).ne')
      (fun i _ => hk i) (fun i _ => hr i) (fun i _ => hp i) (fun i _ => hq i)
      (Nat.le_succ t) le_rfl
  have extendPayments := all_of_next he cp cq mc hg hk hr
  have back : (∀ t s, t < s → SamePayment P Q F CF k r t s) → TV P F V k := by
    intro hall t
    exact (transversality_iff_of_termwise he (fun i => cp (i + 1)) (fun i => cq (i + 1))
      vp vq (mv t) hk hr hp hq (hall t)).mpr (qt t)
  refine ⟨⟨ratio, fun h => back (extendPayments (step h))⟩,
    ⟨fun h => step (ratio h), fun h => back (extendPayments h)⟩,
    ⟨fun h => extendPayments (step (ratio h)), back⟩, ?_⟩
  unfold TV
  apply forall_congr'
  intro t
  exact (infinite_valuation_iff_conditional_transversality
      (fun i => cp (i + 1)) vp (mv t) hk hp).symm

/-- The sixth assertion for constant rates. No Q hypothesis is needed here. -/
theorem gordon_at_all_dates {a b : ℝ}
    (cp : ∀ i, Integrable (CF i) P) (vp : ∀ i, Integrable (V i) P)
    (mc : ∀ i, Measurable[F i] (CF i)) (mv : ∀ i, Measurable[F i] (V i))
    (hg : ∀ i, P[CF (i + 1) | F i] =ᵐ[P] (1 + a) • CF i)
    (ha : 0 < 1 + a) (hab : a < b)
    (hp : ∀ i, (1 + b) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i]) :
    TV P F V (fun _ => b) ↔ ∀ t, V t =ᵐ[P] ((1+a)/(b-a)) • CF t := by
  unfold TV
  apply forall_congr'
  intro t
  simpa only [discountDenom_const_add] using
    (gordon_growth_iff_transversality cp vp (mc t) (mv t) hg ha.le
      (show 0 < 1+b by linarith) hab hp).symm

end MathFinLib.DCF.LaitenbergerLoeffler
