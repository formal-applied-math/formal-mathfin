/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Transversality
public import Mathlib.Tactic

/-!
# Bounded price-dividend ratios imply transversality

Research extension motivated by J. Laitenberger and A. Löffler (2006),
The structure of the distributions of cash flows and discount rates in
multiperiod valuation problems, OR Spectrum 28, 289–299, Propositions 1–2,
doi:10.1007/s00291-005-0001-8. The bound below is not attributed to that paper.

M can be P with deterministic costs of capital or Q with deterministic
risk-free rates. We use 0 ≤ V and V ≤ A * CF, not totalized division.
Only future payments are constrained. No conditional growth, constant
rates, change of measure or limit assumption enters the estimate.

## Main results

* `geometric_bound`: a geometric bound on the discounted expected future value.
* `transversality` and `valuation`: the limit and the resulting DCF sum.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Chapter 1 (background for this extension).
* [J. Laitenberger and A. Löffler, *The structure of the distributions of cash flows and
  discount rates in multiperiod valuation problems*][LaitenbergerLoeffler2006],
  Propositions 1 and 2.

## Tags

discounted cash flow, transversality, valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology
namespace MathFinLib.DCF.BoundedRatio

/-- A bound on the value relative to the payment bounds the discounted value
by a fixed fraction of the discounted total payoff. -/
theorem discounted_value_le_fraction_of_payoff {A c v x y : ℝ} (ha : 0 < A) (hx : 0 < x)
    (hy : 0 < y) (h : v ≤ A * c) :
    v / (x*y) ≤ A/(1+A) * ((c+v)/y/x) := by
  calc
    v / (x*y) ≤ (A*(c+v)/(1+A)) / (x*y) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hx hy).le
      apply (le_div_iff₀ (by linarith : 0 < 1 + A)).mpr
      linarith
    _ = _ := by
      have hd : 0 < 1+A := by linarith
      field_simp

variable {Ω : Type*} [m : MeasurableSpace Ω] {M : Measure Ω}
  [IsProbabilityMeasure M] {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ}
  {k : ℕ → ℝ} {A : ℝ} {t : ℕ}

section
variable (ha : 0 < A)
  (hc : ∀ i, Integrable (CF (i + 1)) M)
  (hv : ∀ i, Integrable (V i) M)
  (ht : Measurable[F t] (V t))
  (hn : ∀ i, 0 ≤ᵐ[M] V i)
  (hb : ∀ i, V (i + 1) ≤ᵐ[M] A • CF (i + 1))
  (hk : ∀ i, 0 < 1 + k i)
  (hp : ∀ i, (1 + k i) • V i =ᵐ[M] M[CF (i + 1) + V (i + 1) | F i])

include ha hc hv ht hn hb hk hp

/-- After n periods at most (A/(1+A))^n of the current value remains
in the discounted conditional expected future market value. -/
theorem geometric_bound (n : ℕ) :
    ∀ᵐ w ∂M, 0 ≤ (M[V (t + n) | F t]) w / discountDenom k t (t + n) ∧
      (M[V (t + n) | F t]) w / discountDenom k t (t + n) ≤
        (A/(1+A))^n * V t w := by
  have hd (j : ℕ) : 0 < discountDenom k t j :=
    by
      unfold discountDenom
      exact Finset.prod_pos fun i _ => hk i
  induction n with
  | zero =>
    rw [Nat.add_zero, condExp_of_stronglyMeasurable (F.le t)
      ht.stronglyMeasurable (hv t)]
    filter_upwards [hn t] with w hw
    simpa using (show 0 ≤ V t w from hw)
  | succ n ih =>
    let u := t+n
    have hu : t ≤ u := Nat.le_add_right t n
    have step := conditionedOnePeriod (k := k) hu (hp u) (hc u) (hv (u + 1)) (hk u).ne'
    have hm := condExp_mono (m := F t) (hv (u + 1)) ((hc u).const_mul A) (hb u)
    have hpos : 0 ≤ᵐ[M] M[V (u + 1) | F t] := condExp_nonneg (hn (u + 1))
    filter_upwards [ih, hm, condExp_smul A (CF (u+1)) (F t), step, hpos]
      with w hw hle he hs hnw
    change (M[V (u + 1) | F t]) w ≤ (M[A • CF (u + 1) | F t]) w at hle
    change (M[A • CF (u + 1) | F t]) w = A * (M[CF (u + 1) | F t]) w at he
    change (M[V u | F t]) w =
      ((M[CF (u + 1) | F t]) w + (M[V (u + 1) | F t]) w) / (1 + k u) at hs
    refine ⟨div_nonneg hnw (hd (u + 1)).le, ?_⟩
    change (M[V (u + 1) | F t]) w / discountDenom k t (u + 1) ≤
      (A/(1+A))^(n+1) * V t w
    rw [discountDenom_succ k hu]
    refine (discounted_value_le_fraction_of_payoff ha (hd u) (hk u)
      (hle.trans_eq he)).trans ?_
    rw [← hs, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hw.2 (by positivity)

/-- The price process is transversal under the measure used for the recursion. -/
theorem transversality :
    ∀ᵐ w ∂M, Tendsto (fun n =>
      (M[V (t+n) | F t]) w / discountDenom k t (t+n)) atTop (𝓝 0) := by
  have hall : ∀ᵐ w ∂M, ∀ n : ℕ,
      0 ≤ (M[V (t + n) | F t]) w / discountDenom k t (t + n) ∧
      (M[V (t + n) | F t]) w / discountDenom k t (t + n) ≤
        (A/(1+A))^n * V t w :=
    ae_all_iff.mpr fun n => geometric_bound ha hc hv ht hn hb hk hp n
  have hq : A / (1 + A) < 1 := (div_lt_one (by positivity : 0 < 1 + A)).mpr (by linarith)
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ A / (1 + A)) hq
  filter_upwards [hall] with w hw
  have hu : Tendsto (fun n : ℕ => (A/(1+A))^n * V t w) atTop (𝓝 0) := by
    simpa using hz.mul_const (V t w)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (hw n).1) (fun n => (hw n).2)

/-- The discounted sum represents the given value; no separate limit assumption. -/
theorem valuation :
    ∀ᵐ w ∂M, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      (M[CF s | F t]) w / discountDenom k t s) atTop (𝓝 (V t w)) :=
  (infinite_valuation_iff_conditional_transversality hc hv ht
    (fun i => (hk i).ne') hp).mpr (transversality ha hc hv ht hn hb hk hp)

end
end MathFinLib.DCF.BoundedRatio
