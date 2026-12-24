/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Transversality
public import Mathlib.Tactic

/-!
# Termwise valuation and transversality

T is a cutoff in an infinite model, not an end of life.
The same proof applies to WACC with V the levered market value,
CF the unlevered cash flows, k the WACC and r the tax-adjusted rate.

## Main results

* `discounted_market_value_eq_of_termwise`: equal values at each cutoff.
* `transversality_iff_of_termwise`: equivalence of the two limit conditions.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Chapter 1 (background for this extension).

## Tags

discounted cash flow, transversality, valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {k r : ℕ → ℝ} {t : ℕ}

/-- The two discounted conditional market values agree at every cutoff.
No sign, growth or limiting hypothesis enters this argument. -/
theorem discounted_market_value_eq_of_termwise
    (he : IsEquivProbMeasure P Q)
    (hcP : ∀ i, Integrable (CF (i + 1)) P)
    (hcQ : ∀ i, Integrable (CF (i + 1)) Q)
    (hvP : ∀ i, Integrable (V i) P) (hvQ : ∀ i, Integrable (V i) Q)
    (hv : Measurable[F t] (V t))
    (hk : ∀ i, 1 + k i ≠ 0) (hr : ∀ i, 1 + r i ≠ 0)
    (hp : ∀ i, (1 + k i) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i])
    (hq : ∀ i, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i])
    (hterm : ∀ s, t < s →
      (fun ω => (P[CF s | F t]) ω / discountDenom k t s) =ᵐ[Q]
      fun ω => (Q[CF s | F t]) ω / discountDenom r t s)
    {T : ℕ} (ht : t ≤ T) :
    (fun ω => (P[V T | F t]) ω / discountDenom k t T) =ᵐ[Q]
      fun ω => (Q[V T | F t]) ω / discountDenom r t T := by
  have p := valuationWithContinuation (T := T) (u := T) (t := t)
    (fun i _ => hcP i) (fun i _ => hvP i) hv
    (fun i _ => hk i) (fun i _ => hp i) ht le_rfl
  have q := valuationWithContinuation (T := T) (u := T) (t := t)
    (fun i _ => hcQ i) (fun i _ => hvQ i) hv
    (fun i _ => hr i) (fun i _ => hq i) ht le_rfl
  have hall : ∀ᵐ ω ∂Q, ∀ s : ℕ, t < s →
      (P[CF s | F t]) ω / discountDenom k t s =
      (Q[CF s | F t]) ω / discountDenom r t s := by
    refine ae_all_iff.mpr fun s => ?_
    by_cases h : t < s
    · filter_upwards [hterm s h] with ω hw
      exact fun _ => hw
    · exact ae_of_all Q fun _ hs => (h hs).elim
  filter_upwards [he.ac.ae_le p, q, hall] with ω pω qω hω
  have hs : (∑ s ∈ Finset.Ioc t T, (P[CF s | F t]) ω / discountDenom k t s) =
      ∑ s ∈ Finset.Ioc t T, (Q[CF s | F t]) ω / discountDenom r t s :=
    Finset.sum_congr rfl fun s h => hω s (Finset.mem_Ioc.mp h).1
  have hboth := pω.symm.trans qω
  rw [hs] at hboth
  exact add_left_cancel hboth

/-- Under termwise valuation equivalence either transversality condition
implies the other, for the same price and cash-flow processes. -/
theorem transversality_iff_of_termwise
    (he : IsEquivProbMeasure P Q)
    (hcP : ∀ i, Integrable (CF (i + 1)) P)
    (hcQ : ∀ i, Integrable (CF (i + 1)) Q)
    (hvP : ∀ i, Integrable (V i) P) (hvQ : ∀ i, Integrable (V i) Q)
    (hv : Measurable[F t] (V t))
    (hk : ∀ i, 1 + k i ≠ 0) (hr : ∀ i, 1 + r i ≠ 0)
    (hp : ∀ i, (1 + k i) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i])
    (hq : ∀ i, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i])
    (hterm : ∀ s, t < s →
      (fun ω => (P[CF s | F t]) ω / discountDenom k t s) =ᵐ[Q]
      fun ω => (Q[CF s | F t]) ω / discountDenom r t s)
    : (∀ᵐ ω ∂P, Tendsto (fun n =>
        (P[V (t + n) | F t]) ω / discountDenom k t (t + n)) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂Q, Tendsto (fun n =>
        (Q[V (t + n) | F t]) ω / discountDenom r t (t + n)) atTop (𝓝 0)) := by
  have hh : ∀ᵐ ω ∂Q,
      (fun n : ℕ => (P[V (t + n) | F t]) ω / discountDenom k t (t + n)) =
      (fun n : ℕ => (Q[V (t + n) | F t]) ω / discountDenom r t (t + n)) := by
    have h : ∀ᵐ ω ∂Q, ∀ n : ℕ,
        (P[V (t + n) | F t]) ω / discountDenom k t (t + n) =
        (Q[V (t + n) | F t]) ω / discountDenom r t (t + n) :=
      ae_all_iff.mpr fun n => discounted_market_value_eq_of_termwise
        he hcP hcQ hvP hvQ hv hk hr hp hq hterm (Nat.le_add_right t n)
    exact h.mono fun _ hw => funext hw
  constructor
  · intro h
    filter_upwards [he.ac.ae_le h, hh] with ω hw eq
    rw [← eq]
    exact hw
  · intro h
    apply he.ac'.ae_le
    filter_upwards [h, hh] with ω hw eq
    rw [eq]
    exact hw

end MathFinLib.DCF
