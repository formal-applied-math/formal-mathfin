/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Flip
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Odd

/-!
# The odd part of the cut recurrence

Let `a` satisfy `CutRecurrence v γ u a`, let `K` be a subfield of `ℂ` containing `v`, `γ` and
every coefficient of `a`, and suppose the new radical `u (p + 1)` is not in `K`. The recurrence
at `n = p + 1` also holds with `-u (p + 1)` in place of `u (p + 1)` (`flip_step`). Subtracting
the two identities cancels `coeff (p + 1) a`, and dividing by `2 v u (p + 1)` leaves a relation
among the `coeff (p + 1) (a ^ m)`, `m ≥ 2`, which involve only earlier coefficients of `a`.

## Main results

* `divided_step`: under these hypotheses and `p ≥ 1`,
  `∑_{m=2}^{p+1} oddWeight γ v (u (p + 1)) m / m! * coeff (p + 1) (a ^ m) = 0`
  (equation (H2) of the paper, before reduction modulo `p`).

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, exercise boundary, power series, recurrence, field extension, MSC 12H05,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open PowerSeries

/-- Equation (H2), before the reduction in characteristic `p`: if `K` contains `v`, `γ` and all
coefficients of `a`, `p ≥ 1` and `u (p + 1) ∉ K`, the odd part of the recurrence at `p + 1`
vanishes. -/
theorem divided_step {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}
    (h : CutRecurrence v γ u a) (K : IntermediateField ℚ ℂ)
    (hv : v ∈ K) (hg : γ ∈ K) (ha : ∀ n, coeff n a ∈ K) (p : ℕ)
    (hp : 1 ≤ p) (hfresh : u (p+1) ∉ K) :
    (∑ m ∈ Finset.Icc 2 (p+1),
      oddWeight γ v (u (p+1)) m / (m.factorial : ℂ) * coeff (p+1) (a ^ m)) = 0 := by
  have hpos := h.step (p+1) (Nat.succ_le_succ hp)
  have hneg := flip_step h K hv hg ha p hp hfresh
  have hsub := sub_eq_zero.mpr (add_left_cancel (hpos.trans hneg.symm))
  rw [← Finset.sum_sub_distrib] at hsub
  have hd := congrArg (fun x : ℂ => x / (2*v*u (p+1))) hsub
  rw [zero_div, div_eq_mul_inv, Finset.sum_mul] at hd
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) hd
  unfold oddWeight recurrenceCoeff
  simp only [div_eq_mul_inv]
  ring

end MathFin.BlackScholes.AmericanPut.Hyper
