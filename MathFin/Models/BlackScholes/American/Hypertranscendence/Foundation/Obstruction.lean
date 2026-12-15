/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Adjacent
public import MathFin.Probability.Analysis.AlgebraicSeries.Fresh
public import MathFin.Probability.Analysis.AlgebraicSeries.Reduction
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Place
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.FiniteField
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Existence

/-!
# The normalized formal cut series escapes every finitely generated field

Let `a` satisfy the cut recurrence `CutRecurrence v γ u a`. No parameter is specialized: take a
large prime that avoids the units in question and for which the radical at the next index is
new. Reduction modulo that prime and a sign comparison give contradictory residues.

## Main results

* `CutRecurrence.escapes`: for each finite `S ⊆ ℂ`, some coefficient of `a` is not in
  `ℚ(S)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

power series, recurrence, field extension, reduction modulo a prime, hypertranscendence,
MSC 12H05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open PowerSeries Filter

variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}

theorem CutRecurrence.escapes (h : CutRecurrence v γ u a) (S : Finset ℂ) :
    ∃ j, coeff j a ∉ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  classical
  by_contra! ha
  let T := insert v (insert γ S)
  let K := IntermediateField.adjoin ℚ (T : Set ℂ)
  have hincl : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ K := by
    apply IntermediateField.adjoin.mono
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hv : v ∈ K := IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self ..)
  have hg : γ ∈ K := IntermediateField.subset_adjoin _ _
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  obtain ⟨N,hN⟩ := eventually_fresh_neg_prime T
  obtain ⟨M,hM⟩ := eventually_not_isUnit v γ u h.root
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (N+M+3)
  obtain ⟨P⟩ := exists_primePlace v γ u h.root h.rv h.rg p hp (hM p hp (by omega))
  exact P.adjacent_contradiction h hp (by omega) K hv hg (fun n => hincl (ha n))
    (hN p hp (by omega) _ (by rw [h.root, Nat.cast_succ]; ring))

end MathFin.BlackScholes.AmericanPut.Hyper
