/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.Definitions
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Prime.Basic

/-!
# The weight at index p

For a prime `p ≥ 3` and a place `P : PrimePlace v γ u p`, the reduction sends the shifted radical
`-v + v * u p` to zero. The weight `weight γ (-v + v * u p) p` then reduces to a difference of
consecutive `(p - 1)`-th powers, which equals one by the Frobenius identity in characteristic `p`.

## Main results

* `weight_residue`: the weight at index `p` lies in the ring of the place and has residue `1`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

place, residue, Frobenius, characteristic p, MSC 12H05
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

variable {γ v : ℂ} {u : ℕ → ℂ} {p : ℕ}

/-- For a prime `p ≥ 3` and a place `P` over `p`, the weight `weight γ (-v + v * u p) p` lies in
`P.S` and its image under `P.f` is `1`. -/
theorem weight_residue (P : PrimePlace v γ u p) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ x : P.S, (x : ℂ) = weight γ (-v + v * u p) p ∧ P.f x = 1 := by
  let g : P.S := ⟨γ, P.hg⟩
  let w : P.S := ⟨v, P.hv⟩
  let t : P.S := ⟨u p, P.hu p⟩
  let r := -w + w * t
  refine ⟨(-1) ^ (p-1) * (g * (r + g) ^ (p-1) - (g-1) * (r + g - 1) ^ (p-1)), rfl, ?_⟩
  have hr : P.f r = 0 := by
    rw [show r = -w + w * t from rfl, map_add, map_neg, map_mul,
      show P.f t = 1 from P.hroot, mul_one, neg_add_cancel]
  have he : Even (p-1) := Nat.Odd.sub_odd (hp.odd_iff.mpr hp3) odd_one
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [map_mul, map_sub, map_pow, map_one, map_add, hr,
    zero_add, he.neg_one_pow, one_mul, mul_pow_sub_one hp.ne_zero]
  rw [sub_pow_char, one_pow, sub_sub_cancel]

end MathFinLib.BlackScholes.AmericanPut.Hyper
