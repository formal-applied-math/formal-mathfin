/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.AlgebraJets
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Product

/-!
# Multiplication of represented functions

`Represents T ρ A f a` says that `f = 1` and `a = 1`, or that `f` has a rate density on a tail
whose modes come from `a`. This relation is closed under products. On densities multiplication is
convolution; the unit is handled separately because it has an atom at rate zero.

## Main results

* `Represents.product`: for `0 < ρ`, if `f` and `g` are represented by `a` and `b`, then `f * g`
  is represented by `a * b`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace representation, convolution, Fourier modes, product, hypertranscendence,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped Convolution

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open PowerSeries

variable {T ρ : ℝ} {A : ℂ}

/-- Multiplication is convolution on the nonconstant densities. The unit
is handled separately since it has an atom at rate zero. -/
theorem Represents.product (hρ : 0 < ρ)
    {f g : ℝ → ℂ} {a b : PowerSeries ℂ}
    (hf : Represents T ρ A f a) (hg : Represents T ρ A g b) :
    Represents T ρ A (f*g) (a*b) := by
  rcases hf with ⟨rfl,rfl⟩ | ⟨w,hw,ha,hwa⟩
  · simpa only [one_mul] using hg
  rcases hg with ⟨rfl,rfl⟩ | ⟨v,hv,hb,hvb⟩
  · rw [mul_one, mul_one]
    exact Or.inr ⟨w, hw, ha, hwa⟩
  refine Or.inr ⟨(w ⋆[ContinuousLinearMap.mul ℂ ℂ] v), Rep.conv hρ hw hv, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ha, zero_mul]
  · intro N
    have hm := Modes.product hρ hw.cont hv.cont hw.below hv.below ha hb (hwa N) (hvb N)
    exact ⟨fun n hn hnN => hm.peak n hn (Nat.le_succ_of_le hnN),
      fun n hn hnN => hm.away n hn (Nat.le_succ_of_le hnN)⟩

end MathFin.BlackScholes.AmericanPut.Hyper.Packet
