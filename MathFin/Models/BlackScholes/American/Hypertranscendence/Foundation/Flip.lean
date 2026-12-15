/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Definitions
public import Mathlib.Tactic.Ring

/-!
# Conjugating the new quadratic radical in the cut recurrence

Every polynomial expression evaluated at the two signs of a square root `z` with `z² ∈ K` has
the paired form `(A + B z, A - B z)` with `A` and `B` in the base field `K`. If `z ∉ K`, the
vanishing of the first value forces `A = B = 0`, so the second vanishes as well. Applied to the
cut recurrence at index `p + 1`, only the radical `u (p + 1)` at the current index needs to lie
outside `K`.

## Main results

* `flip_step`: if `a` satisfies `CutRecurrence v γ u a`, `K` contains `v`, `γ` and all
  coefficients of `a`, `p ≥ 1` and `u (p + 1) ∉ K`, then the recurrence at `p + 1` also holds
  with `-u (p + 1)` in place of `u (p + 1)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, exercise boundary, power series, recurrence, quadratic extension, MSC 12H05,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open PowerSeries

private def Paired (K : IntermediateField ℚ ℂ) (z x y : ℂ) : Prop :=
  ∃ A ∈ K, ∃ B ∈ K, x = A + B * z ∧ y = A - B * z

namespace Paired

variable {K : IntermediateField ℚ ℂ} {z x y x' y' : ℂ}

private theorem fixed (hx : x ∈ K) : Paired K z x x :=
  ⟨x, hx, 0, K.zero_mem, by simp, by simp⟩

private theorem root (K : IntermediateField ℚ ℂ) (z : ℂ) : Paired K z z (-z) :=
  ⟨0, K.zero_mem, 1, K.one_mem, by simp, by simp⟩

private theorem add (h : Paired K z x y) (h' : Paired K z x' y') :
    Paired K z (x+x') (y+y') := by
  obtain ⟨A, hA, B, hB, rfl, rfl⟩ := h
  obtain ⟨C, hC, D, hD, rfl, rfl⟩ := h'
  exact ⟨A+C, K.add_mem hA hC, B+D, K.add_mem hB hD, by ring, by ring⟩

private theorem sub (h : Paired K z x y) (h' : Paired K z x' y') :
    Paired K z (x-x') (y-y') := by
  obtain ⟨A, hA, B, hB, rfl, rfl⟩ := h
  obtain ⟨C, hC, D, hD, rfl, rfl⟩ := h'
  exact ⟨A-C, K.sub_mem hA hC, B-D, K.sub_mem hB hD, by ring, by ring⟩

private theorem mul (h : Paired K z x y) (h' : Paired K z x' y') (hz : z ^ 2 ∈ K) :
    Paired K z (x*x') (y*y') := by
  obtain ⟨A, hA, B, hB, rfl, rfl⟩ := h
  obtain ⟨C, hC, D, hD, rfl, rfl⟩ := h'
  refine ⟨A*C+B*D*z^2, K.add_mem (K.mul_mem hA hC) (K.mul_mem (K.mul_mem hB hD) hz),
    A*D+B*C, K.add_mem (K.mul_mem hA hD) (K.mul_mem hB hC), ?_, ?_⟩ <;> ring

private theorem pow (h : Paired K z x y) (n : ℕ) (hz : z ^ 2 ∈ K) :
    Paired K z (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using (fixed (z := z) K.one_mem)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h hz

private theorem sum {s : Finset ℕ} {f g : ℕ → ℂ} (h : ∀ m, Paired K z (f m) (g m)) :
    Paired K z (∑ m ∈ s, f m) (∑ m ∈ s, g m) := by
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (z := z) K.zero_mem)
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h n).add ih

private theorem vanish (h : Paired K z x y) (hfresh : z ∉ K) (hx : x = 0) : y = 0 := by
  obtain ⟨A, hA, B, hB, rfl, rfl⟩ := h
  by_cases hb : B = 0
  · simpa [hb] using hx
  · have he : z = -A / B := by
      apply (eq_div_iff hb).2
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hx)
    exact (hfresh (he.symm ▸ K.div_mem (K.neg_mem hA) hB)).elim

private theorem coeff_pair {v γ : ℂ} (hv : v ∈ K) (hg : γ ∈ K) (hz : z ^ 2 ∈ K)
    (m : ℕ) : Paired K z (recurrenceCoeff γ (-v + v*z) m) (recurrenceCoeff γ (-v + v*(-z)) m) := by
  have ha := (fixed (K.neg_mem hv)).add ((fixed hv).mul (root K z) hz)
  have hb := ha.add (fixed hg)
  have hc := hb.sub (fixed K.one_mem)
  unfold recurrenceCoeff weight
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hd := ((fixed hg).mul (hb.pow (m-1) hz) hz).sub
    ((fixed (K.sub_mem hg K.one_mem)).mul (hc.pow (m-1) hz) hz)
  exact (((fixed (K.neg_mem K.one_mem)).pow (m-1) hz).mul hd hz).mul
    (fixed (K.inv_mem (K.natCast_mem m.factorial))) hz

end Paired

private theorem pow_coeff_in_field {a : PowerSeries ℂ} (K : IntermediateField ℚ ℂ)
    (ha : ∀ n, coeff n a ∈ K) (m n : ℕ) : coeff n (a ^ m) ∈ K := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · exact K.one_mem
    · exact K.zero_mem
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    exact K.sum_mem (fun i _ => K.mul_mem (ih i.1) (ha i.2))

/-- If `K` contains `v`, `γ` and every coefficient of `a`, `p ≥ 1` and `u (p + 1) ∉ K`, the
coefficient identity at `p + 1` also holds with the opposite sign of the new radical. -/
theorem flip_step {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}
    (h : CutRecurrence v γ u a) (K : IntermediateField ℚ ℂ)
    (hv : v ∈ K) (hg : γ ∈ K) (ha : ∀ n, coeff n a ∈ K) (p : ℕ)
    (hp : 1 ≤ p) (hfresh : u (p+1) ∉ K) :
    coeff (p+1) a + ∑ m ∈ Finset.Icc 2 (p+1),
      recurrenceCoeff γ (-v + v * -u (p+1)) m * coeff (p+1) (a ^ m) = 0 := by
  have hz : u (p+1) ^ 2 ∈ K := by
    rw [h.root]
    exact K.sub_mem K.one_mem (K.natCast_mem _)
  refine Paired.vanish ?_ hfresh (h.step (p+1) (Nat.succ_le_succ hp))
  refine (Paired.fixed (ha _)).add (Paired.sum fun m => ?_)
  exact (Paired.coeff_pair hv hg hz m).mul (Paired.fixed (pow_coeff_in_field K ha m _)) hz

end MathFin.BlackScholes.AmericanPut.Hyper
