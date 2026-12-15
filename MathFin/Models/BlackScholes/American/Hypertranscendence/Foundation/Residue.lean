/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Definitions
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Power
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.PrimeWeight
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Factorial clearing at two adjacent indices

Fix a place `P : PrimePlace v γ u p`: a subring `S` of `ℂ` with a ring map to a field of
characteristic `p`. `P.Red z y` says that `z` lies in `S` and maps to `y`; the relation keeps
both the membership witness and the image. If the power series `a` satisfies the cut
recurrence, its coefficients below `p` lie in `S`, and for a prime `p ≥ 3` the number
`p! · coeff p a` reduces to `-1`. Clearing denominators with `p!` rather than `p` avoids
Wilson's theorem.

## Main definitions

* `PrimePlace.Red z y`: some `x ∈ S` has value `z` and image `y` in the residue field.

## Main results

* `PrimePlace.low_coeff`: under `CutRecurrence v γ u a`, `coeff j a ∈ S` for every `j < p`.
* `PrimePlace.red_fact_coeff`: under `CutRecurrence v γ u a`, for a prime `p ≥ 3`,
  `p! · coeff p a` reduces to `-1`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

power series, recurrence, reduction modulo a prime, residue field, factorial,
MSC 12H05, MSC 13A99, MSC 91G20
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open PowerSeries
variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}

namespace PrimePlace
variable (P : PrimePlace v γ u p)

/-- `z` reduces to `y` at the place `P`: some element `x` of `P.S` has value `z` and image
`y` in the residue field `P.F`. -/
def Red (z : ℂ) (y : P.F) : Prop := ∃ x : P.S, (x : ℂ) = z ∧ P.f x = y

variable {P} {z w : ℂ} {b c : P.F}
lemma Red.add (h : P.Red z b) (g : P.Red w c) : P.Red (z+w) (b+c) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x+y,rfl,map_add ..⟩

lemma Red.neg (h : P.Red z b) : P.Red (-z) (-b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨-x,rfl,map_neg ..⟩

lemma Red.mul (h : P.Red z b) (g : P.Red w c) : P.Red (z*w) (b*c) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x*y,rfl,map_mul ..⟩

lemma Red.mul_mem_zero (h : P.Red z 0) (hw : w ∈ P.S) : P.Red (z*w) 0 := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨x * ⟨w, hw⟩, rfl, by rw [map_mul, hx, zero_mul]⟩

lemma Red.false_of_one (h : P.Red 0 1) : False := by
  obtain ⟨x,hz,hx⟩ := h
  have hx0 : x = 0 := Subtype.ext hz
  simp [hx0] at hx

variable (P)
lemma red_zero : P.Red 0 0 := ⟨0,rfl,map_zero ..⟩

lemma red_p : P.Red p 0 := by
  refine ⟨p, by simp, ?_⟩
  rw [map_natCast, CharP.cast_eq_zero P.F p]

lemma red_succ : P.Red ((p:ℂ)+1) 1 := by
  simpa using (P.red_p.add (show P.Red 1 1 from ⟨1,rfl,map_one ..⟩))

lemma red_factorial (hp : 0 < p) : P.Red (p.factorial : ℂ) 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.factorial_succ, Nat.cast_mul]
  exact P.red_p.mul_mem_zero (natCast_mem P.S _)

lemma red_sum_zero (s : Finset ℕ) (f : ℕ → ℂ)
    (hs : ∀ i ∈ s, P.Red (f i) 0) : P.Red (∑ i ∈ s, f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact P.red_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [add_zero] using
      (hs i (Finset.mem_insert_self ..)).add (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

lemma inv_fact_mem {m : ℕ} (hm : m < p) : (m.factorial : ℂ)⁻¹ ∈ P.S := by
  induction m with
  | zero => simp
  | succ i ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    exact P.S.mul_mem (ih (by omega)) (P.hinv _ (by omega) hm)

lemma weight_mem {r : ℂ} (hr : r ∈ P.S) (m : ℕ) : weight γ r m ∈ P.S := by
  have h := P.S.add_mem hr P.hg
  have h1 := P.S.one_mem
  unfold weight
  exact P.S.mul_mem (P.S.pow_mem (P.S.neg_mem h1) _)
    (P.S.sub_mem (P.S.mul_mem P.hg (P.S.pow_mem h _))
    (P.S.mul_mem (P.S.sub_mem P.hg h1) (P.S.pow_mem (P.S.sub_mem h h1) _)))

lemma low_coeff (h : CutRecurrence v γ u a) (j : ℕ) (hj : j < p) :
    coeff j a ∈ P.S := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [h.zero]; exact P.S.zero_mem
    · rw [h.one]; exact P.S.one_mem
    rw [eq_neg_of_add_eq_zero_left (h.step (n+2) (by omega))]
    apply P.S.neg_mem
    apply P.S.sum_mem
    intro m hm
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
    rw [recurrenceCoeff, div_eq_mul_inv]
    refine P.S.mul_mem (P.S.mul_mem (P.weight_mem ?_ _) (P.inv_fact_mem (by omega)))
      (coeff_pow_mem _ h.zero hhi ?_)
    · exact P.S.add_mem (P.S.neg_mem P.hv) (P.S.mul_mem P.hv (P.hu _))
    · intro k hk
      exact ih k (by omega) (by omega)

lemma red_fact_coeff (h : CutRecurrence v γ u a) (hp : p.Prime) (hp3 : 3 ≤ p) :
    P.Red ((p.factorial : ℂ) * coeff p a) (-1) := by
  let r := -v + v * u p
  let T := fun m => (p.factorial : ℂ) * (recurrenceCoeff γ r m * coeff p (a ^ m))
  have lo : P.Red (∑ m ∈ Finset.Ico 2 p, T m) 0 := by
    apply P.red_sum_zero
    intro i hi
    obtain ⟨hi2,hip⟩ := Finset.mem_Ico.mp hi
    apply (P.red_factorial hp.pos).mul_mem_zero
    rw [recurrenceCoeff, div_eq_mul_inv]
    apply P.S.mul_mem
    · exact P.S.mul_mem (P.weight_mem (P.S.add_mem (P.S.neg_mem P.hv)
        (P.S.mul_mem P.hv (P.hu _))) i) (P.inv_fact_mem hip)
    exact coeff_pow_mem _ h.zero hip.le
      (fun j hj => P.low_coeff h _ (by omega))
  have top : P.Red (T p) 1 := by
    have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold T recurrenceCoeff
    rw [coeff_diag h.zero h.one, mul_one, mul_div_cancel₀ _ hfac]
    exact weight_residue P hp hp3
  have eq := congrArg (fun x : ℂ => (p.factorial : ℂ) * x) (h.step p (by omega))
  rw [mul_add, Finset.mul_sum, mul_zero, ← Finset.add_sum_erase _ _
    (Finset.mem_Icc.mpr ⟨(by omega : 2 ≤ p), le_rfl⟩)] at eq
  have hi : (Finset.Icc 2 p).erase p = Finset.Ico 2 p := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hi] at eq
  rw [eq_neg_of_add_eq_zero_left eq]
  simpa only [add_zero] using (top.add lo).neg

end PrimePlace
end MathFin.BlackScholes.AmericanPut.Hyper
