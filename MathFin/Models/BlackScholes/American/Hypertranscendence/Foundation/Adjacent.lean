/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Residue
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Divided

/-!
# The prime and the next index

Let `a` be a power series whose coefficients satisfy the cut recurrence `CutRecurrence v γ u a`,
and let `p ≥ 3` be prime. In the recurrence at index `p + 1`, multiplied by `(p + 1)!`, every
term reduces to `0` at a place over `p` except the term `m = 2`, which reduces to `1`. Since
the right-hand side is zero, `u (p + 1)` cannot lie outside a subfield of `ℂ` that contains
`v`, `γ` and the coefficients of `a`.

## Main definitions

* `PrimePlace.adjTerm`: the `m`-th term of the recurrence at index `p + 1`, multiplied by
  `(p + 1)!`.

## Main results

* `PrimePlace.adjacent_contradiction`: if `v`, `γ` and all coefficients of `a` lie in an
  intermediate field `K` of `ℂ / ℚ`, then `u (p + 1) ∈ K`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

hypertranscendence, power series, recurrence, prime reduction, field of coefficients,
MSC 12H05, MSC 35R35
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open PowerSeries
variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}

namespace PrimePlace
variable (P : PrimePlace v γ u p)

/-- The `m`-th term of the cut recurrence at index `p + 1`, with `z` in place of `u (p + 1)`,
multiplied by `(p + 1)!`. -/
noncomputable def adjTerm (a : PowerSeries ℂ) (v γ z : ℂ) (p m : ℕ) : ℂ :=
  ((p+1).factorial : ℂ) *
    (oddWeight γ v z m / (m.factorial : ℂ) * coeff (p+1) (a ^ m))

lemma red_large_factorial (hp : 0 < p) : P.Red ((p+1).factorial : ℂ) 0 := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simpa only [mul_zero] using P.red_succ.mul (P.red_factorial hp)

lemma adj_top (h : CutRecurrence v γ u a) (hp : p.Prime) :
    P.Red (adjTerm a v γ (u (p+1)) p (p+1)) 0 := by
  have hfac : ((p+1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [adjTerm, coeff_diag h.zero h.one, mul_one, mul_div_cancel₀ _ hfac]
  exact ⟨_, rfl, oddWeight_top P hp h.pos (by rw [h.root, Nat.cast_succ]; ring)⟩

lemma adj_penultimate (h : CutRecurrence v γ u a) (hp3 : 3 ≤ p) :
    P.Red (adjTerm a v γ (u (p+1)) p p) 0 := by
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have he : adjTerm a v γ (u (p+1)) p p =
      (p:ℂ) * (((p:ℂ)+1) * oddWeight γ v (u (p+1)) p * coeff 2 a) := by
    rw [adjTerm, coeff_next h.zero h.one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [he]
  exact P.red_p.mul_mem_zero (P.S.mul_mem (P.S.mul_mem (P.S.add_mem
    (natCast_mem _ _) P.S.one_mem) (oddWeight_mem P.S P.hg P.hv (P.hu _) _))
    (P.low_coeff h 2 (by omega)))

lemma adj_two (h : CutRecurrence v γ u a) (hp : p.Prime) (hp3 : 3 ≤ p) :
    P.Red (adjTerm a v γ (u (p+1)) p 2) 1 := by
  have hu : u (p+1) ≠ 0 := by
    intro he
    have hz := h.root (p+1)
    rw [he, zero_pow (by decide : 2 ≠ 0), Nat.cast_succ] at hz
    have z : (p:ℂ) = 0 := by linear_combination hz
    exact hp.ne_zero (Nat.cast_eq_zero.mp z)
  let t := coeff (p+1) (a^2) - 2 * coeff p a
  have ht : t ∈ P.S := coeff_sq_sub_mem P.S h.zero h.one hp3 (P.low_coeff h)
  have h2 : (2:ℂ)⁻¹ ∈ P.S := by
    simpa using P.hinv 2 (by decide) (by omega)
  have he : adjTerm a v γ (u (p+1)) p 2 =
      -(((p:ℂ)+1) * ((p.factorial:ℂ) * coeff p a)) +
        ((p+1).factorial:ℂ) * (-((2:ℂ)⁻¹ * t)) := by
    rw [adjTerm, oddWeight_two hu h.pos, Nat.factorial_succ p]
    dsimp only [t]
    norm_num [Nat.factorial]
    ring
  rw [he]
  have x := (P.red_succ.mul (P.red_fact_coeff h hp hp3)).neg
  have y := (P.red_large_factorial hp.pos).mul_mem_zero (P.S.neg_mem (P.S.mul_mem h2 ht))
  simpa only [one_mul, neg_neg, add_zero] using x.add y

lemma adj_other (h : CutRecurrence v γ u a) (hp : p.Prime) (hp3 : 3 ≤ p)
    (m : ℕ) (hm : m ∈ (Finset.Icc 2 (p+1)).erase 2) :
    P.Red (adjTerm a v γ (u (p+1)) p m) 0 := by
  obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hm
  obtain ⟨h2,hmax⟩ := Finset.mem_Icc.mp hi
  by_cases hlast : m = p+1
  · subst m; exact P.adj_top h hp
  by_cases hpen : m = p
  · subst m; exact P.adj_penultimate h hp3
  apply (P.red_large_factorial hp.pos).mul_mem_zero
  rw [div_eq_mul_inv]
  exact P.S.mul_mem (P.S.mul_mem (oddWeight_mem P.S P.hg P.hv (P.hu _) _)
    (P.inv_fact_mem (by omega))) (coeff_pow_mem P.S h.zero hmax
    (fun j hj => P.low_coeff h j (by omega)))

include P in
theorem adjacent_contradiction (h : CutRecurrence v γ u a) (hp : p.Prime) (hp3 : 3 ≤ p)
    (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (ha : ∀ n, coeff n a ∈ K) (hfresh : u (p+1) ∉ K) : False := by
  have he := congrArg (fun x : ℂ => ((p+1).factorial:ℂ) * x)
    (divided_step h K hv hg ha p (by omega) hfresh)
  have hi : 2 ∈ Finset.Icc 2 (p+1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.mul_sum, mul_zero, ← Finset.add_sum_erase _ _ hi] at he
  have hr := (P.adj_two h hp hp3).add (P.red_sum_zero _
    (adjTerm a v γ (u (p+1)) p) (P.adj_other h hp hp3))
  unfold adjTerm at hr
  rw [he, add_zero] at hr
  exact hr.false_of_one
end PrimePlace
end MathFin.BlackScholes.AmericanPut.Hyper
