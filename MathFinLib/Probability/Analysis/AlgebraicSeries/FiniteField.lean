/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.EulerJet
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# Coefficient fields forced by an Euler differential equation

The formal part of the hypertranscendence argument. Let `a ∈ ℂ⟦w⟧` and let `Q` be a
polynomial of positive total degree in the Euler jets `(w d/dw)^i a`. If `Q` evaluated at the
jets has eventually zero coefficients, that is, it is a polynomial in `w`, then all
coefficients of `a` lie in `ℚ(S)` for a single finite set `S ⊆ ℂ`.

## Main results

* `partial_exists`: a polynomial of positive total degree has a nonzero partial derivative of
  smaller total degree.
* `eval_taylor`: if `d` divides each `y i - x i`, then `d` divides `P(y) - P(x)` and `d²`
  divides the first-order Taylor remainder.
* `eval_field`: there is a finite set `S` such that `P(x)` has coefficients in any subfield
  containing `S` and the coefficients of all `x i`.
* `coeff_linear_term`: if `u` vanishes below degree `b` and `w^n ∣ v`, then
  `coeff (b + n) (u v) = coeff b u · coeff n v`.
* `finite_coeff_field`: the main statement above.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, exercise boundary, Euler operator, algebraic differential equation, power series,
finitely generated field, MSC 12H05, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.AlgebraicSeries

open Filter

noncomputable section

variable {m : ℕ}

open MvPolynomial in
theorem partial_exists (Q : MvPolynomial (Fin m) ℂ) (h : Q.totalDegree ≠ 0) :
    ∃ i, pderiv i Q ≠ 0 ∧ (pderiv i Q).totalDegree < Q.totalDegree := by
  have hw : ∃ s ∈ Q.support, s ≠ 0 := by
    by_contra! hneg
    apply h
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro s hs
    rw [hneg s hs]
    simp
  obtain ⟨s, hs, hs0⟩ := hw
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
  refine ⟨i, ?_, ?_⟩
  · have hc : (pderiv i Q).coeff (s - Finsupp.single i 1) ≠ 0 := by
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)]
      exact mul_ne_zero (mem_support_iff.mp hs)
        (by rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    exact fun he => hc (by rw [he, AddMonoidAlgebra.coeff_zero]; rfl)
  · have hb : (pderiv i Q).totalDegree ≤ Q.totalDegree - 1 := by
      apply Finset.sup_le
      intro a ha
      have hcoeff := mem_support_iff.mp ha
      rw [coeff_pderiv] at hcoeff
      have hmem : a + Finsupp.single i 1 ∈ Q.support :=
        mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
      have hh : Finsupp.degree (a + Finsupp.single i 1) ≤ Q.totalDegree :=
        le_totalDegree hmem
      rw [map_add, Finsupp.degree_single] at hh
      change Finsupp.degree a ≤ Q.totalDegree - 1
      omega
    omega

open MvPolynomial in
/-- A nonconstant eventual coefficient relation has one with a nonzero evaluated partial. -/
theorem exists_nonsingular_eventual_relation (x : Fin m → PowerSeries ℂ)
    (Q : MvPolynomial (Fin m) ℂ) (hQ : Q.totalDegree ≠ 0)
    (he : ∀ᶠ n in atTop, PowerSeries.coeff n (aeval x Q) = 0) :
    ∃ P : MvPolynomial (Fin m) ℂ,
      (∀ᶠ n in atTop, PowerSeries.coeff n (aeval x P) = 0) ∧
      ∃ j, aeval x (pderiv j P) ≠ 0 := by
  obtain ⟨i, hP, hdeg⟩ := partial_exists Q hQ
  by_cases hi : aeval x (pderiv i Q) = 0
  · have hQ' : (pderiv i Q).totalDegree ≠ 0 := by
      intro h
      have hh := totalDegree_eq_zero_iff_eq_C.mp h
      conv_lhs at hi => rw [hh, aeval_C, PowerSeries.algebraMap_apply]
      have hz := congrArg PowerSeries.constantCoeff hi
      simp at hz
      exact hP (hh.trans (by rw [hz, map_zero]))
    exact exists_nonsingular_eventual_relation x (pderiv i Q) hQ' (by simp [hi])
  · exact ⟨Q, he, i, hi⟩
termination_by Q.totalDegree

open MvPolynomial in
theorem eval_taylor (x y : Fin m → PowerSeries ℂ) (d : PowerSeries ℂ)
    (hy : ∀ i, d ∣ y i - x i) (P : MvPolynomial (Fin m) ℂ) :
    d ∣ aeval y P - aeval x P ∧
    d * d ∣ aeval y P - aeval x P -
      ∑ i, aeval x (pderiv i P) * (y i - x i) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    constructor
    · convert dvd_add hp.1 hq.1 using 1
      ring
    · convert dvd_add hp.2 hq.2 using 1
      ring
  | mul_X P i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    constructor
    · convert dvd_add (dvd_mul_of_dvd_left hp.1 (y i))
        (dvd_mul_of_dvd_right (hy i) (aeval x P)) using 1
      ring
    · have hsum : (∑ j, aeval x (pderiv j (P * X i)) * (y j - x j)) =
          (∑ j, aeval x (pderiv j P) * (y j - x j)) * x i +
          aeval x P * (y i - x i) := by
        simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul,
          aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intros
          ring
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne
            simp [Ne.symm hne]
          · simp
      rw [hsum]
      convert dvd_add (dvd_mul_of_dvd_left hp.2 (x i)) (mul_dvd_mul hp.1 (hy i)) using 1
      ring

theorem eval_field (P : MvPolynomial (Fin m) ℂ) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ x : Fin m → PowerSeries ℂ, (∀ i n, PowerSeries.coeff n (x i) ∈ K) →
      ∀ n, PowerSeries.coeff n (MvPolynomial.aeval x P) ∈ K := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{c}, fun K hK _ _ n => ?_⟩
    rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    split
    · exact hK c (Finset.mem_singleton_self _)
    · exact K.zero_mem
  | add P Q hp hq =>
    obtain ⟨S, hS⟩ := hp
    obtain ⟨T, hT⟩ := hq
    refine ⟨S ∪ T, fun K hK x hx n => ?_⟩
    rw [map_add, map_add]
    exact K.add_mem (hS K (fun c hc => hK c (Finset.mem_union_left _ hc)) x hx n)
      (hT K (fun c hc => hK c (Finset.mem_union_right _ hc)) x hx n)
  | mul_X P i hp =>
    obtain ⟨S, hS⟩ := hp
    refine ⟨S, fun K hK x hx n => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
    exact K.sum_mem fun j _ => K.mul_mem (hS K hK x hx j.1) (hx i j.2)

theorem coeff_linear_term (u v : PowerSeries ℂ) {b n : ℕ}
    (hu : ∀ j < b, PowerSeries.coeff j u = 0)
    (hv : PowerSeries.X ^ n ∣ v) :
    PowerSeries.coeff (b + n) (u * v) = PowerSeries.coeff b u * PowerSeries.coeff n v := by
  obtain ⟨f, hf⟩ := PowerSeries.X_pow_dvd_iff.mpr hu
  obtain ⟨g, hg⟩ := hv
  rw [hf, hg, show (PowerSeries.X : PowerSeries ℂ) ^ b * f * (PowerSeries.X ^ n * g) =
     PowerSeries.X ^ (b+n) * (f*g) from by rw [pow_add]; ring]
  have h (k : ℕ) (w : PowerSeries ℂ) :
      PowerSeries.coeff k (PowerSeries.X ^ k * w) = PowerSeries.constantCoeff w := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using PowerSeries.coeff_X_pow_mul w k 0
  rw [h, h, h, map_mul]

/-- A polynomial `Q` of positive total degree whose evaluation at the Euler jets of `a` has
eventually zero coefficients forces every coefficient of `a` into `ℚ(S)` for one finite set `S`.
In the proof, `b` is the first order of a nonzero evaluated partial derivative; this shifts the
triangular recurrence by `b`. -/
theorem finite_coeff_field (Q : MvPolynomial (Fin m) ℂ) (a : PowerSeries ℂ)
    (hQ : Q.totalDegree ≠ 0)
    (h : ∀ᶠ n in Filter.atTop,
      PowerSeries.coeff n (MvPolynomial.aeval (eulerJet a) Q) = 0) :
    ∃ S : Finset ℂ, ∀ n,
      PowerSeries.coeff n a ∈ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  have eventually_nonzero (c : Fin m → ℂ) (hc : ∃ i, c i ≠ 0) :
      ∀ᶠ n : ℕ in atTop, (∑ i : Fin m, c i * (n : ℂ) ^ i.val) ≠ 0 := by
    let R : Polynomial ℂ := ∑ i : Fin m, Polynomial.monomial i.val (c i)
    have hR : R ≠ 0 := by
      obtain ⟨i, hi⟩ := hc
      have hcoeff : R.coeff i.val = c i := by
        unfold R
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          rw [Polynomial.coeff_monomial, Finsupp.single_apply,
            ite_eq_right (fun h => hne (Fin.ext h))]
        · simp
      exact fun h => hi (hcoeff.symm.trans (by rw [h, Polynomial.coeff_zero]))
    have fin : {n : ℕ | R.IsRoot (n : ℂ)}.Finite :=
      (Polynomial.finite_setOfPred_isRoot hR).preimage
        (Set.injOn_of_injective (Nat.cast_injective (R := ℂ)))
    obtain ⟨N, hN⟩ := fin.bddAbove
    refine eventually_atTop.mpr ⟨N+1, fun n hn he => ?_⟩
    have hroot : R.IsRoot (n : ℂ) := by
      change Polynomial.eval _ _ = 0
      rw [show R = _ from rfl, Polynomial.eval_finsetSum]
      simpa only [Polynomial.eval_monomial] using he
    exact absurd (hN (show n ∈ {j : ℕ | R.IsRoot (j : ℂ)} from hroot)) (by omega)
  have first_order (P : MvPolynomial (Fin m) ℂ)
      (x y : Fin m → PowerSeries ℂ) {b n : ℕ} (hn : b < n)
      (h : ∀ j < b, ∀ i, PowerSeries.coeff j (MvPolynomial.aeval x (P.pderiv i)) = 0)
      (hy : ∀ i, PowerSeries.X ^ n ∣ y i - x i) :
      PowerSeries.coeff (b+n) (MvPolynomial.aeval y P) -
        PowerSeries.coeff (b+n) (MvPolynomial.aeval x P) =
        ∑ i, PowerSeries.coeff b (MvPolynomial.aeval x (P.pderiv i)) *
          PowerSeries.coeff n (y i - x i) := by
    have hd := (eval_taylor x y _ hy P).2
    rw [← pow_add, PowerSeries.X_pow_dvd_iff] at hd
    have he := hd (b+n) (by omega)
    rw [map_sub, map_sub, map_sum, sub_eq_zero] at he
    rw [he]
    exact Finset.sum_congr rfl (fun i _ => coeff_linear_term _ _ (fun j hj => h j hj i) (hy i))
  classical
  let x : Fin m → PowerSeries ℂ := eulerJet a
  obtain ⟨P, hP, i, hi⟩ := exists_nonsingular_eventual_relation x Q hQ h
  let L : Fin m → PowerSeries ℂ := fun j => MvPolynomial.aeval x (P.pderiv j)
  have hw : ∃ b : ℕ, ∃ j, PowerSeries.coeff b (L j) ≠ 0 := by
    by_contra! hneg
    exact hi (PowerSeries.ext fun n => (hneg n i).trans (map_zero _).symm)
  let b := Nat.find hw
  let c : Fin m → ℂ := fun j => PowerSeries.coeff b (L j)
  have hb : ∀ l < b, ∀ j, PowerSeries.coeff l (L j) = 0 := by
    intro l hl j
    by_contra hlj
    exact Nat.find_min hw hl ⟨j, hlj⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_nonzero c (Nat.find_spec hw))
  obtain ⟨S, hS⟩ := eval_field P
  let N := b + N₁ + N₂ + 1
  let T := S ∪ Finset.univ.image c ∪ (Finset.range N).image (fun n => PowerSeries.coeff n a)
  let K := IntermediateField.adjoin ℚ (T : Set ℂ)
  have hK : ∀ z ∈ T, z ∈ K := fun _ hz => IntermediateField.subset_adjoin _ _ hz
  refine ⟨T, ?_⟩
  intro n
  change PowerSeries.coeff n a ∈ K
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N
    · exact hK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr hn)))
    have hbig : b < n ∧ N₁ ≤ b+n ∧ N₂ ≤ n := by unfold N at hn; omega
    let y : Fin m → PowerSeries ℂ := fun j =>
      PowerSeries.mk fun l => if l < n then PowerSeries.coeff l (x j) else 0
    have hy : ∀ j, PowerSeries.X ^ n ∣ y j - x j := by
      intro j
      rw [PowerSeries.X_pow_dvd_iff]
      intro l hl
      simp [y, hl]
    have hx (j : Fin m) (l : ℕ) :
        PowerSeries.coeff l (x j) = (l : ℂ) ^ j.val * PowerSeries.coeff l a :=
      PowerSeries.coeff_mk _ _
    have he := first_order P x y hbig.1 hb hy
    rw [hN₁ _ hbig.2.1, sub_zero] at he
    let R := ∑ j : Fin m, c j * (n : ℂ) ^ j.val
    have hlin : PowerSeries.coeff (b+n) (MvPolynomial.aeval y P) =
        -(R * PowerSeries.coeff n a) := by
      rw [he]
      unfold R
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_sub, hx]
      change c j * (PowerSeries.coeff n (y j) - _) = _
      simp [y, mul_assoc]
    have hyK : ∀ j l, PowerSeries.coeff l (y j) ∈ K := by
      intro j l
      rw [show y j = _ from rfl, PowerSeries.coeff_mk]
      split
      · next hl =>
          rw [hx]
          exact K.mul_mem (pow_mem (K.natCast_mem l) _) (ih l hl)
      · exact K.zero_mem
    have heK := hS K (fun _ hz => hK _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hz))) y hyK (b+n)
    rw [hlin, neg_mem_iff] at heK
    have hRK : R ∈ K := K.sum_mem (fun j _ => K.mul_mem
      (hK _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ j))))) (pow_mem (K.natCast_mem n) _))
    have hne : R ≠ 0 := hN₂ n hbig.2.2
    simpa only [mul_div_cancel_left₀ _ hne] using K.div_mem heK hRK

end

end MathFinLib.AlgebraicSeries
