/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Pricing.Value
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF

/-!
# Yield curve bootstrapping

Standard practitioner method to extract zero-coupon bond (ZCB) prices from a
sequence of coupon-bond prices at successive maturities.

Given a coupon bond paying coupon `c i` at time `T_i` for `i ∈ sprev` (the
earlier maturities) plus `c_last + F` at the new (longest) maturity `T_n`,
with observed price `P`, the new ZCB price `B_last` satisfies:

  `P = (∑_{i ∈ sprev} c i · B i) + (c_last + F) · B_last`,

so

  `B_last = (P − ∑_{i ∈ sprev} c i · B i) / (c_last + F)`,

provided `c_last + F ≠ 0`.

Applied recursively, starting from a single-period bond (where `sprev = ∅` and
`B_last = P / (c_last + F)`), this identity is how the discount curve is bootstrapped
from coupon-bond market data. For a strip of annual par bonds the recursion is closed-form
(`parBootstrap`): it reprices every bond and is the only curve that does, and a repeated coupon
makes the next factor the previous one over `1 + c` (`parBootstrap_succ_of_coupon_eq`). The
search-based recursion over general instruments is `boot` of
`Models/Rates/Bootstrapping.lean`, where
`swapBootstrap_recovers_couponBondFactor` shows that bisection on a zero-value swap
recovers the factor named by `bootstrap_solve`.

## Main definitions

* `couponBondPricingEq`: the proposition `P = (∑ i ∈ sprev, c i * B i) + (c_last + F) * B_last`,
  the price of a coupon bond with previously known maturities `sprev` and one new maturity.
* `parAnnuity`, `parBootstrap`: for annual par bonds with coupons `c n` maturing in year `n + 1`,
  the sum of the solved factors and the factor to year `n + 1` solved from the bond maturing then.
* `parBondPricingEq`: the bond with index `n` is priced at par on a curve `B`.
* `stripDiscount`: the discount factors solving a triangular strip of bond equations.

## Main results

* `bootstrap_solve`: from the pricing equation, recovers `B_last` as a
  closed-form ratio.
* `bootstrap_consistency`: the bootstrapped price, plugged back into the pricing
  equation, recovers the bond price.
* `parBootstrap_reprices`, `parBootstrap_unique`: the bootstrapped curve prices every par bond
  of the strip at par, and a curve that does so is that curve.
* `parBootstrap_succ_of_coupon_eq`: a coupon repeated in the next year gives
  `B (n + 1) = B n / (1 + c n)`.
* `eq_stripDiscount_iff`: a triangular strip of bond equations has exactly one solution.
* `existsUnique_discount_of_couponBonds`: for bonds maturing at the dates `1, …, n`, with
  `c k + F k ≠ 0`, exactly one vector of discount factors reprices any quoted prices.
* `value_fixedFlows_succ_eq_iff`, `value_fixedFlows_strip_iff`: in a discount model, bond values
  fix the zero curve at the payment dates.

## References

* [Fabozzi, *Fixed Income Mathematics*][FabozziFIM], Ch 9
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], Ch 4.6

## Tags

bootstrapping, zero-coupon bond, coupon bond, discount curve, yield curve construction, JEL E43,
MSC 91G30
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

/-- Coupon-bond pricing equation expressed in terms of previously-known ZCB
prices `B : ι → ℝ` and the new ZCB `B_last`. -/
def couponBondPricingEq {ι : Type*} (sprev : Finset ι) (c B : ι → ℝ)
    (P c_last F B_last : ℝ) : Prop :=
  P = (∑ i ∈ sprev, c i * B i) + (c_last + F) * B_last

/-- **Bootstrap solve identity**: from the coupon-bond pricing equation, the
new ZCB price `B_last` is recovered as a closed-form ratio. -/
lemma bootstrap_solve {ι : Type*} (sprev : Finset ι) (c B : ι → ℝ)
    (P c_last F B_last : ℝ) (h : c_last + F ≠ 0)
    (hP : couponBondPricingEq sprev c B P c_last F B_last) :
    B_last = (P - ∑ i ∈ sprev, c i * B i) / (c_last + F) := by
  unfold couponBondPricingEq at hP
  field_simp
  linarith

/-- **Recursive consistency**: the bootstrapped ZCB price, plugged back into
the pricing equation, recovers the original bond price. -/
lemma bootstrap_consistency {ι : Type*} (sprev : Finset ι) (c B : ι → ℝ)
    (P c_last F : ℝ) (h : c_last + F ≠ 0) :
    couponBondPricingEq sprev c B P c_last F
      ((P - ∑ i ∈ sprev, c i * B i) / (c_last + F)) := by
  unfold couponBondPricingEq
  field_simp
  ring

/-- The discount factors solving a triangular strip: bond `n` pays `a n i` at date `i ≤ n` and is
priced at `p n`. Each factor is solved from the earlier ones. -/
noncomputable def stripDiscount (a : ℕ → ℕ → ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (p n - ∑ i : Fin n, a n i * stripDiscount a p i) / a n n
termination_by n
decreasing_by exact i.isLt

theorem stripDiscount_eq (a : ℕ → ℕ → ℝ) (p : ℕ → ℝ) (n : ℕ) :
    stripDiscount a p n = (p n - ∑ i ∈ Finset.range n, a n i * stripDiscount a p i) / a n n := by
  conv_lhs => rw [stripDiscount]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ a n i * stripDiscount a p i)]

/-- With nonzero final payments, the strip equations have exactly one solution. -/
theorem eq_stripDiscount_iff {a : ℕ → ℕ → ℝ} {p : ℕ → ℝ} (ha : ∀ n, a n n ≠ 0) (B : ℕ → ℝ) :
    (∀ n, ∑ i ∈ Finset.range (n + 1), a n i * B i = p n) ↔ B = stripDiscount a p := by
  have step (B : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), a n i * B i = p n ↔
      B n = (p n - ∑ i ∈ Finset.range n, a n i * B i) / a n n := by
    rw [Finset.sum_range_succ, eq_div_iff (ha n)]
    constructor <;> intro h <;> linarith
  refine ⟨fun h ↦ funext fun n ↦ ?_, ?_⟩
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [(step B n).1 (h n), stripDiscount_eq,
        Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi)]]
  · rintro rfl n
    exact (step _ n).2 (stripDiscount_eq a p n)

/-- **Bootstrapping**: take bonds maturing at the dates `1, …, n`, where the bond `k` pays the
coupon `c k` at every date up to `k` and the face value `F k` at `k`, with `c k + F k ≠ 0`. For any
quoted prices `P` there is exactly one vector of discount factors `B` that reprices all of them,
`P k = c k · ∑_{j ≤ k} B j + F k · B k`. Nothing is claimed about the sign of `B`. -/
theorem existsUnique_discount_of_couponBonds {n : ℕ} (c F P : Fin n → ℝ)
    (h : ∀ k, c k + F k ≠ 0) :
    ∃! B : Fin n → ℝ, ∀ k, P k = c k * ∑ j ∈ Finset.Iic k, B j + F k * B k := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun B k ↦ c k * ∑ j ∈ Finset.Iic k, B j + F k * B k
      map_add' := fun x y ↦ by
        funext k
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun a x ↦ by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro B hB
    funext k
    induction k using WellFoundedLT.induction with
    | _ k ih =>
      have h0 : c k * ∑ j ∈ Finset.Iic k, B j + F k * B k = 0 := congrFun hB k
      have hsum : ∑ j ∈ Finset.Iic k, B j = B k :=
        Finset.sum_eq_single_of_mem k (Finset.mem_Iic.2 le_rfl) fun j hj hjk ↦
          ih j (lt_of_le_of_ne (Finset.mem_Iic.1 hj) hjk)
      rw [hsum, ← add_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left (h k)
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hinj P
  exact ⟨B, fun k ↦ (congrFun hB k).symm, fun B' hB' ↦
    hinj ((funext fun k ↦ (hB' k).symm).trans hB.symm)⟩

/-- One bootstrap step in any discount model: the value of a bond with flows `a` at the dates `t`
fixes the last zero-curve point from the earlier ones. -/
theorem value_fixedFlows_succ_eq_iff {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {D : ℝ≥0 → Ω → ℝ} (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (a : ℕ → ℝ) {n : ℕ} (ha : a n ≠ 0)
    (hD : ∀ i < n + 1, Integrable (D (t i)) Q) (price : ℝ) :
    (fixedFlows t a (n + 1) : Contract ι).value Q D X = price ↔
      zeroCurve Q D (t n)
        = (price - ∑ i ∈ Finset.range n, zeroCurve Q D (t i) * a i) / a n := by
  rw [value_fixedFlows X t a (n + 1) hD, Finset.sum_range_succ, eq_div_iff ha]
  constructor <;> intro h <;> linarith

/-- A triangular strip of bond values determines the zero curve at the payment dates. -/
theorem value_fixedFlows_strip_iff {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {D : ℝ≥0 → Ω → ℝ} (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (a : ℕ → ℕ → ℝ) (p : ℕ → ℝ)
    (ha : ∀ n, a n n ≠ 0) (hD : ∀ i, Integrable (D (t i)) Q) :
    (∀ n, (fixedFlows t (a n) (n + 1) : Contract ι).value Q D X = p n) ↔
      (fun i ↦ zeroCurve Q D (t i)) = stripDiscount a p := by
  have h (n : ℕ) : (fixedFlows t (a n) (n + 1) : Contract ι).value Q D X
      = ∑ i ∈ Finset.range (n + 1), a n i * zeroCurve Q D (t i) := by
    rw [value_fixedFlows X t (a n) (n + 1) fun i _ ↦ hD i]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp only [h]
  exact eq_stripDiscount_iff ha (fun i ↦ zeroCurve Q D (t i))

/-- The sum of the discount factors to years `1, …, n` of the par strip with coupons `c`, built
with the curve: each step adds the factor the next bond solves for. -/
noncomputable def parAnnuity (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => parAnnuity c n + (1 - c n * parAnnuity c n) / (1 + c n)

/-- **The bootstrapped discount factor** to year `n + 1` of the par strip with coupons `c`: the
bond maturing then, paying `c n` each year and `1 + c n` at the end, is priced at par on the
factors already solved. -/
noncomputable def parBootstrap (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - c n * parAnnuity c n) / (1 + c n)

/-- The bond with index `n` of the par strip with coupons `c`, on the curve `B`, is priced at par:
`1` equals its coupons discounted to years `1, …, n` plus its final payment `1 + c n` discounted
to year `n + 1` (`couponBondPricingEq`). -/
def parBondPricingEq (c B : ℕ → ℝ) (n : ℕ) : Prop :=
  couponBondPricingEq (Finset.range n) (fun _ ↦ c n) B 1 (c n) 1 (B n)

/-- The recursion for `parAnnuity` sums the bootstrapped discount factors. -/
theorem parAnnuity_eq_sum (c : ℕ → ℝ) (n : ℕ) :
    parAnnuity c n = ∑ k ∈ Finset.range n, parBootstrap c k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parAnnuity, Finset.sum_range_succ, ← ih, parBootstrap]

/-- **The bootstrapped curve reprices every bond of the par strip** (`bootstrap_consistency`):
the bond of maturity `n` needs only its own denominator `1 + c n ≠ 0`. -/
theorem parBootstrap_reprices (c : ℕ → ℝ) (n : ℕ) (hc : 1 + c n ≠ 0) :
    parBondPricingEq c (parBootstrap c) n := by
  have h := bootstrap_consistency (Finset.range n) (fun _ ↦ c n) (parBootstrap c) 1 (c n) 1
    (by rw [add_comm]; exact hc)
  rwa [← Finset.mul_sum, ← parAnnuity_eq_sum, add_comm (c n) 1, ← parBootstrap] at h

/-- **The bootstrapped curve is the only one that reprices the par strip.** A curve on which every
bond is priced at par is the bootstrapped one. The pricing equations form a triangular strip, which
has one solution (`eq_stripDiscount_iff`). -/
theorem parBootstrap_unique (c : ℕ → ℝ) (hc : ∀ n, 1 + c n ≠ 0) {B : ℕ → ℝ}
    (hB : ∀ n, parBondPricingEq c B n) (n : ℕ) : B n = parBootstrap c n := by
  have h (C : ℕ → ℝ) (n : ℕ) :
      ∑ i ∈ Finset.range (n + 1), (c n + if i = n then (1 : ℝ) else 0) * C i = 1 ↔
        parBondPricingEq c C n := by
    have e : ∑ i ∈ Finset.range n, (c n + if i = n then (1 : ℝ) else 0) * C i
        = ∑ i ∈ Finset.range n, c n * C i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [if_neg (Finset.mem_range.1 hi).ne, add_zero]
    unfold parBondPricingEq couponBondPricingEq
    rw [Finset.sum_range_succ, e, if_pos rfl, eq_comm]
  have ha : ∀ n, c n + (if n = n then (1 : ℝ) else 0) ≠ 0 := fun n ↦ by
    rw [if_pos rfl, add_comm]
    exact hc n
  have hu (C : ℕ → ℝ) (hC : ∀ n, parBondPricingEq c C n) :
      C = stripDiscount (fun n i ↦ c n + if i = n then 1 else 0) (fun _ ↦ 1) :=
    (eq_stripDiscount_iff (a := fun n i ↦ c n + if i = n then (1 : ℝ) else 0)
      (p := fun _ ↦ 1) ha C).1 fun n ↦ (h C n).2 (hC n)
  exact congrFun ((hu B hB).trans
    (hu _ fun k ↦ parBootstrap_reprices c k (hc k)).symm) n

/-- **A repeated coupon makes the curve geometric**: if the bond maturing in year `n + 2` pays the
coupon of the one maturing in year `n + 1`, the factor to year `n + 2` is the factor to year
`n + 1` over `1 + c n`. -/
theorem parBootstrap_succ_of_coupon_eq (c : ℕ → ℝ) {n : ℕ} (hn : 1 + c n ≠ 0)
    (h : c (n + 1) = c n) : parBootstrap c (n + 1) = parBootstrap c n / (1 + c n) := by
  rw [parBootstrap, parBootstrap, parAnnuity, h]
  field_simp
  ring

end MathFinLib
