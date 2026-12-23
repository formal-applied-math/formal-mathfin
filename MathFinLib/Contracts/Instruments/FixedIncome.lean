/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Core

/-!
# Schedules of payments, as contracts

A schedule of payments is a contract: `payFlows t a n` pays the payoff `a i` at `t i` for each
`i < n`, and along a scenario it is worth `∑ D(tᵢ) · aᵢ` (`pathPV_payFlows`); `fixedFlows t c n`
is the case of constant payoffs, `c i` at `t i`, worth `∑ D(tᵢ) cᵢ` (`pathPV_fixedFlows`). These
are the legs of bonds, annuities, swaps and credit default swaps. The simplest of them is the
zero-coupon bond `zeroCouponBond T`, one unit at `T`, worth the discount factor `D(T)`. Nothing
here assumes a model or a pricing measure: the value of a schedule in every model is
`value_fixedFlows_deterministic`
(`Pricing/Value.lean`), and the bonds and swaps of a deterministic curve are in
`Models/Rates/DeterministicCurve.lean`.

## Main definitions

* `zeroCouponBond` — one unit paid at a maturity.
* `payFlows` — a schedule of payments; `fixedFlows` — the schedule of fixed cash flows.

## Main results

* `pathPV_zeroCouponBond`, `pathPV_payFlows`, `pathPV_fixedFlows` — what a bond and a schedule
  pay along a scenario.
* `cashflows_payFlows`, `payFlows_fixedDated` — the cash flow list of a schedule, and that it
  pays at fixed dates.

## Source

The layered separation of contract semantics from pricing semantics, and the
framing "the contract is not the model", are due to Paul Bilokon,
*The Contract Is Not the Model: Proof-Carrying Exotic Derivatives and the
Economics of Model Risk* (working paper, 9 August 2026; Mathematical
Finance, Imperial College London), with code at
<https://github.com/thalesians/lean_contracts> (Apache-2.0). That paper in
turn builds on the compositional contract-DSL of
Peyton Jones, Eber and Seward (2000) and the certified-contract work of Bahr,
Berthold and Elsman (2015) and Annenkov (2018).

No code is copied from `lean_contracts`; every definition and proof here is
written for this library. See `docs/specs/2026-08-16-contracts-tower-design.md`
§6 for the full credit line.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 7

## Tags

schedule of payments, fixed cash flows, coupon, annuity, payoff language, MSC 91G30, JEL G12
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- The **zero-coupon bond** maturing at `T`: pays `1` at `T`. The conditional bond price
`Contracts.bondPrice` is its market price at an intermediate date
(`Contracts.bondPrice_deflator_eq_priceAt`), and the coupon-bond prices `bondPriceDisc` and
`bondPriceKeyRate` are defined as sums of its values. -/
abbrev zeroCouponBond (T : ℝ≥0) : Contract ι := .pay T (.const 1)

/-- Along every scenario, the zero-coupon bond is worth the discount factor of its maturity. -/
theorem pathPV_zeroCouponBond (D : ℝ≥0 → ℝ) (s : Scenario ι) (T : ℝ≥0) :
    (zeroCouponBond T : Contract ι).pathPV D s = D T := by
  simp [Contract.pathPV, Contract.cashflows, Payoff.eval]

/-- A **schedule of payments**: for each `i < n`, pay the payoff `a i` at time `t i`. -/
noncomputable def payFlows (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι) : ℕ → Contract ι
  | 0 => .zero
  | n + 1 => .both (payFlows t a n) (.pay (t n) (a n))

/-- Along every scenario, a schedule of payments is worth `∑ D(tᵢ) · aᵢ`. -/
theorem pathPV_payFlows (D : ℝ≥0 → ℝ) (s : Scenario ι) (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι)
    (n : ℕ) :
    (payFlows t a n).pathPV D s = ∑ i ∈ Finset.range n, D (t i) * (a i).eval s := by
  induction n with
  | zero => simp [payFlows, Contract.pathPV, Contract.cashflows]
  | succ n ih =>
    rw [payFlows, Contract.pathPV_both, ih, Finset.sum_range_succ]
    simp [Contract.pathPV, Contract.cashflows]

/-- Along every scenario, the cash flows of a schedule of payments are the list of its `n`
payments `(tᵢ, aᵢ)`. -/
theorem cashflows_payFlows (s : Scenario ι) (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ) :
    (payFlows t a n).cashflows s = (List.range n).map fun i ↦ (t i, (a i).eval s) := by
  induction n with
  | zero => simp [payFlows, Contract.cashflows]
  | succ n ih => simp [payFlows, Contract.cashflows, ih, List.range_succ]

/-- **Schedules are additive up to static equivalence**: holding the schedules of `a` and of `b`
is holding the schedule of the payment-by-payment sum `a i + b i`: the contract
`(payFlows t a n).both (payFlows t b n)` is equivalent (`≈`, the same path value under every
discount and scenario) to `payFlows t (fun i ↦ (a i).add (b i)) n`. -/
theorem payFlows_add_equiv (t : ℕ → ℝ≥0) (a b : ℕ → Payoff ι) (n : ℕ) :
    (payFlows t a n).both (payFlows t b n) ≈ payFlows t (fun i ↦ (a i).add (b i)) n :=
  fun D s ↦ by
    rw [Contract.pathPV_both, pathPV_payFlows, pathPV_payFlows, pathPV_payFlows,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Payoff.eval]; ring

/-- **Schedules whose payoffs agree on every scenario are equivalent**: the schedule depends on its
payoffs only through their values. -/
theorem payFlows_equiv_of_eval_eq (t : ℕ → ℝ≥0) {a b : ℕ → Payoff ι} (n : ℕ)
    (h : ∀ i < n, ∀ s : Scenario ι, (a i).eval s = (b i).eval s) :
    payFlows t a n ≈ payFlows t b n := fun D s ↦ by
  rw [pathPV_payFlows, pathPV_payFlows]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi) s]

/-- **Schedules are additive, as classes**: the class of the schedule of the payment-by-payment sum
is the sum of the classes (`payFlows_add_equiv`). -/
theorem mk_payFlows_add (t : ℕ → ℝ≥0) (a b : ℕ → Payoff ι) (n : ℕ) :
    Contract.Static.mk (payFlows t (fun i ↦ (a i).add (b i)) n)
      = Contract.Static.mk (payFlows t a n) + Contract.Static.mk (payFlows t b n) :=
  (Contract.Static.mk_eq_mk.2 (payFlows_add_equiv t a b n)).symm

/-- **Schedules are subtractive, as classes**: the class of the schedule of the payment-by-payment
difference is the difference of the classes. -/
theorem mk_payFlows_sub (t : ℕ → ℝ≥0) (a b : ℕ → Payoff ι) (n : ℕ) :
    Contract.Static.mk (payFlows t (fun i ↦ (a i).sub (b i)) n)
      = Contract.Static.mk (payFlows t a n) - Contract.Static.mk (payFlows t b n) := by
  apply Contract.Static.pvₗ_injective
  funext D s
  simp only [map_sub, Pi.sub_apply, Contract.Static.pvₗ_mk, pathPV_payFlows,
    ← Finset.sum_sub_distrib, Payoff.eval]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A schedule of payments pays at fixed dates. -/
theorem payFlows_fixedDated (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ) :
    (payFlows t a n).FixedDated := by
  induction n with
  | zero => trivial
  | succ n ih => simp [payFlows, Contract.FixedDated, ih]

/-- The payment dates of a schedule whose dates are all at or before `u` are at or before `u`. -/
theorem dates_payFlows_le {u : ℝ≥0} (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (h : ∀ i < n, t i ≤ u) : ∀ s ∈ (payFlows t a n).dates, s ≤ u := by
  induction n with
  | zero => simp [payFlows, Contract.dates]
  | succ n ih =>
    intro s hs
    simp only [payFlows, Contract.dates, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ih (fun i hi ↦ h i (hi.trans (Nat.lt_succ_self n))) s hs
    · exact h n (Nat.lt_succ_self n)

/-- A schedule whose payoffs are all observed at or before `u` reads no later date. -/
theorem obsList_payFlows_le {u : ℝ≥0} (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (h : ∀ i < n, ∀ p ∈ (a i).obsList, p.2 ≤ u) : ∀ p ∈ (payFlows t a n).obsList, p.2 ≤ u := by
  induction n with
  | zero => simp [payFlows, Contract.obsList]
  | succ n ih =>
    intro p hp
    simp only [payFlows, Contract.obsList, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih (fun i hi ↦ h i (hi.trans (Nat.lt_succ_self n))) p hp
    · exact h n (Nat.lt_succ_self n) p hp

/-- A **schedule of fixed cash flows**: for each `i < n`, pay `c i` at time `t i`. -/
noncomputable def fixedFlows (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) : Contract ι :=
  payFlows t (fun i ↦ .const (c i)) n

/-- Along every scenario, a schedule of fixed cash flows is worth `∑ D(tᵢ) cᵢ`. -/
theorem pathPV_fixedFlows (D : ℝ≥0 → ℝ) (s : Scenario ι) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (fixedFlows t c n : Contract ι).pathPV D s = ∑ i ∈ Finset.range n, D (t i) * c i := by
  simp [fixedFlows, pathPV_payFlows, Payoff.eval]

end MathFinLib.Contracts
