/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# Caplets, caps, floorlets and floors, as contracts

A **caplet** pays `δ (L − K)⁺` at `T₁`, where the underlying `ℓ` carries the simply-compounded
forward rate `L(T₀, T₁)` observed at its reset date `T₀`; a **floorlet** pays `δ (K − L)⁺`. A
**cap** and a **floor** are the schedules of caplets and floorlets over the reset dates
`T 0, …, T (n − 1)` (`payFlows`). An observed rate is an underlying: nothing here reads a model or
a bond price. The model enters through `BondModel` and the value theorems in
`Models/Rates/Caplet.lean` (`value_caplet_eq_bondPut`, `value_cap`) and
`Models/Forwards/Black76.lean`.

Statically, a cap less a floor is the schedule of swaplets `δ (L − K)`
(`cap_sub_floor_equiv`), since `(L − K)⁺ − (K − L)⁺ = L − K`.

## Main definitions

* `capletPayoff`, `caplet`, `floorletPayoff`, `floorlet`: the one-period contracts.
* `cap`, `floor`: their schedules.

## Main results

* `cap_sub_floor_equiv`, `mk_cap_sub_floor`: a cap less a floor is a schedule of swaplets, with no
  model, as an equivalence and as an identity in the module of contracts up to equivalence.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  sections 1.4 and 1.5
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 29
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

caplet, floorlet, interest rate cap, interest rate floor, cap-floor parity, payoff language,
MSC 91G30, JEL G13
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- The payoff of a **caplet**: `δ (L − K)⁺`, where the underlying `ℓ` carries the
simply-compounded forward rate `L(T₀, T₁)`, observed at its reset date `T₀`. -/
noncomputable def capletPayoff (ℓ : ι) (T₀ : ℝ≥0) (δ K : ℝ) : Payoff ι :=
  .mul (.const δ) ((Payoff.obs ℓ T₀).call K)

/-- A **caplet**: pays `δ (L(T₀, T₁) − K)⁺` at `T₁`, with accrual `δ` and rate `L` observed at
`T₀`. -/
noncomputable def caplet (ℓ : ι) (T₀ T₁ : ℝ≥0) (δ K : ℝ) : Contract ι :=
  .pay T₁ (capletPayoff ℓ T₀ δ K)

/-- A **cap**: the schedule of caplets with reset dates `T 0, …, T (n − 1)`, caplet `i` paying
`δ (Lᵢ − K)⁺` at `T (i + 1)`, where `ℓ i` carries the rate `L(T i, T (i + 1))`. -/
noncomputable def cap (ℓ : ℕ → ι) (T : ℕ → ℝ≥0) (δ K : ℝ) (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ T (i + 1)) (fun i ↦ capletPayoff (ℓ i) (T i) δ K) n

/-- The payoff of a **floorlet**: `δ (K − L)⁺`, where the underlying `ℓ` carries the
simply-compounded forward rate `L(T₀, T₁)`, observed at its reset date `T₀`. -/
noncomputable def floorletPayoff (ℓ : ι) (T₀ : ℝ≥0) (δ K : ℝ) : Payoff ι :=
  .mul (.const δ) ((Payoff.obs ℓ T₀).put K)

/-- A **floorlet**: pays `δ (K − L(T₀, T₁))⁺` at `T₁`, with accrual `δ` and rate `L` observed at
`T₀`. -/
noncomputable def floorlet (ℓ : ι) (T₀ T₁ : ℝ≥0) (δ K : ℝ) : Contract ι :=
  .pay T₁ (floorletPayoff ℓ T₀ δ K)

/-- A **floor**: the schedule of floorlets with reset dates `T 0, …, T (n − 1)`, floorlet `i`
paying `δ (K − Lᵢ)⁺` at `T (i + 1)`, where `ℓ i` carries the rate `L(T i, T (i + 1))`. -/
noncomputable def floor (ℓ : ℕ → ι) (T : ℕ → ℝ≥0) (δ K : ℝ) (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ T (i + 1)) (fun i ↦ floorletPayoff (ℓ i) (T i) δ K) n

/-- **Cap–floor parity in the module of contracts up to static equivalence**: the class of a cap
less the class of a floor is the class of the schedule of swaplets `δ (L − K)`. Caplet `i` less
floorlet `i` is put–call parity on the observed rate (`Payoff.eval_call_sub_put`), carried through
the schedule by `mk_payFlows_sub`. -/
theorem mk_cap_sub_floor (ℓ : ℕ → ι) (T : ℕ → ℝ≥0) (δ K : ℝ) (n : ℕ) :
    Contract.Static.mk (cap ℓ T δ K n) - Contract.Static.mk (floor ℓ T δ K n)
      = Contract.Static.mk (payFlows (fun i ↦ T (i + 1))
          (fun i ↦ .mul (.const δ) (.sub (.obs (ℓ i) (T i)) (.const K))) n) := by
  rw [cap, floor, ← mk_payFlows_sub]
  refine Contract.Static.mk_eq_mk.2 (payFlows_equiv_of_eval_eq _ n fun i _ s ↦ ?_)
  have h := Payoff.eval_call_sub_put s (.obs (ℓ i) (T i)) K
  simp only [capletPayoff, floorletPayoff, Payoff.eval] at h ⊢
  linear_combination δ * h

/-- **A cap less a floor is a schedule of swaplets**, statically: caplet `i` less floorlet `i` pays
`δ (Lᵢ − K)` at `T (i + 1)`, since `(L − K)⁺ − (K − L)⁺ = L − K`. -/
theorem cap_sub_floor_equiv (ℓ : ℕ → ι) (T : ℕ → ℝ≥0) (δ K : ℝ) (n : ℕ) :
    (cap ℓ T δ K n).both ((floor ℓ T δ K n).scale (-1))
      ≈ payFlows (fun i ↦ T (i + 1))
          (fun i ↦ .mul (.const δ) (.sub (.obs (ℓ i) (T i)) (.const K))) n :=
  Contract.Static.mk_eq_mk.1 (by
    rw [Contract.Static.mk_both, Contract.Static.mk_scale, neg_one_smul, ← sub_eq_add_neg]
    exact mk_cap_sub_floor ℓ T δ K n)

end MathFinLib.Contracts
