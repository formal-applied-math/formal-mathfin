/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Contracts.Instruments.FixedIncome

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

* `cap_sub_floor_equiv`: a cap less a floor is a schedule of swaplets, with no model.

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

namespace MathFin.Contracts

variable {ι : Type*}

/-- The payoff of a **caplet**: `δ (L − K)⁺`, where the underlying `ℓ` carries the
simply-compounded forward rate `L(T₀, T₁)`, observed at its reset date `T₀`. -/
noncomputable def capletPayoff (ℓ : ι) (T₀ : ℝ≥0) (δ K : ℝ) : Payoff ι :=
  .mul (.const δ) (.max (.sub (.obs ℓ T₀) (.const K)) (.const 0))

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
  .mul (.const δ) (.max (.sub (.const K) (.obs ℓ T₀)) (.const 0))

/-- A **floorlet**: pays `δ (K − L(T₀, T₁))⁺` at `T₁`, with accrual `δ` and rate `L` observed at
`T₀`. -/
noncomputable def floorlet (ℓ : ι) (T₀ T₁ : ℝ≥0) (δ K : ℝ) : Contract ι :=
  .pay T₁ (floorletPayoff ℓ T₀ δ K)

/-- A **floor**: the schedule of floorlets with reset dates `T 0, …, T (n − 1)`, floorlet `i`
paying `δ (K − Lᵢ)⁺` at `T (i + 1)`, where `ℓ i` carries the rate `L(T i, T (i + 1))`. -/
noncomputable def floor (ℓ : ℕ → ι) (T : ℕ → ℝ≥0) (δ K : ℝ) (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ T (i + 1)) (fun i ↦ floorletPayoff (ℓ i) (T i) δ K) n

/-- **A cap less a floor is a schedule of swaplets**, statically: caplet `i` less floorlet `i` pays
`δ (Lᵢ − K)` at `T (i + 1)`, since `(L − K)⁺ − (K − L)⁺ = L − K`. -/
theorem cap_sub_floor_equiv (ℓ : ℕ → ι) (T : ℕ → ℝ≥0) (δ K : ℝ) (n : ℕ) :
    (cap ℓ T δ K n).both ((floor ℓ T δ K n).scale (-1))
      ≈ payFlows (fun i ↦ T (i + 1))
          (fun i ↦ .mul (.const δ) (.sub (.obs (ℓ i) (T i)) (.const K))) n := fun D s ↦ by
  rw [Contract.pathPV_both, Contract.pathPV_scale, cap, floor, pathPV_payFlows, pathPV_payFlows,
    pathPV_payFlows, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [capletPayoff, floorletPayoff, Payoff.eval]
  have h := max_zero_sub_max_neg_zero_eq_self (s (ℓ i) (T i) - K)
  rw [neg_sub] at h
  linear_combination D (T (i + 1)) * δ * h

end MathFin.Contracts
