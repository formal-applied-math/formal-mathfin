/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Pricing.Value
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The order on contract values

A pricing functional that is positive and preserves order: the value-level face of the
no-arbitrage monotonicity argument. A contract whose present value is non-negative almost
everywhere is worth at least `0`; a contract whose present value dominates another's
along almost every outcome is worth at least as much; and a family of contracts whose
present value is convex in a real parameter prices to a convex function of that parameter.
These are what let a spread, a floor or a dominance relation proved on `pathPV` lift to
`Contract.value` — the continuous counterpart of the finite-state order results
(`statePricePricing_nonneg` in `StatePrices.lean`, `statePricePricing_convexOn` in
`ConvexPricingFunctional.lean`), which price by summing non-negative state prices.

The proofs add no machinery: each statement is the corresponding Mathlib order property of the
Bochner integral (`integral_nonneg_of_ae`, `integral_mono_of_nonneg`, `integral_mono_ae`,
`integral_convexOn_of_integrand_ae`) after unfolding `Contract.value`, which *is* the integral
of `pathPV` against `Q`. The module is therefore a thin wrapper of those four lemmas (the
corpus entry `mf-contract-value-order` is a `library_wrapper`); its value is the statement at
the `Contract.value` level, not a new argument.

## Main results

* `Contract.value_nonneg` — present value non-negative almost everywhere gives a
  non-negative value, with **no** integrability hypothesis: `integral_nonneg_of_ae` holds
  unconditionally, and a non-integrable integrand integrates to the junk value `0`,
  which is still non-negative.
* `Contract.value_le_value_of_pathPV_le_ae` — almost-everywhere dominance gives the order
  on values, with the lower contract's present value non-negative almost everywhere and
  the upper contract's integrable. The integrability hypothesis is `integral_mono_of_nonneg`'s:
  without it the upper contract's value is the junk `0`, while the lower's honest integral
  can be positive (present value `1` on a set of finite positive measure), and `1 ≤ 0` fails.
* `Contract.value_le_value` — the two-integrable companion: when both contracts are
  integrable, dominance alone orders the values (`integral_mono_ae`).
* `Contract.value_convexOn` — a family of contracts whose present value is convex in a
  real parameter, on a convex set of parameters and with each member integrable, has a
  `ConvexOn` value function. The convexity hypothesis is stated almost everywhere, what
  `integral_convexOn_of_integrand_ae` consumes.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 1.1
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], ch. 5
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

contract value, monotonicity, dominance, non-negativity, convexity, pricing functional,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFin.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **A contract whose present value is non-negative almost everywhere has a non-negative
value.** No integrability hypothesis: the Bochner integral of a non-integrable function is
`0`, and `0 ≤ 0`. -/
theorem Contract.value_nonneg (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (c : Contract ι)
    (h : 0 ≤ᵐ[Q] fun ω ↦ c.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) :
    0 ≤ c.value Q D X := by
  simp only [value]
  exact integral_nonneg_of_ae h

/-- **A contract that dominates another almost everywhere is worth at least as much**, given
the lower contract's present value is non-negative almost everywhere and the upper
contract's is integrable. Both hypotheses are load-bearing: `integral_mono_of_nonneg`
consumes the lower's non-negativity in its non-integrable branch and the upper's
integrability in its integrable branch — without either, that side's value is the junk
`0` while the other can hold an honest value of the opposite sign (`1 ≤ 0` fails without
the integrability; `0 ≤ -1` fails without the non-negativity). -/
theorem Contract.value_le_value_of_pathPV_le_ae (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (a b : Contract ι)
    (hnn : 0 ≤ᵐ[Q] fun ω ↦ a.pathPV (fun t ↦ D t ω) (scenarioAt X ω))
    (hb : Integrable (fun ω ↦ b.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hle : (fun ω ↦ a.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) ≤ᵐ[Q]
      fun ω ↦ b.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) :
    a.value Q D X ≤ b.value Q D X := by
  simp only [value]
  exact integral_mono_of_nonneg hnn hb hle

/-- **The two-integrable companion of `value_le_value_of_pathPV_le_ae`**: when both contracts
are integrable, dominance alone orders the values, by `integral_mono_ae` applied to
`Contract.value`. Both integrability hypotheses are load-bearing: `integral_mono_ae` forms
the difference of the two integrals, which needs both sides — without one, that side's
value is the junk `0`, which can exceed the other's honest value (`0 ≤ -1` fails against
a present value of constant `-1`, and `1 ≤ 0` fails against an honest positive `1`). -/
theorem Contract.value_le_value (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (a b : Contract ι)
    (ha : Integrable (fun ω ↦ a.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hb : Integrable (fun ω ↦ b.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hle : (fun ω ↦ a.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) ≤ᵐ[Q]
      fun ω ↦ b.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) :
    a.value Q D X ≤ b.value Q D X := by
  simp only [value]
  exact integral_mono_ae ha hb hle

/-- **Convexity in a parameter is preserved by the value.** If a family of contracts has,
for almost every outcome, a present value that is convex in a real parameter `k` on a
convex set `s`, and each member of the family is integrable, then the value function is
convex on `s`: the `Contract.value` counterpart of `statePricePricing_convexOn`, with the
integral in place of the state-price sum. -/
theorem Contract.value_convexOn (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) {c : ℝ → Contract ι} {s : Set ℝ} (hs : Convex ℝ s)
    (hconv : ∀ᵐ ω ∂Q, ConvexOn ℝ s (fun k ↦ (c k).pathPV (fun t ↦ D t ω) (scenarioAt X ω)))
    (hint : ∀ k ∈ s, Integrable (fun ω ↦ (c k).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q) :
    ConvexOn ℝ s (fun k ↦ (c k).value Q D X) := by
  simp only [value]
  exact integral_convexOn_of_integrand_ae (f := fun ω k ↦
    (c k).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) hs hconv hint

end MathFin.Contracts
