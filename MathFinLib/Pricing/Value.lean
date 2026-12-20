/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Huishu Xue
-/
module

public import MathFinLib.Contracts.Claim
public import MathFinLib.Contracts.Instruments.FixedIncome
public import MathFinLib.Contracts.Adapted
public import Mathlib.Probability.Martingale.Basic

/-!
# Pricing a contract: value, its linearity, and the martingale seam

A `Contract` is still model-agnostic data until it meets a stochastic model. `Scenario`
becomes a random variable once a model `X : ι → ℝ≥0 → Ω → ℝ` and an outcome `ω : Ω` are
fixed (`scenarioAt`); `Contract.value` integrates the resulting `pathPV` against a measure `Q` and
a deflator `D : ℝ≥0 → Ω → ℝ`, each outcome's cash flows discounted along that outcome's path
`t ↦ D t ω`. It is a price when `Q` is a pricing measure of a market whose deflator is `D`
(`Market.price`). A deterministic discount curve is the deflator `fun t _ ↦ D t`.

This file's connection to the market vocabulary is through `Martingale`, not `IsEMM`:
`value_deliverAsset`'s pricing identity needs a `Q`-martingale price process and `Q` a
probability measure, nothing more. The mutual-absolute-continuity content that makes a
martingale measure an *equivalent* one — `IsEMM`'s `ac`/`ac'` fields — is not needed by
anything here; it lives in `ContinuousMarket.lean` (`isEMM_noArbitrageSimple`), where it
is load-bearing.

## Main definitions

* `HasCashflows.value`: the common cashflow valuation for contracts and terminal claims.
* `HasCashflows.valueOf`: valuation when the claim is selected at each outcome.
* `scenarioAt` — the scenario read off a model `X` at a single outcome `ω`.
* `Contract.value` — the pricing integral `∫ ω, c.pathPV (D · ω) (scenarioAt X ω) ∂Q` under a
  deflator `D`.
* `Contract.observation` — what a fixed-dated contract reads at an outcome: the model at its
  observations and the deflator at its payment dates; `Contract.pvOf`, its present value as a
  function of that.
* `zeroCurve` — the zero curve `t ↦ 𝔼_Q[D t]` of a deflator: the value of one unit paid at `t`.

## Main results

* `Contract.value_eq_integral`: the stable equation for existing contract valuation.
* `Contract.value_pay` — a single cash flow is worth the integral of its deflated payoff;
  `Contract.value_payFlows` — a schedule of them, the sum.
* `Contract.value_scale`, `Contract.value_both` — `value` is homogeneous and additive,
  inherited from `pathPV_scale` and `pathPV_both`. The two carry different hypotheses on
  purpose: `value_scale` needs none, because `integral_const_mul` holds unconditionally in
  Mathlib's Bochner integral (it returns `0` off the integrable set on both sides), while
  `value_both` genuinely needs both summands integrable — `integral_add` is false without
  them. That asymmetry, not a uniform "linearity", is the honest content of this pair.
* `Contract.Static.valueₗ` — the value as a linear map on the classes of contracts up to static
  equivalence whose deflated present value is integrable (`Contract.Static.integrable`, a
  submodule); `Contract.value_eq_add_of_mk_eq`, `Contract.value_eq_sub_of_mk_eq` read it on
  identities between classes.
* `Contract.value_payFlows_add`, `Contract.value_payFlows_sub`,
  `Contract.value_payFlows_add_sub` — a schedule whose payoffs are a signed sum of the payoffs of
  other schedules (in the model, outcome by outcome) is worth the same signed sum of their values:
  consequences of the linearity of `valueₗ` and of `mk_payFlows_add`, `mk_payFlows_sub`.
* `Contract.value_deliverAsset` — a contract that simply delivers the asset `S` at time `T`
  is worth `∫ ω, S 0 ω ∂Q` today, given `S` is a `Q`-martingale and `Q` a probability
  measure. Mechanically this *is* conditional-expectation machinery (`condExp_ae_eq` +
  `integral_condExp`), the same kind `value_process_martingale` uses, evaluated at the
  fixed times `0` and `T` — it carries no equivalence content, so it is stated against
  `Martingale` directly rather than the library's `IsEMM` bundle, whose `ac`/`ac'` fields
  this argument never needs.
* `Contract.value_eq_of_pathPV_eq`, `value_zeroCouponBond`, `value_fixedFlows_deterministic` — a
  contract whose deflated present value is the same along every outcome is worth that amount; the
  zero-coupon bond and a schedule of fixed cash flows on a deterministic curve are two.
* `Contract.value_eq_of_equiv` — **static parity**: statically equivalent contracts (`a ≈ b`, the
  same present value along every scenario under every discount) have the same value under every
  measure, deflator and model, with no hypothesis.
* `Contract.value_congr_ae` — a fixed-dated contract has the same value in two models that agree
  almost surely at the `(underlying, date)` observations it reads (`Contract.obsList`).
* `Contract.value_eq_of_map_observation_eq` — **law invariance**: a fixed-dated contract has the
  same value in two models, on two sample spaces, whose observations and deflators at the
  contract's dates have one law (`Contract.value_eq_integral_map`).
* `Contract.value_process_martingale` — the conditional-expectation value process of a
  contract is a `Q`-martingale. Carries **no** `Integrable` hypothesis: `martingale_condExp`
  is unconditional, because Mathlib's Bochner integral returns the junk value `0` off the
  integrable set, and the constant-`0` process is trivially a martingale — so the theorem is
  honest but its content lives entirely in the integrable case. It is also stated with **no**
  `IsEMM` hypothesis: it is `martingale_condExp` specialized to a contract's cashflows, true
  for any `Q` with a `SigmaFiniteFiltration`, not a fact about the pricing measure. Shipping it
  with an `IsEMM` hypothesis would misattribute a conditional-expectation fact to the EMM
  structure — and, as `value_deliverAsset` above shows, no theorem in this file has any actual
  EMM content to misattribute it to.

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

Bilokon separates pricing semantics from contract semantics — a pricing model
is a law over deterministic scenarios — and that separation is his; but his
`PricingModel.value` integrates a function never shown measurable and his
`value_eq_of_pathPV_eq` is `congrArg` under the integral, whereas this file's
linearity carries real integrability hypotheses and its delivery-of-asset
identity is a genuine martingale-pricing fact (`Martingale.condExp_ae_eq`
chained through `integral_condExp`), not an unconditional integral congruence.

No code is copied from `lean_contracts`; every definition and proof here is
written for this library. See `docs/specs/2026-08-16-contracts-tower-design.md`
§6 for the full credit line.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  sec. 1.2
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 1.1
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.2;
  ch. 5

## Tags

contract pricing, risk-neutral valuation, pricing measure, martingale pricing, discounted payoff,
cash flow valuation, MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The scenario read off a model at a single outcome. -/
def scenarioAt (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : Scenario ι := fun i t ↦ X i t ω

/-- Expected discounted cash flows when a rule selects the claim at each outcome. The rule and
the market must supply the measurability and integrability needed for pricing. -/
noncomputable def HasCashflows.valueOf {C : Type*} [HasCashflows ι C]
    (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (select : Ω → C) : ℝ :=
  ∫ ω, HasCashflows.pathPV (fun t ↦ D t ω) (scenarioAt X ω) (select ω) ∂Q

/-- The value of a finite-cashflow claim under a measure, deflator and asset model. The
Bochner integral is total; financial pricing requires a pricing measure and integrable
present value. Both syntactic contracts and measurable terminal claims use this interpreter. -/
noncomputable def HasCashflows.value {C : Type*} [HasCashflows ι C]
    (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (c : C) : ℝ :=
  HasCashflows.valueOf Q D X fun _ ↦ c

/-- The value of a `Contract` under a measure `Q` and a **deflator** `D : ℝ≥0 → Ω → ℝ`: the
`Q`-expectation of its present value along each outcome `ω`, each cash flow at `t` multiplied by
`D t ω`, against a model `X` that reifies each `Scenario` observation as a random variable.

The deflator is stochastic: a short-rate model's `D t = exp(−∫₀ᵗ r_s ds)`, or a market's
`N 0 / N t` for a numéraire `N`. A deterministic discount curve `D : ℝ≥0 → ℝ` is the deflator
`fun t _ ↦ D t`. -/
noncomputable def Contract.value (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (c : Contract ι) : ℝ :=
  HasCashflows.value Q D X c

/-- The contract specialization is the original integral of its pathwise present value.
This equation exposes the contract semantics independently of the shared interpreter. -/
theorem Contract.value_eq_integral (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (c : Contract ι) :
    c.value Q D X = ∫ ω, c.pathPV (fun t ↦ D t ω) (scenarioAt X ω) ∂Q := rfl

/-- **The value of a single cash flow** is the integral of its deflated payoff. Every
instrument that pays once (`Contracts/Instruments/Options.lean`) reaches its closed form in a
model by rewriting through this lemma. -/
theorem Contract.value_pay (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (a : Payoff ι) :
    (Contract.pay t a).value Q D X = ∫ ω, D t ω * a.eval (scenarioAt X ω) ∂Q := by
  simp [Contract.value_eq_integral,
    Contract.pathPV, Contract.cashflows]

/-- `value` is homogeneous under `scale`, unconditionally: `integral_const_mul` holds even
off the integrable set (both sides are `0` there), so no integrability hypothesis is needed. -/
theorem Contract.value_scale (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (r : ℝ) (a : Contract ι) :
    (Contract.scale r a).value Q D X = r * a.value Q D X := by
  simp only [Contract.value_eq_integral, Contract.pathPV_scale]
  exact integral_const_mul r _

/-- `value` is additive under `both`, given both summands are integrable — `integral_add`
is false without that hypothesis on either side, unlike `value_scale`'s unconditional case. -/
theorem Contract.value_both (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (a b : Contract ι)
    (ha : Integrable (fun ω ↦ a.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hb : Integrable (fun ω ↦ b.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q) :
    (Contract.both a b).value Q D X = a.value Q D X + b.value Q D X := by
  simp only [Contract.value_eq_integral, Contract.pathPV_both]
  exact integral_add ha hb

/-- A schedule of payments is worth the sum of its payments, given each deflated payoff is
integrable. -/
theorem Contract.value_payFlows (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (hint : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (a i).eval (scenarioAt X ω)) Q) :
    (payFlows t a n).value Q D X
      = ∑ i ∈ Finset.range n, (Contract.pay (t i) (a i)).value Q D X := by
  simp only [Contract.value_pay]
  simp only [Contract.value_eq_integral]
  simp only [pathPV_payFlows]
  exact integral_finsetSum _ fun i hi ↦ hint i (Finset.mem_range.1 hi)

/-- The deflated present value of a schedule is integrable when each deflated payoff is. -/
theorem Contract.integrable_pathPV_payFlows (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (hint : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (a i).eval (scenarioAt X ω)) Q) :
    Integrable (fun ω ↦ (payFlows t a n).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q := by
  simp only [pathPV_payFlows]
  exact integrable_finsetSum _ fun i hi ↦ hint i (Finset.mem_range.1 hi)

/-- Two schedules whose payoffs agree in the model, outcome by outcome, have one value. -/
theorem Contract.value_payFlows_congr (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) {a b : ℕ → Payoff ι} (n : ℕ)
    (h : ∀ i < n, ∀ ω, (a i).eval (scenarioAt X ω) = (b i).eval (scenarioAt X ω)) :
    (payFlows t a n).value Q D X = (payFlows t b n).value Q D X := by
  simp only [Contract.value_eq_integral, pathPV_payFlows]
  exact integral_congr_ae <| ae_of_all _ fun ω ↦
    Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi) ω]

namespace Contract.Static

variable (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)

/-- **The classes whose deflated present value is `Q`-integrable**: a submodule of the classes of
contracts up to static equivalence. Whether the deflated present value is integrable depends only
on the class, since it is the same function of the outcome for every representative. -/
def integrable : Submodule ℝ (Static ι) where
  carrier := {x | Integrable (fun ω ↦ pvₗ x (fun t ↦ D t ω) (scenarioAt X ω)) Q}
  zero_mem' := by simpa using integrable_zero Ω ℝ Q
  add_mem' {x y} hx hy :=
    (Integrable.add hx hy).congr (ae_of_all _ fun ω ↦ by simp)
  smul_mem' r x hx := (Integrable.smul r hx).congr (ae_of_all _ fun ω ↦ by simp)

/-- A class of a contract is integrable iff the deflated present value of the contract is. -/
theorem mk_mem_integrable (c : Contract ι) :
    mk c ∈ integrable Q D X ↔
      Integrable (fun ω ↦ c.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q := Iff.rfl

/-- **The value, as a linear map on the integrable classes**: `Contract.value` is additive and
homogeneous over the module of contracts up to static equivalence, where its two hypotheses
(`value_both` needs integrable summands, `value_scale` none) are one: membership in the submodule
of integrable classes. -/
noncomputable def valueₗ : integrable Q D X →ₗ[ℝ] ℝ where
  toFun x := ∫ ω, pvₗ (x : Static ι) (fun t ↦ D t ω) (scenarioAt X ω) ∂Q
  map_add' x y := by
    have hx : Integrable (fun ω ↦ pvₗ (x : Static ι) (fun t ↦ D t ω) (scenarioAt X ω)) Q := x.2
    have hy : Integrable (fun ω ↦ pvₗ (y : Static ι) (fun t ↦ D t ω) (scenarioAt X ω)) Q := y.2
    simp only [Submodule.coe_add, map_add, Pi.add_apply]
    exact integral_add hx hy
  map_smul' r x := by
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul r _

/-- On the class of a contract, `valueₗ` is `Contract.value`. -/
theorem valueₗ_mk (c : Contract ι) (h : mk c ∈ integrable Q D X) :
    valueₗ Q D X ⟨mk c, h⟩ = c.value Q D X := rfl

end Contract.Static

open Contract.Static in
/-- **A contract whose class is the sum of two integrable classes is worth the sum of their
values**: `Contract.Static.valueₗ` is additive. -/
theorem Contract.value_eq_add_of_mk_eq (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    {c d e : Contract ι} (h : mk e = mk c + mk d)
    (hc : Integrable (fun ω ↦ c.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hd : Integrable (fun ω ↦ d.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q) :
    e.value Q D X = c.value Q D X + d.value Q D X := by
  have hc' : mk c ∈ integrable Q D X := hc
  have hd' : mk d ∈ integrable Q D X := hd
  have he : mk e ∈ integrable Q D X := by
    rw [h]; exact Submodule.add_mem _ hc' hd'
  calc e.value Q D X = valueₗ Q D X ⟨mk e, he⟩ := rfl
    _ = valueₗ Q D X (⟨mk c, hc'⟩ + ⟨mk d, hd'⟩) :=
        congrArg _ (Subtype.ext h)
    _ = c.value Q D X + d.value Q D X := map_add _ _ _

open Contract.Static in
/-- **A contract whose class is the difference of two integrable classes is worth the difference of
their values**: `Contract.Static.valueₗ` is linear. -/
theorem Contract.value_eq_sub_of_mk_eq (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    {c d e : Contract ι} (h : mk e = mk c - mk d)
    (hc : Integrable (fun ω ↦ c.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hd : Integrable (fun ω ↦ d.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q) :
    e.value Q D X = c.value Q D X - d.value Q D X := by
  have hc' : mk c ∈ integrable Q D X := hc
  have hd' : mk d ∈ integrable Q D X := hd
  have he : mk e ∈ integrable Q D X := by
    rw [h]; exact Submodule.sub_mem _ hc' hd'
  calc e.value Q D X = valueₗ Q D X ⟨mk e, he⟩ := rfl
    _ = valueₗ Q D X (⟨mk c, hc'⟩ - ⟨mk d, hd'⟩) :=
        congrArg _ (Subtype.ext h)
    _ = c.value Q D X - d.value Q D X := map_sub _ _ _

/-- **A schedule whose payoffs are a signed sum of two schedules' payoffs is worth the signed sum
of their values.** If in the model `X` the payoff `a i` is `c i - d i` at every outcome, the
schedule `payFlows t a n` is worth `payFlows t c n` minus `payFlows t d n`, given integrable
deflated payoffs for the two. The schedule of the differences is the difference of the schedules in
the module of classes (`mk_payFlows_sub`), and `value` is linear on it
(`Contract.value_eq_sub_of_mk_eq`), so an identity between payoffs (a pointwise algebra fact)
becomes an identity between values. -/
theorem Contract.value_payFlows_sub (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (a c d : ℕ → Payoff ι) (n : ℕ)
    (h : ∀ i < n, ∀ ω, (a i).eval (scenarioAt X ω)
      = (c i).eval (scenarioAt X ω) - (d i).eval (scenarioAt X ω))
    (hc : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (c i).eval (scenarioAt X ω)) Q)
    (hd : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (d i).eval (scenarioAt X ω)) Q) :
    (payFlows t a n).value Q D X = (payFlows t c n).value Q D X - (payFlows t d n).value Q D X := by
  rw [Contract.value_payFlows_congr Q D X t (b := fun i ↦ (c i).sub (d i)) n h]
  exact Contract.value_eq_sub_of_mk_eq Q D X (mk_payFlows_sub t c d n)
    (Contract.integrable_pathPV_payFlows Q D X t c n hc)
    (Contract.integrable_pathPV_payFlows Q D X t d n hd)

/-- **A schedule whose payoffs are a sum of two schedules' payoffs is worth the sum of their
values**: the additive companion of `value_payFlows_sub`, from `mk_payFlows_add`. -/
theorem Contract.value_payFlows_add (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (a b c : ℕ → Payoff ι) (n : ℕ)
    (h : ∀ i < n, ∀ ω, (a i).eval (scenarioAt X ω)
      = (b i).eval (scenarioAt X ω) + (c i).eval (scenarioAt X ω))
    (hb : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (b i).eval (scenarioAt X ω)) Q)
    (hc : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (c i).eval (scenarioAt X ω)) Q) :
    (payFlows t a n).value Q D X = (payFlows t b n).value Q D X + (payFlows t c n).value Q D X := by
  rw [Contract.value_payFlows_congr Q D X t (b := fun i ↦ (b i).add (c i)) n h]
  exact Contract.value_eq_add_of_mk_eq Q D X (mk_payFlows_add t b c n)
    (Contract.integrable_pathPV_payFlows Q D X t b n hb)
    (Contract.integrable_pathPV_payFlows Q D X t c n hc)

/-- **A schedule whose payoffs are `b i + c i - d i` is worth `b + c - d`**: the three-term form
of `value_payFlows_sub`, for a payoff identity of the type `max a b + min a b = a + b`. It is
`value_payFlows_sub` for the schedule `b + c` against `d`, then `value_payFlows_add`. -/
theorem Contract.value_payFlows_add_sub (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (a b c d : ℕ → Payoff ι) (n : ℕ)
    (h : ∀ i < n, ∀ ω, (a i).eval (scenarioAt X ω)
      = (b i).eval (scenarioAt X ω) + (c i).eval (scenarioAt X ω)
        - (d i).eval (scenarioAt X ω))
    (hb : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (b i).eval (scenarioAt X ω)) Q)
    (hc : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (c i).eval (scenarioAt X ω)) Q)
    (hd : ∀ i < n, Integrable (fun ω ↦ D (t i) ω * (d i).eval (scenarioAt X ω)) Q) :
    (payFlows t a n).value Q D X
      = (payFlows t b n).value Q D X + (payFlows t c n).value Q D X
        - (payFlows t d n).value Q D X := by
  rw [Contract.value_payFlows_sub Q D X t a (fun i ↦ (b i).add (c i)) d n
    (fun i hi ω ↦ by simp only [Payoff.eval, h i hi ω])
    (fun i hi ↦ ((hb i hi).add (hc i hi)).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, Payoff.eval]; ring)) hd,
    Contract.value_payFlows_add Q D X t _ b c n (fun i hi ω ↦ rfl) hb hc]

/-- Under a `Q`-martingale `S` and `Q` a probability measure, a contract that simply
delivers the asset `S` at time `T`, undeflated, is worth `∫ ω, S 0 ω ∂Q` today — the
`Q`-price of `S` at time `0`. This is `Martingale.condExp_ae_eq` between `0` and `T`
chained through `integral_condExp`: a martingale-plus-probability-measure fact evaluated
at fixed times, the same conditional-expectation machinery `value_process_martingale`
uses. It carries no equivalence content — `Q` need not be an EMM for `S`, only a
probability measure under which `S` is a martingale — so it is stated against
`Martingale` directly rather than the library's `IsEMM` bundle, whose `ac`/`ac'` fields
this argument never needs; that mutual-absolute-continuity content lives elsewhere
(`ContinuousMarket.isEMM_noArbitrageSimple`). -/
theorem Contract.value_deliverAsset {𝓕 : Filtration ℝ≥0 mΩ}
    {S : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hM : Martingale S 𝓕 Q) (T : ℝ≥0) :
    (Contract.pay T (Payoff.obs () T)).value Q (fun _ _ ↦ 1) (fun _ ↦ S)
      = ∫ ω, S 0 ω ∂Q := by
  simp only [Contract.value_eq_integral,
    Contract.pathPV, Contract.cashflows, Payoff.eval, scenarioAt,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  rw [← integral_condExp (𝓕.le 0)]
  exact integral_congr_ae (hM.condExp_ae_eq zero_le)

/-- The conditional-expectation value process of a contract is a `Q`-martingale. Needs
**no** `Integrable` hypothesis — `martingale_condExp` is unconditional, so a non-integrable
contract just gives the constant-`0` martingale (Bochner junk value); the theorem's content
is the integrable case. Needs **no** EMM hypothesis either: it is a property of conditional
expectation, not of the pricing measure — no theorem in this file needs `IsEMM`;
`value_deliverAsset` needs only `Martingale S 𝓕 Q` and `[IsProbabilityMeasure Q]`. -/
theorem Contract.value_process_martingale {Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    [SigmaFiniteFiltration Q 𝓕] (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (c : Contract ι) :
    Martingale (fun t ↦ Q[fun ω ↦ c.pathPV (fun s ↦ D s ω) (scenarioAt X ω) | 𝓕 t]) 𝓕 Q :=
  martingale_condExp _ 𝓕 Q

/-! ### Two models that agree where the contract looks -/

/-- **A fixed-dated contract has the same value in two models that agree almost surely at the
observations it reads.** The models need not agree anywhere else: this is what lets a model that
is only Brownian up to a horizon price a contract whose dates lie before it. -/
theorem Contract.value_congr_ae {Q : Measure Ω} {D : ℝ≥0 → Ω → ℝ} {X Y : ι → ℝ≥0 → Ω → ℝ}
    (c : Contract ι) (hc : c.FixedDated)
    (h : ∀ p ∈ c.obsList, ∀ᵐ ω ∂Q, X p.1 p.2 ω = Y p.1 p.2 ω) :
    c.value Q D X = c.value Q D Y := by
  refine integral_congr_ae ?_
  have hall : ∀ᵐ ω ∂Q, ∀ p ∈ {p | p ∈ c.obsList}, X p.1 p.2 ω = Y p.1 p.2 ω :=
    (ae_ball_iff (List.finite_toSet _).countable).2 h
  filter_upwards [hall] with ω hω
  simp only [HasCashflows.pathPV_contract]
  unfold Contract.pathPV
  rw [Contract.cashflows_congr c hc (s := scenarioAt X ω) (s' := scenarioAt Y ω) hω]

/-- **A contract whose deflated present value is the same along every outcome is worth that
amount**, under any probability measure. -/
theorem Contract.value_eq_of_pathPV_eq {Q : Measure Ω} [IsProbabilityMeasure Q]
    {D : ℝ≥0 → Ω → ℝ} (X : ι → ℝ≥0 → Ω → ℝ) {c : Contract ι} {v : ℝ}
    (h : ∀ ω, c.pathPV (fun t ↦ D t ω) (scenarioAt X ω) = v) :
    c.value Q D X = v := by
  simp [Contract.value_eq_integral, h]

/-- **Static parity: statically equivalent contracts have one value**, under every measure,
deflator and model, with no hypothesis: the integrands agree at every outcome. The static parities
of option theory are equivalences (`europeanCall_equiv_put_add_forward`, `boxSpread_equiv`,
`upAndIn_add_upAndOut_equiv`), so each holds in every model; splitting a portfolio into the values
of its legs (`Contract.value_both`) needs only their integrability. -/
theorem Contract.value_eq_of_equiv {a b : Contract ι} (h : a ≈ b) (Q : Measure Ω)
    (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) : a.value Q D X = b.value Q D X := by
  simp only [Contract.value_eq_integral,
    Contract.equiv_iff.1 h]

/-- **The zero-coupon bond is worth its discount factor**, on a deterministic discount curve under
a probability measure, in every model. -/
theorem value_zeroCouponBond {Q : Measure Ω} [IsProbabilityMeasure Q] (D : ℝ≥0 → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    (zeroCouponBond T : Contract ι).value Q (fun s _ ↦ D s) X = D T :=
  Contract.value_eq_of_pathPV_eq X fun ω ↦ pathPV_zeroCouponBond D (scenarioAt X ω) T

/-- On a deterministic discount curve, in every model, a schedule of fixed cash flows is worth
`∑ D(tᵢ) cᵢ`. Under a stochastic deflator it is worth the same sum on the zero curve
`t ↦ 𝔼_Q[D t]` (`value_fixedFlows`). -/
theorem value_fixedFlows_deterministic {Q : Measure Ω} [IsProbabilityMeasure Q] (D : ℝ≥0 → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (fixedFlows t c n : Contract ι).value Q (fun s _ ↦ D s) X
      = ∑ i ∈ Finset.range n, D (t i) * c i :=
  Contract.value_eq_of_pathPV_eq X fun ω ↦ pathPV_fixedFlows D (scenarioAt X ω) t c n

/-! ### Law invariance -/

/-- **What a fixed-dated contract reads** from a model `X` and a deflator `D` at an outcome `ω`: the
model at each of its observations (`c.obsList`) and the deflator at each of its payment dates
(`c.dates`). -/
def Contract.observation (c : Contract ι) (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ({p // p ∈ c.obsList} → ℝ) × ({t // t ∈ c.dates} → ℝ) :=
  (fun p ↦ X p.1.1 p.1.2 ω, fun t ↦ D t.1 ω)

open Classical in
/-- The scenario an observation fills in: the observed value at each of `c.obsList`, `0`
elsewhere. -/
noncomputable def Contract.fillScenario (c : Contract ι) (v : {p // p ∈ c.obsList} → ℝ) :
    Scenario ι :=
  fun i t ↦ if h : (i, t) ∈ c.obsList then v ⟨(i, t), h⟩ else 0

open Classical in
/-- The discount factor an observation fills in: the observed value at each of `c.dates`, `0`
elsewhere. -/
noncomputable def Contract.fillDates (c : Contract ι) (w : {t // t ∈ c.dates} → ℝ) :
    ℝ≥0 → ℝ :=
  fun t ↦ if h : t ∈ c.dates then w ⟨t, h⟩ else 0

/-- The present value of a contract as a function of what it reads. -/
noncomputable def Contract.pvOf (c : Contract ι)
    (z : ({p // p ∈ c.obsList} → ℝ) × ({t // t ∈ c.dates} → ℝ)) : ℝ :=
  c.pathPV (c.fillDates z.2) (c.fillScenario z.1)

/-- A fixed-dated contract's deflated present value along `ω` is its present value read off the
observation at `ω`. -/
theorem Contract.pathPV_eq_pvOf (c : Contract ι) (hc : c.FixedDated) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    c.pathPV (fun t ↦ D t ω) (scenarioAt X ω) = c.pvOf (c.observation D X ω) := by
  unfold Contract.pvOf
  refine c.pathPV_congr hc (fun t ht ↦ ?_) (fun ⟨i, t⟩ hp ↦ ?_)
  · simp [Contract.fillDates, Contract.observation, ht]
  · simp [Contract.fillScenario, Contract.observation, scenarioAt, hp]

theorem Contract.measurable_observation (c : Contract ι) {D : ℝ≥0 → Ω → ℝ}
    (hD : ∀ t, Measurable (D t)) {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i t, Measurable (X i t)) :
    Measurable (c.observation D X) := by
  unfold Contract.observation
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.2 fun p ↦ hX p.1.1 p.1.2
  · exact measurable_pi_iff.2 fun t ↦ hD t.1

theorem Contract.measurable_pvOf (c : Contract ι) (hc : c.FixedDated) : Measurable c.pvOf := by
  refine Contract.measurable_pathPV (c := c)
    (Ω := ({p // p ∈ c.obsList} → ℝ) × ({t // t ∈ c.dates} → ℝ)) hc
    (D := fun t z ↦ c.fillDates z.2 t)
    (X := fun i t z ↦ c.fillScenario z.1 i t) (fun t ↦ ?_) (fun i t ↦ ?_)
  · by_cases h : t ∈ c.dates
    · simp only [Contract.fillDates, h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [Contract.fillDates, h, ↓reduceDIte]
      exact measurable_const
  · by_cases h : (i, t) ∈ c.obsList
    · simp only [Contract.fillScenario, h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [Contract.fillScenario, h, ↓reduceDIte]
      exact measurable_const

/-- **The value of a fixed-dated contract is an integral against the law of what it reads**: the
`Q`-law of its observation, for a measurable model and deflator. -/
theorem Contract.value_eq_integral_map (c : Contract ι) (hc : c.FixedDated) (Q : Measure Ω)
    {D : ℝ≥0 → Ω → ℝ} (hD : ∀ t, Measurable (D t)) {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i t, Measurable (X i t)) :
    c.value Q D X = ∫ z, c.pvOf z ∂(Q.map (c.observation D X)) := by
  rw [integral_map (c.measurable_observation hD hX).aemeasurable
    (c.measurable_pvOf hc).aestronglyMeasurable]
  simp only [Contract.value_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ c.pathPV_eq_pvOf hc D X ω)

/-- **Law invariance.** A fixed-dated contract has the same value in two models, on two sample
spaces, whose observations have the same law: if `(X, D)` at the contract's observations and
payment dates has one law under `Q` and under `Q'`, the values agree. The value depends on the
model only through that law, which is what lets a model built on one concrete space define a price
in every market with the same law. -/
theorem Contract.value_eq_of_map_observation_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    (c : Contract ι) (hc : c.FixedDated) {Q : Measure Ω} {Q' : Measure Ω'}
    {D : ℝ≥0 → Ω → ℝ} {D' : ℝ≥0 → Ω' → ℝ} {X : ι → ℝ≥0 → Ω → ℝ} {X' : ι → ℝ≥0 → Ω' → ℝ}
    (hD : ∀ t, Measurable (D t)) (hX : ∀ i t, Measurable (X i t))
    (hD' : ∀ t, Measurable (D' t)) (hX' : ∀ i t, Measurable (X' i t))
    (h : Q.map (c.observation D X) = Q'.map (c.observation D' X')) :
    c.value Q D X = c.value Q' D' X' := by
  rw [c.value_eq_integral_map hc Q hD hX, c.value_eq_integral_map hc Q' hD' hX', h]

/-! ### The zero curve -/

/-- The **zero curve** of a deflator, `P(0, t) = 𝔼_Q[D t]`: the value of one
unit paid at `t`. -/
noncomputable def zeroCurve (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, D t ω ∂Q

/-- **A schedule of fixed cash flows is priced off the zero curve**: under a deflator with each
`D tᵢ` integrable, `fixedFlows t c n` is worth `∑ P(0, tᵢ) cᵢ`. -/
theorem value_fixedFlows {Q : Measure Ω} {D : ℝ≥0 → Ω → ℝ} (X : ι → ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) (hD : ∀ i < n, Integrable (D (t i)) Q) :
    (fixedFlows t c n : Contract ι).value Q D X
      = ∑ i ∈ Finset.range n, zeroCurve Q D (t i) * c i := by
  simp only [Contract.value_eq_integral, pathPV_fixedFlows]
  rw [integral_finsetSum _ fun i hi ↦ (hD i (Finset.mem_range.1 hi)).mul_const _]
  simp only [zeroCurve, integral_mul_const]

/-- **A deflator reaches a fixed schedule only through its zero curve**: its value under `D` is
its value on the deterministic curve `zeroCurve Q D`, in every model. -/
theorem value_fixedFlows_eq_zeroCurve {Q : Measure Ω} [IsProbabilityMeasure Q]
    {D : ℝ≥0 → Ω → ℝ} (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ)
    (hD : ∀ i < n, Integrable (D (t i)) Q) :
    (fixedFlows t c n : Contract ι).value Q D X
      = (fixedFlows t c n : Contract ι).value Q (fun s _ ↦ zeroCurve Q D s) X := by
  rw [value_fixedFlows X t c n hD, value_fixedFlows_deterministic]

/-- A closed-form zero curve prices a fixed schedule: if `𝔼_Q[D tᵢ] = P(tᵢ) ≠ 0` at each payment
date, the schedule is worth `∑ P(tᵢ) cᵢ`. Integrability is not assumed: a function whose integral
is nonzero is integrable. -/
theorem value_fixedFlows_of_zeroCurve_eq {Q : Measure Ω} {D : ℝ≥0 → Ω → ℝ}
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) {P : ℝ≥0 → ℝ}
    (hP : ∀ i < n, zeroCurve Q D (t i) = P (t i)) (hP0 : ∀ i < n, P (t i) ≠ 0) :
    (fixedFlows t c n : Contract ι).value Q D X = ∑ i ∈ Finset.range n, P (t i) * c i := by
  rw [value_fixedFlows X t c n fun i hi ↦
    Integrable.of_integral_ne_zero ((hP i hi).trans_ne (hP0 i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hP i (Finset.mem_range.1 hi)]

end MathFinLib.Contracts
