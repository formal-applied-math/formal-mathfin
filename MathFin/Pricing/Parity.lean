/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Pricing.Value
public import MathFin.Contracts.Instruments.Options

/-!
# The forward, put–call parity and the static parities in every model

`Contracts/Instruments/Options.lean` proves that a call is statically a put plus a forward
(`mk_europeanCall`), so in every model the call's value is the put's plus the
forward's (`Contract.value_eq_of_equiv`, `Contract.value_both`). This file prices the
forward without choosing a model. Only one fact about the model is used: the discounted
underlying at maturity is integrable with mean `S₀`. Then the forward struck at `K` is worth
`S₀ − K D(T)` (`value_forward_of_integral`), and the call is worth the put plus
`S₀ − K D(T)` (`value_europeanCall_sub_put_of_integral`). The put's integrability comes from
the underlying's.

That fact holds in every model whose discounted price `t ↦ D(t) X(t)` is a `Q`-martingale
starting from the constant `S₀`, with `D(0) = 1` (`integral_discounted_of_martingale`). This is
the risk-neutral condition of `IsEMM`, which asks for the martingale and also
for `Q ≈ P`; only the martingale is needed here. In that case neither the forward nor the
parity takes an integrability hypothesis (`value_forward_of_martingale`,
`value_europeanCall_sub_put_of_martingale`).

The Black–Scholes forward (`BlackScholes.value_forward`) is an instance of the first form.

## Main results

* `value_forward_of_integral`, `value_forward_of_martingale` — the forward is worth `S₀ − K D(T)`.
* `value_europeanCall_sub_put_of_integral`, `value_europeanCall_sub_put_of_martingale` —
  call minus put is `S₀ − K D(T)`.
* `integral_call_sub_put` — the same payoff identity integrated against any law: the one proof
  that the model files' parities (`jumpDiffusionCallPrice_eq`) instantiate.
* `value_boxSpread` — a box spread is worth `K₂ − K₁` zero-coupon bonds, in every model, with no
  hypothesis.
* `value_europeanCall_eq_assetOrNothing_sub_digital`, `value_upAndIn_add_upAndOut` — the call is an
  asset-or-nothing call less `K` digitals, and knock-in plus knock-out is the vanilla, in every
  model where the legs are integrable.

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
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 11; ch. 5; ch. 12; ch. 26
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]
* [E. Reiner and M. Rubinstein, *Breaking down the barriers*][ReinerRubinstein1991]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], Section
  5.6.2
* [Stoll, *The relationship between put and call option prices*][Stoll1969]

## Tags

put–call parity, forward price, risk-neutral pricing, discounted martingale, model-free pricing,
call minus put, static parity, box spread, asset-or-nothing call, knock-in knock-out parity,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFin.Contracts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {D : ℝ≥0 → ℝ}
  {X : Unit → ℝ≥0 → Ω → ℝ} {S₀ K : ℝ} {T : ℝ≥0}

/-- The forward's discounted payoff is integrable whenever the discounted underlying is. -/
theorem integrable_forward_pathPV [IsFiniteMeasure Q]
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) :
    Integrable (fun ω ↦ (forward K T).pathPV D (scenarioAt X ω)) Q := by
  simp only [forward, Contract.pathPV, Contract.cashflows, Payoff.eval, scenarioAt,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_sub]
  exact hX.sub (integrable_const _)

/-- If the discounted underlying is integrable and the discount factor is nonzero, so is the
underlying. -/
theorem integrable_of_integrable_discount_mul (hX : Integrable (fun ω ↦ D T * X () T ω) Q)
    (hD : D T ≠ 0) : Integrable (X () T) Q := by
  simpa [← mul_assoc, inv_mul_cancel₀ hD] using hX.const_mul (D T)⁻¹

/-- The put's discounted payoff is integrable whenever the discounted underlying is. -/
theorem integrable_europeanPut_pathPV [IsFiniteMeasure Q]
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) :
    Integrable (fun ω ↦ (europeanPut K T).pathPV D (scenarioAt X ω)) Q := by
  simp only [europeanPut, europeanPutPayoff, Contract.pathPV, Contract.cashflows, Payoff.eval,
    scenarioAt,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases eq_or_ne (D T) 0 with hD | hD
  · simp [hD]
  · exact ((integrable_const K).sub
      (integrable_of_integrable_discount_mul hX hD)).pos_part.const_mul _

/-- The call's discounted payoff is integrable whenever the discounted underlying is. -/
theorem integrable_europeanCall_pathPV [IsFiniteMeasure Q]
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) :
    Integrable (fun ω ↦ (europeanCall K T).pathPV D (scenarioAt X ω)) Q := by
  simp only [europeanCall, europeanCallPayoff, Contract.pathPV, Contract.cashflows, Payoff.eval,
    scenarioAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases eq_or_ne (D T) 0 with hD | hD
  · simp [hD]
  · exact ((integrable_of_integrable_discount_mul hX hD).sub
      (integrable_const K)).pos_part.const_mul _

/-- **The forward's value in any model** in which the discounted underlying at `T` is integrable
with mean `S₀`: the forward struck at `K` is worth `S₀ − K D(T)`. -/
theorem value_forward_of_integral [IsProbabilityMeasure Q]
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) (hS₀ : ∫ ω, D T * X () T ω ∂Q = S₀) :
    (forward K T).value Q (fun t _ ↦ D t) X = S₀ - K * D T := by
  rw [forward, Contract.value_pay]
  simp only [Payoff.eval, scenarioAt, mul_sub]
  rw [integral_sub hX (integrable_const _), hS₀, integral_const, probReal_univ, one_smul]
  ring

/-- **Put–call parity, in any model.** For any measure, deflator and model, if the put's and the
forward's deflated payoffs are integrable, the call is worth the put plus the forward: the call
is statically the put plus the forward (`mk_europeanCall`), so it has their
combination's value (`Contract.value_eq_of_equiv`), which splits over the integrable legs. -/
theorem value_europeanCall_eq_put_add_forward (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : Unit → ℝ≥0 → Ω → ℝ) {K : ℝ} {T : ℝ≥0}
    (hput : Integrable (fun ω ↦ (europeanPut K T).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hfwd : Integrable (fun ω ↦ (forward K T).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q) :
    (europeanCall K T).value Q D X = (europeanPut K T).value Q D X + (forward K T).value Q D X := by
  have h : europeanCall K T ≈ (europeanPut K T).both (forward K T) :=
    Contract.Static.mk_eq_mk.1 (by
      rw [Contract.Static.mk_both]
      exact mk_europeanCall K T)
  rw [Contract.value_eq_of_equiv h, Contract.value_both _ _ _ _ _ hput hfwd]

/-- **Put–call parity in closed form, in any model** in which the discounted underlying at `T`
is integrable with mean `S₀`: `C − P = S₀ − K D(T)`. No integrability of either option is
assumed; the put's follows from the underlying's. -/
theorem value_europeanCall_sub_put_of_integral [IsProbabilityMeasure Q]
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) (hS₀ : ∫ ω, D T * X () T ω ∂Q = S₀) :
    (europeanCall K T).value Q (fun t _ ↦ D t) X - (europeanPut K T).value Q (fun t _ ↦ D t) X
      = S₀ - K * D T := by
  rw [value_europeanCall_eq_put_add_forward Q (fun t _ ↦ D t) X (integrable_europeanPut_pathPV hX)
    (integrable_forward_pathPV hX), value_forward_of_integral hX hS₀]
  ring

/-- **The payoff identity of put–call parity, integrated.** For any probability measure and any
integrable underlying `f`, the discounted call payoff minus the discounted put payoff integrates to
`c (∫ f − K)`: pointwise `(f − K)⁺ − (K − f)⁺ = f − K`
(`max_zero_sub_max_neg_zero_eq_self`). It is the model-free parity at the level of laws, which
`value_europeanCall_sub_put_of_integral` states for contract values. -/
theorem integral_call_sub_put {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (c K : ℝ) :
    ∫ ω, c * max (f ω - K) 0 ∂μ - ∫ ω, c * max (K - f ω) 0 ∂μ = c * (∫ ω, f ω ∂μ - K) := by
  have hc : Integrable (fun ω ↦ c * max (f ω - K) 0) μ :=
    (hf.sub (integrable_const K)).pos_part.const_mul c
  have hp : Integrable (fun ω ↦ c * max (K - f ω) 0) μ :=
    ((integrable_const K).sub hf).pos_part.const_mul c
  rw [← integral_sub hc hp]
  have h (ω : Ω) : c * max (f ω - K) 0 - c * max (K - f ω) 0 = c * (f ω - K) := by
    have hx := max_zero_sub_max_neg_zero_eq_self (f ω - K)
    rw [neg_sub] at hx
    linear_combination c * hx
  rw [integral_congr_ae (ae_of_all _ h), integral_const_mul, integral_sub hf (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-! ### The other static parities, in every model -/

/-- **A box spread is worth `K₂ − K₁` zero-coupon bonds**, under every measure, deflator and
model: the equality of values needs no hypothesis, since the box is statically `K₂ − K₁` bonds
(`mk_boxSpread`) and `value` is homogeneous unconditionally. Each side is a price when the
deflator at `T` is integrable under a pricing measure; otherwise both are the same junk value. -/
theorem value_boxSpread (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ) (X : Unit → ℝ≥0 → Ω → ℝ)
    (K₁ K₂ : ℝ) (T : ℝ≥0) :
    (boxSpread K₁ K₂ T).value Q D X
      = (K₂ - K₁) * (zeroCouponBond T : Contract Unit).value Q D X := by
  have h : boxSpread K₁ K₂ T ≈ (zeroCouponBond T).scale (K₂ - K₁) :=
    Contract.Static.mk_eq_mk.1 (by rw [Contract.Static.mk_scale]; exact mk_boxSpread K₁ K₂ T)
  rw [Contract.value_eq_of_equiv h, Contract.value_scale]

/-- **A call is an asset-or-nothing call less `K` cash-or-nothing calls**, in every model where
the two digitals' deflated payoffs are integrable (`europeanCall_equiv_assetOrNothing_sub_digital`).
-/
theorem value_europeanCall_eq_assetOrNothing_sub_digital (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : Unit → ℝ≥0 → Ω → ℝ)
    (haon : Integrable
      (fun ω ↦ (assetOrNothingCall K T).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hdig : Integrable (fun ω ↦ (digitalCall K T).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q) :
    (europeanCall K T).value Q D X
      = (assetOrNothingCall K T).value Q D X - K * (digitalCall K T).value Q D X := by
  rw [Contract.value_eq_of_equiv (europeanCall_equiv_assetOrNothing_sub_digital K T),
    Contract.value_both Q D X _ ((digitalCall K T).scale (-K)) haon
      (by simpa only [Contract.pathPV_scale] using hdig.const_mul (-K)),
    Contract.value_scale]
  ring

/-- **Knock-in plus knock-out is the vanilla**, in every model where the knock-in and the
knock-out are integrable (`upAndIn_add_upAndOut_equiv`). The measure-level form for an abstract
barrier event is `knockIn_add_knockOut_eq_vanilla`. -/
theorem value_upAndIn_add_upAndOut {ι : Type*} (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (B : ℝ) (f : Payoff ι) (i : ι) (T : ℝ≥0) (ts : List ℝ≥0)
    (hin : Integrable
      (fun ω ↦ (upAndIn B f i T ts).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q)
    (hout : Integrable
      (fun ω ↦ (upAndOut B f i T ts).pathPV (fun t ↦ D t ω) (scenarioAt X ω)) Q) :
    (upAndIn B f i T ts).value Q D X + (upAndOut B f i T ts).value Q D X
      = (Contract.pay T f).value Q D X := by
  rw [← Contract.value_both _ _ _ _ _ hin hout,
    Contract.value_eq_of_equiv (upAndIn_add_upAndOut_equiv B f i T ts)]

variable {𝓕 : Filtration ℝ≥0 mΩ}

/-- **A martingale keeps its starting mean.** If the discounted price `t ↦ D(t) X(t)` is a
`Q`-martingale, `D(0) = 1` and the price starts at the constant `S₀`, then the discounted price
at every `T` has mean `S₀`. -/
theorem integral_discounted_of_martingale [IsProbabilityMeasure Q]
    (hM : Martingale (fun t ω ↦ D t * X () t ω) 𝓕 Q) (hD₀ : D 0 = 1)
    (hX₀ : ∀ ω, X () 0 ω = S₀) (T : ℝ≥0) :
    ∫ ω, D T * X () T ω ∂Q = S₀ := by
  rw [← integral_condExp (𝓕.le 0), integral_congr_ae (hM.condExp_ae_eq (zero_le (a := T)))]
  simp [hD₀, hX₀]

/-- **The forward's value in any risk-neutral model.** If the discounted price is a
`Q`-martingale starting from `S₀`, with `D(0) = 1`, the forward struck at `K` is worth
`S₀ − K D(T)`. -/
theorem value_forward_of_martingale [IsProbabilityMeasure Q]
    (hM : Martingale (fun t ω ↦ D t * X () t ω) 𝓕 Q) (hD₀ : D 0 = 1)
    (hX₀ : ∀ ω, X () 0 ω = S₀) :
    (forward K T).value Q (fun t _ ↦ D t) X = S₀ - K * D T :=
  value_forward_of_integral (hM.integrable T) (integral_discounted_of_martingale hM hD₀ hX₀ T)

/-- **Put–call parity in every risk-neutral model**, with no integrability hypotheses. If the
discounted price is a `Q`-martingale starting from `S₀`, with `D(0) = 1`, then
`C − P = S₀ − K D(T)`. -/
theorem value_europeanCall_sub_put_of_martingale [IsProbabilityMeasure Q]
    (hM : Martingale (fun t ω ↦ D t * X () t ω) 𝓕 Q) (hD₀ : D 0 = 1)
    (hX₀ : ∀ ω, X () 0 ω = S₀) :
    (europeanCall K T).value Q (fun t _ ↦ D t) X - (europeanPut K T).value Q (fun t _ ↦ D t) X
      = S₀ - K * D T :=
  value_europeanCall_sub_put_of_integral (hM.integrable T)
    (integral_discounted_of_martingale hM hD₀ hX₀ T)

end MathFin.Contracts
