/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Core
public import MathFinLib.Contracts.Claim
public import MathFinLib.Contracts.Instruments.CallPayoff
public import MathFinLib.Contracts.Instruments.FixedIncome
public import Mathlib.Tactic.Module

/-!
# Options, as contracts

The instruments: the European call and put, the cash-or-nothing digital, the forward, the capped
call and the power call, each a `Contract Unit` written in the payoff language of
`Contracts/Core.lean`; the exchange option is a `Contract (Fin 2)` on two underlyings. Nothing here
assumes a model or a pricing measure. What is proved is what the instruments pay, along every
scenario. What follows for their values in every model, through the linearity of
`Contract.value`, is in `Pricing/Parity.lean`, and their prices in a particular model live in that
model's file (`Models/BlackScholes/BlackScholes.lean`).

The capped call is *defined* by composition, as a long call at `K₁` and a short call at `K₂`;
`cappedCall_payoff_eq` is what earns it the name: for `K₁ ≤ K₂` it pays
`min(max(S − K₁, 0), K₂ − K₁)` (`MathFinLib.cappedCall_eq_bull_spread`).

The static parities are statically equivalent contracts (`a ≈ b`, `Contract.setoid`): the call is a
put plus a forward, and an asset-or-nothing call less `K` cash-or-nothing calls; a gap call is an
asset-or-nothing call less `K₁` cash-or-nothing calls; the box spread is `K₂ − K₁` zero-coupon
bonds; the knock-in and the knock-out together are the vanilla. So each contract has the value
of its equivalent in every model (`Contract.value_eq_of_equiv`); splitting that value over the
legs needs only their integrability (`Pricing/Parity.lean`).

## Main definitions

* `europeanCallPayoff`, `europeanPutPayoff` — the call's and the put's payoff on their own.
* `europeanCall`, `europeanPut`, `digitalCall`, `forward` — the single-maturity instruments.
* `cappedCall` — a long `europeanCall K₁ T` combined with a short `europeanCall K₂ T`.
* `powerCall` — the call on `S_T ^ a`, the power being the payoff language's `rpow` node.
* `geomAsianCall` — the call on the geometric average of the underlying over `n` dates, from
  `Payoff.obsProd` and `rpow` at `1/n`.
* `assetOrNothingCall`, `gapCall` — the digitals that pay the underlying, and `S_T − K₁`, when
  `S_T > K`.
* `straddle`, `strangle`, `butterfly`, `boxSpread` — the static combinations of calls and puts.
* `upAndIn`, `upAndOut` — the discretely monitored up-and-in knock-in and up-and-out knock-out on a
  payoff `f`, from the running maximum `Payoff.obsMax` and `indicatorLt`.
* `ContinuousDownOutCall` — a call payment conditional on staying above a barrier throughout
  the option's life.
* `chooser` — the chooser option as the static portfolio of a call and a put at the chooser date.
* `forwardStartCall` — the call whose strike is set at a reset date `t₁` as the multiple `α` of the
  then-observed price, paying `max (S_T − α S_{t₁}) 0` at `T`.
* `exchangeOption` — pays `max (S¹_T − S²_T) 0`.
* `callOnMax`, `callOnMin` — the calls on the maximum and on the minimum of two underlyings.

## Main results

* `europeanCall_equiv_put_add_forward` — a call is a put plus a forward.
* `gapCall_equiv_assetOrNothing_sub_digital`, `europeanCall_equiv_assetOrNothing_sub_digital` — a
  gap call, and a call, is an asset-or-nothing call less cash-or-nothing calls.
* `straddle_equiv` — a straddle pays the distance `max (S_T − K) (K − S_T)` to its strike.
* `strangle_equiv` — for `K₁ ≤ K₂` a strangle pays the distance from `S_T` to the band `[K₁, K₂]`.
* `boxSpread_equiv`, `mk_boxSpread` — a box spread is `K₂ − K₁` zero-coupon bonds: put–call parity
  at `K₁` less put–call parity at `K₂`, as an identity in the module of contracts up to static
  equivalence.
* `upAndIn_add_upAndOut_equiv` — the knock-in and the knock-out together are the vanilla.
* `pathPV_butterfly_nonneg` — a butterfly pays a nonnegative amount on every path.
* `cappedCall_payoff_eq` — for `K₁ ≤ K₂`, `cappedCall K₁ K₂ T` pays the capped payoff.
* `eval_upAndInPayoff` — the knock-in pays `f` exactly on the scenarios observed at or above the
  barrier at a monitoring date.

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

Compositional contract construction — building an instrument from simpler ones
and pricing it by composition — is the core of Bilokon's DSL and of Peyton
Jones, Eber and Seward before him; what is added here is that the composition
is priced through the library's own closed forms rather than left as a
denotational identity.

No code is copied from `lean_contracts`; every definition and proof here is
written for this library. See `docs/specs/2026-08-16-contracts-tower-design.md`
§6 for the full credit line.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 12.3

## Tags

European option, digital option, capped call, chooser option, forward-start option, power call,
exchange option, geometric Asian, barrier option, knock-in, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The European call payoff `max (S_T - K) 0`, on its own so that every consumer builds against
the same term rather than re-spelling it. -/
noncomputable def europeanCallPayoff (K : ℝ) (T : ℝ≥0) : Payoff Unit :=
  (Payoff.obs () T).call K

/-- The reified European call: pays `max (S_T - K) 0` at maturity `T`. -/
noncomputable def europeanCall (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (europeanCallPayoff K T)

/-- The European put payoff `max (K - S_T) 0`. As a family in `T` it is the exercise right of the
American put (`Market.americanPrice`). -/
noncomputable def europeanPutPayoff (K : ℝ) (T : ℝ≥0) : Payoff Unit :=
  (Payoff.obs () T).put K

/-- The reified European put: pays `max (K - S_T) 0` at maturity `T`. -/
noncomputable def europeanPut (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (europeanPutPayoff K T)

/-- The reified cash-or-nothing digital call: pays `1` at maturity `T` iff `S_T > K`. -/
noncomputable def digitalCall (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.indicatorLt (.const K) (.obs () T))

/-- The reified power call: pays `max (S_T ^ a - K) 0` at maturity `T`, the power being the
payoff language's `rpow` node at the natural exponent `a`. -/
noncomputable def powerCall (a : ℕ) (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (.rpow (.obs () T) a) (.const K)) (.const 0))

/-- The product of the observations of underlying `i` at the dates `ts`, built from `Payoff.mul`. -/
def Payoff.obsProd {ι : Type*} (i : ι) : List ℝ≥0 → Payoff ι
  | [] => .const 1
  | t :: ts => .mul (.obs i t) (obsProd i ts)

/-- Evaluating `Payoff.obsProd` is the product of the observed values. -/
theorem Payoff.eval_obsProd {ι : Type*} (s : Scenario ι) (i : ι) (ts : List ℝ≥0) :
    (Payoff.obsProd i ts).eval s = (ts.map (s i)).prod := by
  induction ts with
  | nil => simp [Payoff.obsProd, Payoff.eval]
  | cons t ts ih => simp [Payoff.obsProd, Payoff.eval, ih]

/-- The running maximum of the observations of underlying `i` at the dates `t :: ts`, built from
`Payoff.max`. -/
def Payoff.obsMax {ι : Type*} (i : ι) (t : ℝ≥0) : List ℝ≥0 → Payoff ι
  | [] => .obs i t
  | s :: ts => .max (.obs i s) (obsMax i t ts)

/-- The running maximum reaches a level exactly when one of the observations does. -/
theorem Payoff.le_eval_obsMax_iff {ι : Type*} (sc : Scenario ι) (i : ι) (t : ℝ≥0)
    (ts : List ℝ≥0) (B : ℝ) : B ≤ (Payoff.obsMax i t ts).eval sc ↔ ∃ τ ∈ t :: ts, B ≤ sc i τ := by
  induction ts with
  | nil => simp [Payoff.obsMax, Payoff.eval]
  | cons s ts ih =>
    simp only [Payoff.obsMax, Payoff.eval, le_max_iff, ih]
    constructor
    · rintro (h | ⟨τ, hτ, h⟩)
      · exact ⟨s, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · rcases List.mem_cons.1 hτ with rfl | hτ
        · exact ⟨_, List.mem_cons_self, h⟩
        · exact ⟨τ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hτ), h⟩
    · rintro ⟨τ, hτ, h⟩
      rcases List.mem_cons.1 hτ with rfl | hτ
      · exact Or.inr ⟨_, List.mem_cons_self, h⟩
      · rcases List.mem_cons.1 hτ with rfl | hτ
        · exact Or.inl h
        · exact Or.inr ⟨τ, List.mem_cons_of_mem _ hτ, h⟩

/-- The payoff of the up-and-in knock-in on `f`: `f` when underlying `i` is observed at or above
the barrier `B` at one of the monitoring dates `T :: ts`, and `0` otherwise. -/
noncomputable def upAndInPayoff {ι : Type*} (B : ℝ) (f : Payoff ι) (i : ι) (T : ℝ≥0)
    (ts : List ℝ≥0) : Payoff ι :=
  .mul (.sub (.const 1) (.indicatorLt (.obsMax i T ts) (.const B))) f

/-- The reified discretely monitored up-and-in knock-in: pays `f` at `T` if underlying `i` has
been observed at or above the barrier `B` at one of the monitoring dates `T :: ts`. -/
noncomputable def upAndIn {ι : Type*} (B : ℝ) (f : Payoff ι) (i : ι) (T : ℝ≥0)
    (ts : List ℝ≥0) : Contract ι :=
  .pay T (upAndInPayoff B f i T ts)

/-- **The knock-in pays `f` on the paths that reach the barrier.** -/
theorem eval_upAndInPayoff {ι : Type*} (sc : Scenario ι) (B : ℝ) (f : Payoff ι) (i : ι)
    (T : ℝ≥0) (ts : List ℝ≥0) :
    (upAndInPayoff B f i T ts).eval sc
      = if ∃ τ ∈ T :: ts, B ≤ sc i τ then f.eval sc else 0 := by
  split_ifs with h
  · have hB : ¬ (Payoff.obsMax i T ts).eval sc < B :=
      not_lt.2 ((Payoff.le_eval_obsMax_iff sc i T ts B).2 h)
    simp [upAndInPayoff, Payoff.eval, hB]
  · have hB : (Payoff.obsMax i T ts).eval sc < B :=
      lt_of_not_ge fun h' ↦ h ((Payoff.le_eval_obsMax_iff sc i T ts B).1 h')
    simp [upAndInPayoff, Payoff.eval, hB]

/-- The payoff of the up-and-out knock-out on `f`: `f` when underlying `i` stays below the barrier
`B` at every monitoring date `T :: ts`, and `0` otherwise. -/
noncomputable def upAndOutPayoff {ι : Type*} (B : ℝ) (f : Payoff ι) (i : ι) (T : ℝ≥0)
    (ts : List ℝ≥0) : Payoff ι :=
  .mul (.indicatorLt (.obsMax i T ts) (.const B)) f

/-- The reified discretely monitored up-and-out knock-out: pays `f` at `T` if underlying `i` has
stayed below the barrier `B` at every monitoring date `T :: ts`. -/
noncomputable def upAndOut {ι : Type*} (B : ℝ) (f : Payoff ι) (i : ι) (T : ℝ≥0)
    (ts : List ℝ≥0) : Contract ι :=
  .pay T (upAndOutPayoff B f i T ts)

/-- **The knock-in and the knock-out together are the vanilla**, statically: every path either
reaches the barrier or does not, and pays `f` through exactly one of the two. -/
theorem upAndIn_add_upAndOut_equiv {ι : Type*} (B : ℝ) (f : Payoff ι) (i : ι) (T : ℝ≥0)
    (ts : List ℝ≥0) : (upAndIn B f i T ts).both (upAndOut B f i T ts) ≈ .pay T f :=
  fun D s ↦ by
    simp only [upAndIn, upAndInPayoff, upAndOut, upAndOutPayoff, Contract.pathPV_both,
      Contract.pathPV_pay, Payoff.eval]
    ring

/-- A call knocked out when the underlying reaches or crosses the lower barrier by maturity. -/
structure ContinuousDownOutCall where
  /-- The exercise strike. -/
  strike : ℝ
  /-- The lower knock-out barrier. -/
  barrier : ℝ
  /-- The last monitoring date and the call's payment date. -/
  maturity : ℝ≥0

noncomputable instance : HasCashflows Unit ContinuousDownOutCall where
  cashflows c s := by
    classical
    exact [(c.maturity, if ∃ t ≤ c.maturity, s () t ≤ c.barrier then 0
      else (europeanCallPayoff c.strike c.maturity).eval s)]

/-- The discount applies to the call's payment on the paths surviving to maturity. -/
theorem ContinuousDownOutCall.pathPV_eq (c : ContinuousDownOutCall) (D : ℝ≥0 → ℝ)
    (s : Scenario Unit) : HasCashflows.pathPV D s c = D c.maturity *
      {t : Scenario Unit | ∃ u ≤ c.maturity, t () u ≤ c.barrier}ᶜ.indicator
        (fun path ↦ max (path () c.maturity - c.strike) 0) s := by
  classical
  simp only [HasCashflows.pathPV, HasCashflows.cashflows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, europeanCallPayoff, Payoff.eval, Set.indicator_apply,
    Set.mem_compl_iff, Set.mem_ofPred_eq]
  split_ifs <;> simp_all

/-- The reified geometric-average Asian call over the `n` averaging dates `τ`: pays
`max ((∏ᵢ S_{τᵢ}) ^ (1/n) - K) 0` at maturity `T`, the geometric average being `Payoff.obsProd`
under the `rpow` node at the exponent `1/n`. -/
noncomputable def geomAsianCall (K : ℝ) (T : ℝ≥0) {n : ℕ} (τ : Fin n → ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (.rpow (.obsProd () (List.ofFn τ)) (n : ℝ≥0)⁻¹) (.const K)) (.const 0))

/-- The reified simple chooser option, by static replication. At the chooser date `t₁ ≤ T` the
holder takes the more valuable of the call and the put, `max (C_{t₁}, P_{t₁})`; put–call parity at
`t₁` (`MathFinLib.chooserPayoff_decompose_BS`) writes that as
`C_{t₁} + max (K e^{−r(T−t₁)} − S_{t₁}, 0)`. The first term is what a call struck at `K` maturing at
`T` is worth at `t₁`, the second pays at `t₁`, so the chooser is the call at `K, T` together with a
put maturing at `t₁` struck at `K e^{−r(T−t₁)}`. The payoff language has no node for the conditional
value at `t₁`, so this is the replicating portfolio, not the holder's choice written as a payoff;
the rate `r` enters only through the put's strike. -/
noncomputable def chooser (K r : ℝ) (T t₁ : ℝ≥0) : Contract Unit :=
  .both (europeanCall K T) (europeanPut (K * Real.exp (-(r * ((T : ℝ) - t₁)))) t₁)

/-- The reified forward-start call: the strike is set at the reset date `t₁` as the multiple
`α` of the then-observed price, and the call pays `max (S_T - α * S_{t₁}) 0` at the maturity
`T ≥ t₁`. -/
noncomputable def forwardStartCall (α : ℝ) (t₁ T : ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (.obs () T) (.mul (.const α) (.obs () t₁))) (.const 0))

/-- The reified exchange option (Margrabe) on two underlyings indexed by `Fin 2`: pays
`max (S¹_T - S²_T) 0` at maturity `T`. -/
noncomputable def exchangeOption (T : ℝ≥0) : Contract (Fin 2) :=
  .pay T (.max (.sub (.obs 0 T) (.obs 1 T)) (.const 0))

/-- The reified call on the maximum of two underlyings indexed by `Fin 2` (Stulz): pays
`max (max (S¹_T, S²_T) − K) 0` at maturity `T`. -/
noncomputable def callOnMax (K : ℝ) (T : ℝ≥0) : Contract (Fin 2) :=
  .pay T (.max (.sub (.max (.obs 0 T) (.obs 1 T)) (.const K)) (.const 0))

/-- The reified call on the minimum of two underlyings indexed by `Fin 2` (Stulz): pays
`max (min (S¹_T, S²_T) − K) 0` at maturity `T`. -/
noncomputable def callOnMin (K : ℝ) (T : ℝ≥0) : Contract (Fin 2) :=
  .pay T (.max (.sub (.min (.obs 0 T) (.obs 1 T)) (.const K)) (.const 0))

/-- The reified forward struck at `K`: pays `S_T − K` at maturity `T`. -/
noncomputable def forward (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.sub (.obs () T) (.const K))

/-- A capped call struck at `K₁` and capped at `K₂`, built as a long call at `K₁` and a
short call at `K₂`. `cappedCall_payoff_eq` proves this composed object really does pay
`min (max (S - K₁) 0) (K₂ - K₁)`. -/
noncomputable def cappedCall (K₁ K₂ : ℝ) (T : ℝ≥0) : Contract Unit :=
  .both (europeanCall K₁ T) (.scale (-1) (europeanCall K₂ T))

/-! ### Spreads and combinations -/

/-- The reified **straddle**: a call and a put struck at `K`, both maturing at `T`. -/
noncomputable def straddle (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .both (europeanCall K T) (europeanPut K T)

/-- The reified **strangle**: a put struck at `K₁` and a call struck at `K₂`, both maturing at
`T`. -/
noncomputable def strangle (K₁ K₂ : ℝ) (T : ℝ≥0) : Contract Unit :=
  .both (europeanPut K₁ T) (europeanCall K₂ T)

/-- **A straddle pays the distance to its strike**, `|S_T − K| = max (S_T − K) (K − S_T)`,
statically. -/
theorem straddle_equiv (K : ℝ) (T : ℝ≥0) :
    straddle K T ≈ .pay T (.max (.sub (.obs () T) (.const K)) (.sub (.const K) (.obs () T))) :=
  fun D s ↦ by
    simp only [straddle, europeanCall, europeanCallPayoff, europeanPut, europeanPutPayoff,
      Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval]
    rcases le_total (s () T) K with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h),
        max_eq_right (by linarith : s () T - K ≤ K - s () T)]
      ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h),
        max_eq_left (by linarith : K - s () T ≤ s () T - K)]
      ring

/-- **A strangle pays the distance to its band**, statically: for `K₁ ≤ K₂` the put at `K₁` and
the call at `K₂` pay `max (K₁ − S_T) (max (S_T − K₂) 0)`, the distance from `S_T` to `[K₁, K₂]`,
since at most one of them is in the money. -/
theorem strangle_equiv {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (T : ℝ≥0) :
    strangle K₁ K₂ T ≈ .pay T
      (.max (.sub (.const K₁) (.obs () T)) (.max (.sub (.obs () T) (.const K₂)) (.const 0))) :=
  fun D s ↦ by
    simp only [strangle, europeanCall, europeanCallPayoff, europeanPut, europeanPutPayoff,
      Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, ← mul_add]
    congr 1
    simp only [max_def]
    split_ifs <;> linarith

/-- The reified **butterfly** centred at `K` with wings `h`: long a call at `K − h` and a call at
`K + h`, short two calls at `K`, all maturing at `T`. -/
noncomputable def butterfly (K h : ℝ) (T : ℝ≥0) : Contract Unit :=
  .both (.both (europeanCall (K - h) T) (europeanCall (K + h) T)) (.scale (-2) (europeanCall K T))

/-- **A butterfly pays a nonnegative amount**, along every scenario under a discount that is
nonnegative at its maturity, whatever the sign of its wing `h`: what it pays is the second
difference of the convex call payoff (`butterfly_payoff_nonneg`). -/
theorem pathPV_butterfly_nonneg {D : ℝ≥0 → ℝ} {T : ℝ≥0} (hD : 0 ≤ D T)
    (s : Scenario Unit) (K h : ℝ) : 0 ≤ (butterfly K h T).pathPV D s := by
  have hb := butterfly_payoff_nonneg (s () T) (K - h) (K + h)
  rw [show (K - h + (K + h)) / 2 = K by ring] at hb
  simp only [butterfly, europeanCall, europeanCallPayoff, Contract.pathPV_both,
    Contract.pathPV_scale, Contract.pathPV_pay, Payoff.eval]
  exact (mul_nonneg hD hb).trans_eq (by ring)

/-- The reified **box spread** on the strikes `K₁` and `K₂`: the bull call spread (`cappedCall`,
long the call at `K₁` and short the call at `K₂`) and the bear put spread (long the put at `K₂`
and short the put at `K₁`), all maturing at `T`. -/
noncomputable def boxSpread (K₁ K₂ : ℝ) (T : ℝ≥0) : Contract Unit :=
  .both (cappedCall K₁ K₂ T) (.both (europeanPut K₂ T) (.scale (-1) (europeanPut K₁ T)))

/-- **The capped call really pays the capped payoff.** For `K₁ ≤ K₂`, `cappedCall K₁ K₂ T`,
the composed long-call/short-call contract, pays exactly `min(max(S − K₁, 0), K₂ − K₁)` along
any scenario — the identity `MathFinLib.cappedCall_eq_bull_spread` transported from a pointwise
real equation to the contract's own `pathPV`. This is what earns the definition its name. -/
theorem cappedCall_payoff_eq {K₁ K₂ : ℝ} (h : K₁ ≤ K₂) {T : ℝ≥0}
    (s : Scenario Unit) :
    (cappedCall K₁ K₂ T).pathPV (fun _ ↦ 1) s
      = min (max (s () T - K₁) 0) (K₂ - K₁) := by
  simp only [cappedCall, Contract.pathPV, Contract.cashflows, europeanCall, europeanCallPayoff,
    Payoff.eval, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, one_mul, add_zero]
  linarith [MathFinLib.cappedCall_eq_bull_spread (s () T) K₁ K₂ h]

/-- **A call is a put plus a forward**, statically: along any scenario and for any discount, the
call struck at `K` pays what the put struck at `K` and the forward struck at `K` pay together,
`max (S_T − K) 0 = max (K − S_T) 0 + (S_T − K)`. No model is involved. It is put–call parity on the
observable `S_T` (`Contract.pay_call_equiv`). -/
theorem europeanCall_equiv_put_add_forward (K : ℝ) (T : ℝ≥0) :
    europeanCall K T ≈ (europeanPut K T).both (forward K T) :=
  Contract.pay_call_equiv T (.obs () T) K

/-- Put–call parity in the module of contracts up to static equivalence: the class of the call is
the class of the put plus the class of the forward. -/
theorem mk_europeanCall (K : ℝ) (T : ℝ≥0) :
    Contract.Static.mk (europeanCall K T)
      = Contract.Static.mk (europeanPut K T) + Contract.Static.mk (forward K T) :=
  Contract.Static.mk_eq_mk.2 (europeanCall_equiv_put_add_forward K T)

/-- The forwards at two strikes differ by the strike gap in zero-coupon bonds, in the module of
contracts up to static equivalence. -/
theorem mk_forward_sub_forward (K₁ K₂ : ℝ) (T : ℝ≥0) :
    Contract.Static.mk (forward K₁ T) - Contract.Static.mk (forward K₂ T)
      = (K₂ - K₁) • Contract.Static.mk (zeroCouponBond T : Contract Unit) := by
  apply Contract.Static.pvₗ_injective
  funext D s
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Contract.Static.pvₗ_mk, forward, Contract.pathPV_pay, pathPV_zeroCouponBond, Payoff.eval]
  ring

/-- **A box spread is `K₂ − K₁` zero-coupon bonds**, as an identity in the module of contracts up to
static equivalence: put–call parity at `K₁` less put–call parity at `K₂` (`mk_europeanCall`), the
puts cancelling against the capped call's calls, leaves the forwards' difference
(`mk_forward_sub_forward`). -/
theorem mk_boxSpread (K₁ K₂ : ℝ) (T : ℝ≥0) :
    Contract.Static.mk (boxSpread K₁ K₂ T)
      = (K₂ - K₁) • Contract.Static.mk (zeroCouponBond T : Contract Unit) := by
  rw [← mk_forward_sub_forward]
  simp only [boxSpread, cappedCall, Contract.Static.mk_both, Contract.Static.mk_scale,
    mk_europeanCall]
  module

/-- **A box spread is `K₂ − K₁` zero-coupon bonds**, statically. -/
theorem boxSpread_equiv (K₁ K₂ : ℝ) (T : ℝ≥0) :
    boxSpread K₁ K₂ T ≈ (zeroCouponBond T).scale (K₂ - K₁) :=
  Contract.Static.mk_eq_mk.1 (by rw [Contract.Static.mk_scale]; exact mk_boxSpread K₁ K₂ T)

/-! ### Digitals -/

/-- The reified **asset-or-nothing call**: pays the underlying `S_T` at maturity `T` iff
`S_T > K`. -/
noncomputable def assetOrNothingCall (K : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.mul (.obs () T) (.indicatorLt (.const K) (.obs () T)))

/-- The reified **gap call**: pays `S_T − K₁` at maturity `T` iff `S_T > K₂`. The strike `K₁` that
sets the amount differs from the trigger `K₂`. -/
noncomputable def gapCall (K₁ K₂ : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.mul (.sub (.obs () T) (.const K₁)) (.indicatorLt (.const K₂) (.obs () T)))

/-- **A gap call is an asset-or-nothing call less `K₁` cash-or-nothing calls**, statically:
`(S_T − K₁) 1{S_T > K₂} = S_T 1{S_T > K₂} − K₁ 1{S_T > K₂}`. -/
theorem gapCall_equiv_assetOrNothing_sub_digital (K₁ K₂ : ℝ) (T : ℝ≥0) :
    gapCall K₁ K₂ T ≈ (assetOrNothingCall K₂ T).both ((digitalCall K₂ T).scale (-K₁)) :=
  fun D s ↦ by
    simp only [gapCall, assetOrNothingCall, digitalCall, Contract.pathPV_both,
      Contract.pathPV_scale, Contract.pathPV_pay, Payoff.eval]
    ring

/-- **The gap call triggered at its own strike is the call**:
`(S_T − K) 1{S_T > K} = (S_T − K)⁺`. -/
theorem gapCall_self_equiv (K : ℝ) (T : ℝ≥0) : gapCall K K T ≈ europeanCall K T := fun D s ↦ by
  simp only [gapCall, europeanCall, europeanCallPayoff, Contract.pathPV_pay, Payoff.eval]
  rcases lt_or_ge K (s () T) with h | h
  · simp [h, max_eq_left (sub_nonneg.2 h.le)]
  · simp [not_lt.2 h, max_eq_right (sub_nonpos.2 h)]

/-- **A call is an asset-or-nothing call less `K` cash-or-nothing calls**, statically:
`(S_T − K)⁺ = S_T 1{S_T > K} − K 1{S_T > K}`, the gap call at its own strike. -/
theorem europeanCall_equiv_assetOrNothing_sub_digital (K : ℝ) (T : ℝ≥0) :
    europeanCall K T ≈ (assetOrNothingCall K T).both ((digitalCall K T).scale (-K)) :=
  Setoid.trans (Setoid.symm (gapCall_self_equiv K T))
    (gapCall_equiv_assetOrNothing_sub_digital K K T)

end MathFinLib.Contracts
