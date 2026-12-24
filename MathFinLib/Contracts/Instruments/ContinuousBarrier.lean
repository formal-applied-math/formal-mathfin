/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Contracts.Instruments.Options

/-!
# Claims with a continuously monitored barrier

A terminal claim on one underlying that is switched on (**knock-in**) or switched off
(**knock-out**) when the underlying reaches a barrier `H` at some time of the monitoring window
`[0, t₁]`. A **down** barrier is reached when the underlying is at or below `H`, an **up** barrier
when it is at or above `H`; touching counts. The payment is made at the maturity `T ≥ t₁`. With
`t₁ = T` the barrier is monitored over the whole life, with `t₁ < T` it is a partial-time barrier
with a start window.

Nothing here assumes a model. The `Contract` syntax reads finitely many dates, so these claims are
instances of `HasCashflows`, as `TerminalClaim` and `ContinuousDownOutCall` are. The Black–Scholes
prices are in `Models/BlackScholes/BarrierClaimPrice.lean`.

## Main definitions

* `BarrierDirection` (`down`, `up`), with the sign `BarrierDirection.eta` of the closed forms
  (`1` for down, `-1` for up) and `BarrierDirection.Beyond d H x`: the price `x` is at or beyond the
  level `H` in the direction `d`.
* `BarrierEffect`: `knockIn` or `knockOut`.
* `BarrierClaim`: a terminal claim, a direction, an effect, a barrier and a monitoring window that
  ends at or before maturity.
* `BarrierClaim.touched`: the scenarios that reach the barrier in the window;
  `BarrierClaim.alive`: the scenarios on which the claim pays.
* `digitalPayoff`: pays `x ^ n` when `x > K` (call) or `x < K` (put): cash-or-nothing at `n = 0`,
  asset-or-nothing at `n = 1`.
* `BarrierClaim.onAsset`: any payoff of the terminal price with a barrier monitored on `[0, t₁]`.
* `binaryBarrier`: the binary barrier option on `digitalPayoff`, monitored over the whole life.
* `barrierOption`: the call or put with a barrier monitored on `[0, t₁]`. With `t₁ = T` these are
  the eight barrier options, down or up, in or out, call or put.
* `ExDividendClaim`: a claim on the price of an asset with a constant dividend yield, when the
  traded asset reinvests the dividends.

## Main results

* `BarrierClaim.pathPV_eq`: the claim pays its terminal payoff once, on the scenarios `alive`.
* `BarrierClaim.pathPV_knockIn_add_knockOut`: knock-in plus knock-out is the terminal claim.
* `pathPV_barrierOption_eq_continuousDownOutCall`: `ContinuousDownOutCall` is the down-and-out call
  monitored over the whole life.

## References

* [M. Rubinstein and E. Reiner, *Unscrambling the binary code*][RubinsteinReiner1991]
* [R. Heynen and H. Kat, *Partial barrier options*][HeynenKat1994b]
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], 2nd ed., ch. 4

## Tags

barrier option, knock-in, knock-out, continuous monitoring, binary option, partial-time barrier,
MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

/-- The direction in which the underlying reaches a barrier. -/
inductive BarrierDirection
  /-- The underlying falls to the barrier. -/
  | down
  /-- The underlying rises to the barrier. -/
  | up

/-- What reaching the barrier does to the claim. -/
inductive BarrierEffect
  /-- The claim pays only if the barrier has been reached. -/
  | knockIn
  /-- The claim pays only if the barrier has not been reached. -/
  | knockOut

namespace BarrierDirection

/-- The sign `η` of the closed forms: `1` for a down barrier, `-1` for an up barrier. -/
def eta : BarrierDirection → ℝ
  | down => 1
  | up => -1

@[simp] theorem eta_down : down.eta = 1 := rfl

@[simp] theorem eta_up : up.eta = -1 := rfl

/-- The price `x` is at or beyond the level `H` in the direction `d`: `x ≤ H` for `down`, `H ≤ x`
for `up`. -/
def Beyond (d : BarrierDirection) (H x : ℝ) : Prop := d.eta * x ≤ d.eta * H

theorem eta_eq (d : BarrierDirection) : d.eta = 1 ∨ d.eta = -1 := by
  cases d <;> simp [eta]

@[simp] theorem down_beyond {H x : ℝ} : down.Beyond H x ↔ x ≤ H := by simp [Beyond, eta]

@[simp] theorem up_beyond {H x : ℝ} : up.Beyond H x ↔ H ≤ x := by simp [Beyond, eta]

/-- The prices at or beyond a level form a closed set. -/
theorem isClosed_beyond (d : BarrierDirection) (H : ℝ) : IsClosed {x | d.Beyond H x} :=
  isClosed_le (by fun_prop) (by fun_prop)

end BarrierDirection

/-- A terminal claim on one underlying with a barrier monitored continuously on `[0, window]`. The
window ends at or before the maturity: otherwise the payment at maturity would depend on later
prices. -/
structure BarrierClaim extends TerminalClaim Unit where
  /-- The direction in which the barrier is reached. -/
  direction : BarrierDirection
  /-- Whether reaching the barrier switches the claim on or off. -/
  effect : BarrierEffect
  /-- The barrier. -/
  barrier : ℝ
  /-- The last monitoring date. -/
  window : ℝ≥0
  /-- Monitoring ends at or before the payment date. -/
  window_le : window ≤ maturity

namespace BarrierClaim

/-- The scenarios that reach the barrier at a date of the monitoring window. -/
def touched (c : BarrierClaim) : Set (Scenario Unit) :=
  {s | ∃ t ≤ c.window, c.direction.Beyond c.barrier (s () t)}

/-- The scenarios on which the claim pays: those that have reached the barrier for a knock-in, the
others for a knock-out. -/
def alive (c : BarrierClaim) : Set (Scenario Unit) :=
  match c.effect with
  | .knockIn => c.touched
  | .knockOut => c.touchedᶜ

noncomputable instance : HasCashflows Unit BarrierClaim where
  cashflows c s := [(c.maturity, c.alive.indicator (fun s ↦ c.payoff fun i ↦ s i c.maturity) s)]

/-- A barrier claim pays its terminal payoff once, at maturity, on the scenarios `alive`. -/
@[simp] theorem pathPV_eq (c : BarrierClaim) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    HasCashflows.pathPV D s c =
      D c.maturity * c.alive.indicator (fun s ↦ c.payoff fun i ↦ s i c.maturity) s := by
  simp [HasCashflows.pathPV, HasCashflows.cashflows]

/-- A barrier claim reads the scenario up to its maturity only. -/
theorem pathPV_congr (c : BarrierClaim) (D : ℝ≥0 → ℝ) {s s' : Scenario Unit}
    (h : ∀ t ≤ c.maturity, s () t = s' () t) :
    HasCashflows.pathPV D s c = HasCashflows.pathPV D s' c := by
  have ht : s ∈ c.touched ↔ s' ∈ c.touched :=
    exists_congr fun t ↦ and_congr_right fun hu ↦ by rw [h t (hu.trans c.window_le)]
  have ha : s ∈ c.alive ↔ s' ∈ c.alive := by
    unfold alive
    split
    · exact ht
    · exact not_congr ht
  have hv : (fun i ↦ s i c.maturity) = fun i ↦ s' i c.maturity := funext fun _ ↦ h _ le_rfl
  classical
  simp only [pathPV_eq, Set.indicator_apply, ha, hv]

/-- **In–out parity, scenario by scenario.** The knock-in and the knock-out with the same terms are
together the terminal claim. -/
theorem pathPV_knockIn_add_knockOut (c : BarrierClaim) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    HasCashflows.pathPV D s { c with effect := .knockIn } +
      HasCashflows.pathPV D s { c with effect := .knockOut } =
        HasCashflows.pathPV D s c.toTerminalClaim := by
  simp only [pathPV_eq, TerminalClaim.pathPV_eq, ← mul_add]
  exact congrArg _ (congrFun (Set.indicator_self_add_compl c.touched _) s)

/-- The payoff `g (S_T)` at `T`, knocked in or out by a barrier `H` monitored on `[0, t₁]`. -/
def onAsset (d : BarrierDirection) (e : BarrierEffect) (H : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    {t₁ T : ℝ≥0} (h : t₁ ≤ T) : BarrierClaim where
  toTerminalClaim := .onAsset () T g hg
  direction := d
  effect := e
  barrier := H
  window := t₁
  window_le := h

end BarrierClaim

/-- A claim on the price of an asset that pays dividends at the constant yield `yield`. The asset of
the scenario is the traded one, which reinvests its dividends. If it is worth `s_t`, the price
without them is `e^{−yield·t} s_t`, and `claim` reads that price. -/
structure ExDividendClaim (C : Type*) where
  /-- The dividend yield. -/
  yield : ℝ
  /-- The claim on the price without the reinvested dividends. -/
  claim : C

noncomputable instance {C : Type*} [HasCashflows Unit C] :
    HasCashflows Unit (ExDividendClaim C) where
  cashflows c s := HasCashflows.cashflows c.claim fun i t ↦ Real.exp (-c.yield * t) * s i t

/-- An ex-dividend claim is the claim read on the price without the reinvested dividends. -/
theorem ExDividendClaim.pathPV_eq {C : Type*} [HasCashflows Unit C] (q : ℝ) (c : C) (D : ℝ≥0 → ℝ)
    (s : Scenario Unit) :
    HasCashflows.pathPV D s (ExDividendClaim.mk q c) =
      HasCashflows.pathPV D (fun i t ↦ Real.exp (-q * t) * s i t) c := rfl

/-- The side of the strike on which an option is not exercised: `down` for a call, `up` for a put.
The option is exercised exactly when the price is not at or beyond the strike in this direction. -/
def exerciseSide (isCall : Bool) : BarrierDirection := bif isCall then .down else .up

/-- The payoff of a digital option on a power of the underlying: `x ^ n` when `x > K` for a call,
when `x < K` for a put, and `0` otherwise. At `n = 0` it is the cash-or-nothing digital that pays
`1`, at `n = 1` the asset-or-nothing digital. -/
noncomputable def digitalPayoff (isCall : Bool) (n : ℕ) (K : ℝ) : ℝ → ℝ :=
  (bif isCall then Set.Ioi K else Set.Iio K).indicator (· ^ n)

/-- The digital payoff in terms of `exerciseSide`. -/
theorem digitalPayoff_eq_indicator (isCall : Bool) (n : ℕ) (K : ℝ) :
    digitalPayoff isCall n K = {x | ¬ (exerciseSide isCall).Beyond K x}.indicator (· ^ n) := by
  cases isCall <;> simp [digitalPayoff, exerciseSide, Set.Ioi, Set.Iio]

/-- The payoff of a call is the asset-or-nothing digital less `K` cash-or-nothing digitals, that of
a put the opposite. The sign is `1` for a call and `-1` for a put. -/
theorem max_eta_mul_sub_zero_eq_digitalPayoff (isCall : Bool) (K x : ℝ) :
    max ((exerciseSide isCall).eta * (x - K)) 0 = (exerciseSide isCall).eta *
      (digitalPayoff isCall 1 K x - K * digitalPayoff isCall 0 K x) := by
  cases isCall
  · rcases le_or_gt K x with h | h
    · simp [digitalPayoff, exerciseSide, h, not_lt.2 h]
    · simp [digitalPayoff, exerciseSide, h, h.le]
  · rcases le_or_gt x K with h | h
    · simp [digitalPayoff, exerciseSide, h, not_lt.2 h]
    · simp [digitalPayoff, exerciseSide, h, h.le]

@[fun_prop]
theorem measurable_digitalPayoff (isCall : Bool) (n : ℕ) (K : ℝ) :
    Measurable (digitalPayoff isCall n K) := by
  cases isCall
  · exact (measurable_id.pow_const n).indicator measurableSet_Iio
  · exact (measurable_id.pow_const n).indicator measurableSet_Ioi

/-- **The binary barrier option**: the digital payoff `digitalPayoff isCall n K` at `T`, knocked in
or out by a barrier `H` monitored on the whole life `[0, T]`. -/
noncomputable def binaryBarrier (d : BarrierDirection) (e : BarrierEffect) (isCall : Bool) (n : ℕ)
    (K H : ℝ) (T : ℝ≥0) : BarrierClaim :=
  .onAsset d e H (digitalPayoff isCall n K) (by fun_prop) (le_refl T)

/-- **The barrier option**: the call or put struck at `K` with maturity `T`, knocked in or out by a
barrier `H` monitored on `[0, t₁]`. For `t₁ = T` it is monitored over the whole life, for `t₁ < T`
it is the partial-time barrier option with a start window. -/
noncomputable def barrierOption (d : BarrierDirection) (e : BarrierEffect) (isCall : Bool)
    (K H : ℝ) {t₁ T : ℝ≥0} (h : t₁ ≤ T) : BarrierClaim :=
  .onAsset d e H (fun x ↦ max ((exerciseSide isCall).eta * (x - K)) 0) (by fun_prop) h

/-- `ContinuousDownOutCall` is the down-and-out call monitored over the whole life. -/
theorem pathPV_barrierOption_eq_continuousDownOutCall (K H : ℝ) (T : ℝ≥0) (D : ℝ≥0 → ℝ)
    (s : Scenario Unit) :
    HasCashflows.pathPV D s (barrierOption .down .knockOut true K H (le_refl T)) =
      HasCashflows.pathPV D s (ContinuousDownOutCall.mk K H T) := by
  simp [ContinuousDownOutCall.pathPV_eq, BarrierClaim.alive, BarrierClaim.touched,
    barrierOption, BarrierClaim.onAsset, TerminalClaim.onAsset, exerciseSide]

end MathFinLib.Contracts
