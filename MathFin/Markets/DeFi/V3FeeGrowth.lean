/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Markets.DeFi.LPContract

/-!
# Uniswap v3 fee growth: tick-crossing bookkeeping and the priced fee claim

The fee accounting of Uniswap v3 at the whitepaper's level: fee growth is a per-unit-of-liquidity
quantity accumulated by a pool, and each tick stores the growth on one side of it, so that the
growth inside a position's range — and hence the position's uncollected fees — follows from two
stored values and the current tick. One token's subscript is dropped throughout, as the whitepaper
does: the formulas are the same for `token0` and `token1` ([H. Adams et al., *Uniswap v3
Core*][AdamsEtAl2021], §6.3).

The fee growth above and below a tick `i` are read off the stored value `f_o(i)` by cases on the
current tick `i_c` (eq. 6.17 and 6.18), and the growth inside a range is `f_r = f_g − f_b(i_l) −
f_a(i_u)` (eq. 6.19). Crossing a tick flips its stored value, `f_o(i) := f_g − f_o(i)` (eq. 6.20),
which is what keeps the case split correct; a fresh pool starts, by the initialization convention
(eq. 6.21), with every stored value `0`. The accounting is modelled as discrete bookkeeping over
the tick lattice: a run of events, each accruing fees at the current tick's cell or crossing one
adjacent tick, and the invariant that each stored value equals the fees accrued on the side of the
tick away from the current price.

The position's value side connects through the priced substrate: the uncollected fee of eq. 6.28,
`f_u = l·(f_r(t₁) − f_r(t₀))`, is a deterministic amount of the token, and paying it at `T`
alongside the concentrated-liquidity position `lpPayoff` prices additively — the position leg is
the discounted `v3PositionValue` integral of `price_lpPayoff`, the fee leg is `f_u` times the
discounted unit claim.

## Main definitions

* `feeAbove`, `feeBelow`: the fee growth above and below a tick (eq. 6.17, 6.18).
* `feeGrowthInside`: the fee growth per unit of liquidity inside a range (eq. 6.19).
* `flipOutside`: the crossing update of a tick's stored value (eq. 6.20).
* `V3FeeState`: the pool's fee state — current tick, stored outside values, global growth.
* `V3FeeEvent`, `V3FeeState.step`, `V3FeeState.run`: one event and runs of them.
* `V3FeeState.visited`: the states a run visits; `V3FeeState.accruals`: the `(tick, amount)`
  pairs at which it accrues fees.
* `growthBelow`, `growthAbove`, `growthInsideRec`, `growthTotal`: the fees a record accumulates
  below a tick, at or above a tick, inside a range, and in total.
* `FarSide`: the invariant — each stored value is the growth away from the current price.
* `InRangeThroughout`: the current tick stays in a range over a run.
* `V3FeeState.fresh`: the freshly initialized pool of eq. 6.21.

## Main results

* `feeGrowthInside_eq_outside_sub`: while the current tick is in the range, `f_r` reads off the
  two boundary ticks' stored values and the global growth (eq. 6.19 with 6.17 and 6.18).
* `feeGrowthInside_eq_growthInside`: under the invariant, `feeGrowthInside` equals the fees
  accrued at ticks inside the range — whatever crossings brought the pool here.
* `uncollectedFees_eq`: over a run whose tick stays in the range, the growth of `f_r` is the
  fees accrued over the run (eq. 6.28 per unit of liquidity).
* `v3PositionValue_merge`, `v3PositionValue_ladder`: adjacent equal-liquidity ranges merge —
  the value over a span is the sum of the per-range pieces, telescoping over a ladder of
  boundaries.
* `price_lpPayoff_add_feeClaim`: paying the position and its uncollected fee at `T` is worth the
  position's price plus the fee times the discounted unit claim, by `price_lpPayoff` and
  additivity of the price.

## References

* [H. Adams et al., *Uniswap v3 Core*][AdamsEtAl2021], §6.3 (eq. 6.17–6.21), §6.3.1 (eq. 6.26),
  §6.4 (eq. 6.28)

## Tags

Uniswap v3, fee growth, tick crossing, concentrated liquidity, liquidity provider, AMM fee,
MSC 91G80, JEL G23
-/

@[expose] public section

namespace MathFin

namespace DeFi

open MathFin.Contracts MeasureTheory
open scoped NNReal

/-! ## The printed fee-growth algebra (eq. 6.17-6.19) -/

/-- **Fee growth above tick `i`** (eq. 6.17): the global fee growth `f_g` less the stored
value `f_o(i)` when the current tick `i_c` is at or above `i`, and the stored value itself when
`i_c` is below `i`. -/
noncomputable def feeAbove (fg : ℝ) (fo : ℤ → ℝ) (ic i : ℤ) : ℝ :=
  if ic ≥ i then fg - fo i else fo i

/-- **Fee growth below tick `i`** (eq. 6.18): the stored value `f_o(i)` when the current tick
`i_c` is at or above `i`, and the global fee growth less the stored value when `i_c` is below
`i`. -/
noncomputable def feeBelow (fg : ℝ) (fo : ℤ → ℝ) (ic i : ℤ) : ℝ :=
  if ic ≥ i then fo i else fg - fo i

/-- **Fee growth per unit of liquidity inside the range `[il, iu]`** (eq. 6.19):
`f_r = f_g − f_b(i_l) − f_a(i_u)`, from the current tick `ic`, the stored outside values `fo`,
and the global growth `fg`. -/
noncomputable def feeGrowthInside (fg : ℝ) (fo : ℤ → ℝ) (ic il iu : ℤ) : ℝ :=
  fg - feeBelow fg fo ic il - feeAbove fg fo ic iu

/-- **In range, the growth inside reads off the boundary ticks' stored values** (eq. 6.19 with
6.17 and 6.18): while the current tick `ic` is in the range `[il, iu]`, the below value of the
lower tick is its stored value and the above value of the upper tick is its stored value, so

  `f_r = f_g − f_o(il) − f_o(iu)`,

in which no tick's stored value enters except the two boundary ones — and under the pool
invariant of this file (`FarSide`), exactly the fees accrued at ticks inside the range
(`feeGrowthInside_eq_growthInside`). -/
theorem feeGrowthInside_eq_outside_sub (fg : ℝ) (fo : ℤ → ℝ) (ic il iu : ℤ) (hil : il ≤ ic)
    (hiu : ic < iu) :
    feeGrowthInside fg fo ic il iu = fg - fo il - fo iu := by
  simp only [feeGrowthInside, feeBelow, feeAbove]
  split_ifs with h1 h2
  · omega
  · ring
  · omega
  · omega

/-! ## The crossing update (eq. 6.20) -/

/-- **The crossing update** (eq. 6.20): as a tick `i` is crossed in either direction, its
stored value `f_o(i)` is replaced by the global fee growth less itself. -/
noncomputable def flipOutside (fg : ℝ) (fo : ℤ → ℝ) (i : ℤ) : ℤ → ℝ :=
  fun j => if j = i then fg - fo j else fo j

/-- **Crossing a tick does not change the fee growth above or below it** — the reason eq. 6.20
is the right update. With the current tick passing tick `i` (from `ic` to `ic'`, one on each
side, no fees accrued in between), the above and below growth at `i` computed from the flipped
stored value at the new current tick equal those computed from the old state. -/
private theorem feeGrowthFlip_preserves (fg : ℝ) (fo : ℤ → ℝ) (ic ic' i : ℤ)
    (h : ic = i - 1 ∧ ic' = i ∨ ic = i ∧ ic' = i - 1) :
    feeAbove fg (flipOutside fg fo i) ic' i = feeAbove fg fo ic i
      ∧ feeBelow fg (flipOutside fg fo i) ic' i = feeBelow fg fo ic i := by
  rcases h with ⟨hic, hic'⟩ | ⟨hic, hic'⟩
  · have h1 : feeAbove fg (flipOutside fg fo i) i i = fg - (fg - fo i) := by
      simp only [feeAbove, flipOutside, ite_eq_left (le_refl (i : ℤ)), ite_eq_left trivial]
    have h2 : feeAbove fg fo (i - 1) i = fo i := by
      simp only [feeAbove, ite_eq_right (by omega : ¬(i - 1 ≥ i))]
    have h3 : feeBelow fg (flipOutside fg fo i) i i = fg - fo i := by
      simp only [feeBelow, flipOutside, ite_eq_left (le_refl (i : ℤ)), ite_eq_left trivial]
    have h4 : feeBelow fg fo (i - 1) i = fg - fo i := by
      simp only [feeBelow, ite_eq_right (by omega : ¬(i - 1 ≥ i))]
    rw [hic, hic']
    exact ⟨by rw [h1, h2]; ring, by rw [h3, h4]⟩
  · have h1 : feeAbove fg (flipOutside fg fo i) (i - 1) i = fg - fo i := by
      simp only [feeAbove, flipOutside, ite_eq_right (by omega : ¬(i - 1 ≥ i)),
        ite_eq_left trivial]
    have h2 : feeAbove fg fo i i = fg - fo i := by
      simp only [feeAbove, ite_eq_left (le_refl (i : ℤ))]
    have h3 : feeBelow fg (flipOutside fg fo i) (i - 1) i = fg - (fg - fo i) := by
      simp only [feeBelow, flipOutside, ite_eq_right (by omega : ¬(i - 1 ≥ i)),
        ite_eq_left trivial]
    have h4 : feeBelow fg fo i i = fo i := by
      simp only [feeBelow, ite_eq_left (le_refl (i : ℤ))]
    rw [hic, hic']
    exact ⟨by rw [h1, h2], by rw [h3, h4]; ring⟩

/-! ## The pool state and its runs -/

/-- The fee-bookkeeping state of a pool: the current tick `i_c`, the stored fee growth outside
of each tick `f_o`, and the accumulated global fee growth `f_g` (per unit of liquidity; the
per-token subscripts dropped, as in the whitepaper). -/
structure V3FeeState where
  /-- the current tick `i_c` -/
  tick : ℤ
  /-- the stored fee growth outside of each tick, `f_o` -/
  outside : ℤ → ℝ
  /-- the accumulated global fee growth per unit of liquidity, `f_g` -/
  growth : ℝ

/-- One fee-bookkeeping event: fees accrue at the current tick's cell, or the price crosses
one adjacent tick (in either direction), updating the crossed tick per eq. 6.20. -/
inductive V3FeeEvent where
  /-- fees `δ` per unit of liquidity accrue while the price stays in the current tick's cell -/
  | accrue (δ : ℝ)
  /-- the price crosses the next tick up, `i_c + 1` -/
  | crossUp
  /-- the price crosses the next tick down, `i_c` -/
  | crossDown

/-- The state after one event. Accrued fees join the global growth; a crossing flips the
crossed tick's stored value per eq. 6.20 — the tick `i_c + 1` on a crossing up, the tick `i_c`
on a crossing down — and moves the current tick by one. No fee accrues at a crossing. -/
noncomputable def V3FeeState.step (s : V3FeeState) : V3FeeEvent → V3FeeState
  | .accrue δ => ⟨s.tick, s.outside, s.growth + δ⟩
  | .crossUp => ⟨s.tick + 1, flipOutside s.growth s.outside (s.tick + 1), s.growth⟩
  | .crossDown => ⟨s.tick - 1, flipOutside s.growth s.outside s.tick, s.growth⟩

/-- The state after a run of events. -/
noncomputable def V3FeeState.run (s : V3FeeState) : List V3FeeEvent → V3FeeState
  | [] => s
  | e :: t => (s.step e).run t

/-- The states a run visits, start first. -/
noncomputable def V3FeeState.visited (s : V3FeeState) : List V3FeeEvent → List V3FeeState
  | [] => [s]
  | e :: t => s :: (s.step e).visited t

/-- The `(tick, amount)` pairs at which a run accrues fees, in order: the accrual tick is the
state's current tick before the accrual event. -/
noncomputable def V3FeeState.accruals (s : V3FeeState) : List V3FeeEvent → List (ℤ × ℝ)
  | [] => []
  | .accrue δ :: t => (s.tick, δ) :: (s.step (.accrue δ)).accruals t
  | e :: t => (s.step e).accruals t

private theorem V3FeeState.accruals_cons (s : V3FeeState) (e : V3FeeEvent) (t : List V3FeeEvent) :
    s.accruals (e :: t) = s.accruals [e] ++ (s.step e).accruals t := by
  cases e <;> simp [V3FeeState.accruals]

private theorem V3FeeState.visited_start (s : V3FeeState) (evs : List V3FeeEvent) :
    s ∈ s.visited evs := by
  cases evs <;> simp [V3FeeState.visited]

private theorem V3FeeState.visited_run (s : V3FeeState) (evs : List V3FeeEvent) :
    s.run evs ∈ s.visited evs := by
  cases evs with
  | nil => simp [V3FeeState.visited, V3FeeState.run]
  | cons e t =>
    simp only [V3FeeState.visited, V3FeeState.run, List.mem_cons]
    exact Or.inr (visited_run (s.step e) t)

/-! ## The fees a run accrues -/

/-- The fees per unit of liquidity accrued at ticks strictly below `i`, over an accrual
record. -/
noncomputable def growthBelow (rec : List (ℤ × ℝ)) (i : ℤ) : ℝ :=
  rec.foldr (fun p acc => (if p.1 < i then p.2 else 0) + acc) 0

/-- The fees per unit of liquidity accrued at ticks `i` or above, over an accrual record. -/
noncomputable def growthAbove (rec : List (ℤ × ℝ)) (i : ℤ) : ℝ :=
  rec.foldr (fun p acc => (if i ≤ p.1 then p.2 else 0) + acc) 0

/-- The fees per unit of liquidity accrued at ticks in the half-open range `[l, u)`, over an
accrual record. -/
noncomputable def growthInsideRec (rec : List (ℤ × ℝ)) (l u : ℤ) : ℝ :=
  rec.foldr (fun p acc => (if l ≤ p.1 ∧ p.1 < u then p.2 else 0) + acc) 0

/-- The total fees per unit of liquidity accrued over an accrual record. -/
noncomputable def growthTotal (rec : List (ℤ × ℝ)) : ℝ :=
  rec.foldr (fun p acc => p.2 + acc) 0

private theorem growthTotal_append (a b : List (ℤ × ℝ)) :
    growthTotal (a ++ b) = growthTotal a + growthTotal b := by
  induction a with
  | nil => simp [growthTotal]
  | cons p t ih =>
    have h1 : growthTotal ((p :: t) ++ b) = p.2 + growthTotal (t ++ b) := by
      simp only [List.cons_append]; rfl
    have h2 : growthTotal (p :: t) = p.2 + growthTotal t := rfl
    rw [h1, ih, h2]
    ring

private theorem growthBelow_append (a b : List (ℤ × ℝ)) (i : ℤ) :
    growthBelow (a ++ b) i = growthBelow a i + growthBelow b i := by
  induction a with
  | nil => simp [growthBelow]
  | cons p t ih =>
    have h1 : growthBelow ((p :: t) ++ b) i =
        (if p.1 < i then p.2 else 0) + growthBelow (t ++ b) i := by
      simp only [List.cons_append]; rfl
    have h2 : growthBelow (p :: t) i = (if p.1 < i then p.2 else 0) + growthBelow t i := rfl
    rw [h1, ih, h2]
    ring

private theorem growthAbove_append (a b : List (ℤ × ℝ)) (i : ℤ) :
    growthAbove (a ++ b) i = growthAbove a i + growthAbove b i := by
  induction a with
  | nil => simp [growthAbove]
  | cons p t ih =>
    have h1 : growthAbove ((p :: t) ++ b) i =
        (if i ≤ p.1 then p.2 else 0) + growthAbove (t ++ b) i := by
      simp only [List.cons_append]; rfl
    have h2 : growthAbove (p :: t) i = (if i ≤ p.1 then p.2 else 0) + growthAbove t i := rfl
    rw [h1, ih, h2]
    ring

private theorem growthBelow_above_partition (rec : List (ℤ × ℝ)) (i : ℤ) :
    growthBelow rec i + growthAbove rec i = growthTotal rec := by
  induction rec with
  | nil => simp [growthBelow, growthAbove, growthTotal]
  | cons p t ih =>
    have h1 : growthBelow (p :: t) i = (if p.1 < i then p.2 else 0) + growthBelow t i := rfl
    have h2 : growthAbove (p :: t) i = (if i ≤ p.1 then p.2 else 0) + growthAbove t i := rfl
    have h3 : growthTotal (p :: t) = p.2 + growthTotal t := rfl
    rw [h1, h2, h3]
    by_cases hlt : p.1 < i
    · rw [ite_eq_left hlt, ite_eq_right (not_le.mpr hlt), zero_add, ← ih]
      ring
    · rw [ite_eq_right hlt, ite_eq_left (le_of_not_gt hlt), zero_add, ← ih]
      ring

private theorem growthInsideRec_eq (rec : List (ℤ × ℝ)) (l u : ℤ) (hlu : l ≤ u) :
    growthInsideRec rec l u = growthBelow rec u - growthBelow rec l := by
  induction rec with
  | nil => simp [growthInsideRec, growthBelow]
  | cons p t ih =>
    have h1 : growthInsideRec (p :: t) l u =
        (if l ≤ p.1 ∧ p.1 < u then p.2 else 0) + growthInsideRec t l u := rfl
    have h2 : growthBelow (p :: t) u = (if p.1 < u then p.2 else 0) + growthBelow t u := rfl
    have h3 : growthBelow (p :: t) l = (if p.1 < l then p.2 else 0) + growthBelow t l := rfl
    rw [h1, h2, h3, ih]
    by_cases hl : p.1 < l
    · rw [ite_eq_right (by omega : ¬(l ≤ p.1 ∧ p.1 < u)), ite_eq_left (by omega : p.1 < u),
        ite_eq_left hl, zero_add]
      ring
    by_cases hu : p.1 < u
    · rw [ite_eq_left (by omega : l ≤ p.1 ∧ p.1 < u), ite_eq_left hu,
        ite_eq_right (by omega : ¬(p.1 < l)), zero_add]
      ring
    · rw [ite_eq_right (by omega : ¬(l ≤ p.1 ∧ p.1 < u)), ite_eq_right hu,
        ite_eq_right (by omega : ¬(p.1 < l)), zero_add, zero_add]
      ring

private theorem growthInsideRec_append (a b : List (ℤ × ℝ)) (l u : ℤ) :
    growthInsideRec (a ++ b) l u = growthInsideRec a l u + growthInsideRec b l u := by
  induction a with
  | nil => simp [growthInsideRec]
  | cons p t ih =>
    have h1 : growthInsideRec ((p :: t) ++ b) l u =
        (if l ≤ p.1 ∧ p.1 < u then p.2 else 0) + growthInsideRec (t ++ b) l u := by
      simp only [List.cons_append]; rfl
    have h2 : growthInsideRec (p :: t) l u =
        (if l ≤ p.1 ∧ p.1 < u then p.2 else 0) + growthInsideRec t l u := rfl
    rw [h1, ih, h2]
    ring

/-- **An in-range record's inside growth is its total**: when every accrual of `rec` happens at
ticks in `[l, u)`, all of `rec` is inside the range. -/
private theorem growthInsideRec_of_inRange (rec : List (ℤ × ℝ)) (l u : ℤ)
    (h : ∀ p ∈ rec, l ≤ p.1 ∧ p.1 < u) :
    growthInsideRec rec l u = growthTotal rec := by
  induction rec with
  | nil => simp [growthInsideRec, growthTotal]
  | cons p t ih =>
    have h1 : growthInsideRec (p :: t) l u =
        (if l ≤ p.1 ∧ p.1 < u then p.2 else 0) + growthInsideRec t l u := rfl
    have h2 : growthTotal (p :: t) = p.2 + growthTotal t := rfl
    rw [h1, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), h2,
      ite_eq_left (h p List.mem_cons_self)]

/-! ## The pool invariant -/

/-- **The pool invariant** the crossing update (eq. 6.20) maintains: the global growth equals
the total accrued fees, and the value stored at each tick is the fee growth on the side of the
tick away from the current price — the growth below the tick when the current tick is at or
above it, the growth at or above the tick when the current tick is below. A fresh pool starts
in it (eq. 6.21 with zero accumulated growth gives every stored value `0`), and every run
preserves it. -/
def FarSide (s : V3FeeState) (rec : List (ℤ × ℝ)) : Prop :=
  s.growth = growthTotal rec ∧
    ∀ i, s.outside i = if s.tick ≥ i then growthBelow rec i else growthAbove rec i

/-- A freshly initialized pool (eq. 6.21 with zero accumulated growth): no fees accrued, and
every tick's stored outside value `0`. -/
def V3FeeState.fresh (tick : ℤ) : V3FeeState :=
  ⟨tick, fun _ => 0, 0⟩

private theorem farSide_fresh (tick : ℤ) : FarSide (V3FeeState.fresh tick) [] := by
  refine ⟨rfl, fun i => ?_⟩
  by_cases h : (V3FeeState.fresh tick).tick ≥ i
  · rw [ite_eq_left h]
    simp only [V3FeeState.fresh, growthBelow]
    rfl
  · rw [ite_eq_right h]
    simp only [V3FeeState.fresh, growthAbove]
    rfl

/-- **The current tick stays in the half-open range `[il, iu)` throughout a run**: at the
start and after every event. -/
def InRangeThroughout (s : V3FeeState) (evs : List V3FeeEvent) (il iu : ℤ) : Prop :=
  ∀ st ∈ s.visited evs, il ≤ st.tick ∧ st.tick < iu

private theorem farSide_step (s : V3FeeState) (rec : List (ℤ × ℝ)) (e : V3FeeEvent)
    (h : FarSide s rec) :
    FarSide (s.step e) (rec ++ s.accruals [e]) := by
  obtain ⟨hg, ho⟩ := h
  cases e with
  | accrue δ =>
    have hrec : s.accruals [V3FeeEvent.accrue δ] = [(s.tick, δ)] := rfl
    have hstep : s.step (V3FeeEvent.accrue δ) = ⟨s.tick, s.outside, s.growth + δ⟩ := rfl
    rw [hstep, hrec]
    refine ⟨?_, fun i => ?_⟩
    · have htp : growthTotal (rec ++ [(s.tick, δ)]) = growthTotal rec + δ := by
        rw [growthTotal_append]
        simp [growthTotal]
      rw [htp, hg]
    · have h1 : growthBelow (rec ++ [(s.tick, δ)]) i =
          (if s.tick < i then δ else 0) + growthBelow rec i := by
        rw [growthBelow_append]
        simp [growthBelow]
        ring
      have h2 : growthAbove (rec ++ [(s.tick, δ)]) i =
          (if i ≤ s.tick then δ else 0) + growthAbove rec i := by
        rw [growthAbove_append]
        simp [growthAbove]
        ring
      rw [h1, h2, ho i]
      split_ifs <;> first | omega | ring
  | crossUp =>
    have hrec : s.accruals [V3FeeEvent.crossUp] = [] := rfl
    simp only [FarSide, V3FeeState.step, hrec, List.append_nil]
    refine ⟨hg, fun i => ?_⟩
    by_cases hi : i = s.tick + 1
    · subst hi
      simp only [flipOutside, ite_eq_left (le_refl (s.tick + 1 : ℤ)), ite_eq_left trivial]
      rw [ho (s.tick + 1), ite_eq_right (by omega : ¬(s.tick ≥ s.tick + 1)), hg,
        ← growthBelow_above_partition rec (s.tick + 1)]
      ring
    · simp only [flipOutside]
      rw [ite_eq_right hi, ho i]
      rcases le_or_gt i (s.tick + 1) with hge | hge
      · rw [ite_eq_left hge]
        rcases le_or_gt i s.tick with hg2 | hg2
        · rw [ite_eq_left hg2]
        · rw [ite_eq_right (not_le.mpr hg2)]
          omega
      · rw [ite_eq_right (not_le.mpr hge)]
        rcases le_or_gt i s.tick with hg2 | hg2
        · rw [ite_eq_left hg2]
          omega
        · rw [ite_eq_right (not_le.mpr hg2)]
  | crossDown =>
    have hrec : s.accruals [V3FeeEvent.crossDown] = [] := rfl
    simp only [FarSide, V3FeeState.step, hrec, List.append_nil]
    refine ⟨hg, fun i => ?_⟩
    by_cases hi : i = s.tick
    · subst hi
      simp only [flipOutside, ite_eq_right (by omega : ¬(s.tick - 1 ≥ s.tick)),
        ite_eq_left trivial]
      rw [ho s.tick, ite_eq_left (le_refl (s.tick : ℤ)), hg,
        ← growthBelow_above_partition rec s.tick]
      ring
    · simp only [flipOutside]
      rw [ite_eq_right hi, ho i]
      rcases le_or_gt i (s.tick - 1) with hge | hge
      · rw [ite_eq_left hge]
        rcases le_or_gt i s.tick with hg2 | hg2
        · rw [ite_eq_left hg2]
        · rw [ite_eq_right (not_le.mpr hg2)]
          omega
      · rw [ite_eq_right (not_le.mpr hge)]
        rcases le_or_gt i s.tick with hg2 | hg2
        · rw [ite_eq_left hg2]
          omega
        · rw [ite_eq_right (not_le.mpr hg2)]

private theorem farSide_run (s : V3FeeState) (rec : List (ℤ × ℝ)) (h : FarSide s rec)
    (evs : List V3FeeEvent) :
    FarSide (s.run evs) (rec ++ s.accruals evs) := by
  cases evs with
  | nil => simpa [V3FeeState.run, V3FeeState.accruals] using h
  | cons e t =>
    rw [V3FeeState.run, s.accruals_cons e t, ← List.append_assoc]
    exact farSide_run (s.step e) (rec ++ s.accruals [e]) (farSide_step s rec e h) t

private theorem accruals_inRange (s : V3FeeState) (evs : List V3FeeEvent) (il iu : ℤ)
    (hin : InRangeThroughout s evs il iu) :
    ∀ p ∈ s.accruals evs, il ≤ p.1 ∧ p.1 < iu := by
  cases evs with
  | nil => simp [V3FeeState.accruals]
  | cons e t =>
    intro p hp
    have hstep_in : InRangeThroughout (s.step e) t il iu := fun st hst =>
      hin st (List.mem_cons_of_mem _ hst)
    cases e with
    | accrue δ =>
      rcases List.mem_cons.mp (show p ∈ (s.tick, δ) ::
          (s.step (V3FeeEvent.accrue δ)).accruals t from hp) with rfl | hp'
      · exact hin s (V3FeeState.visited_start s (V3FeeEvent.accrue δ :: t))
      · exact accruals_inRange (s.step (V3FeeEvent.accrue δ)) t il iu hstep_in p hp'
    | crossUp => exact accruals_inRange (s.step V3FeeEvent.crossUp) t il iu hstep_in p hp
    | crossDown => exact accruals_inRange (s.step V3FeeEvent.crossDown) t il iu hstep_in p hp

/-- **Fee growth inside is the fees accrued in the range** (eq. 6.19 read through the
invariant): for a pool in the `FarSide` invariant and the current tick inside the range, the
eq. 6.19 formula equals the fees per unit of liquidity accrued at ticks in the half-open range
`[il, iu)` — whatever crossings happened to bring the pool here, and whatever other ticks'
stored values say. -/
theorem feeGrowthInside_eq_growthInside (s : V3FeeState) (rec : List (ℤ × ℝ))
    (h : FarSide s rec) (il iu : ℤ) (hlu : il ≤ iu) (hil : il ≤ s.tick) (hiu : s.tick < iu) :
    feeGrowthInside s.growth s.outside s.tick il iu = growthInsideRec rec il iu := by
  obtain ⟨hg, ho⟩ := h
  unfold feeGrowthInside feeBelow feeAbove
  rw [hg, ho il, ho iu, ite_eq_left hil, ite_eq_left hil,
    ite_eq_right (by omega : ¬(iu ≤ s.tick)), ite_eq_right (by omega : ¬(iu ≤ s.tick)),
    growthInsideRec_eq rec il iu hlu, ← growthBelow_above_partition rec iu]
  ring

/-- **Uncollected fees of an in-range stretch** (eq. 6.28, per unit of liquidity): over a run
whose current tick stays in `[il, iu)`, the growth of `f_r` between the start and the end is
exactly the fees accrued over the run — so a position of liquidity `l` collects `l` times it.
Crossings of ticks inside the range flip stored values (eq. 6.20) but do not disturb the
accounting. -/
theorem uncollectedFees_eq (s : V3FeeState) (rec : List (ℤ × ℝ)) (h : FarSide s rec)
    (il iu : ℤ) (hlu : il ≤ iu) (evs : List V3FeeEvent) (hin : InRangeThroughout s evs il iu) :
    feeGrowthInside (s.run evs).growth (s.run evs).outside (s.run evs).tick il iu
        - feeGrowthInside s.growth s.outside s.tick il iu
      = growthInsideRec (s.accruals evs) il iu := by
  have hstart' : il ≤ s.tick ∧ s.tick < iu := hin s (V3FeeState.visited_start s evs)
  have hrun : FarSide (s.run evs) (rec ++ s.accruals evs) := farSide_run s rec h evs
  have hend' : il ≤ (s.run evs).tick ∧ (s.run evs).tick < iu :=
    hin (s.run evs) (V3FeeState.visited_run s evs)
  have hstart := feeGrowthInside_eq_growthInside s rec h il iu hlu hstart'.1 hstart'.2
  have hend := feeGrowthInside_eq_growthInside (s.run evs) (rec ++ s.accruals evs) hrun il iu
    hlu hend'.1 hend'.2
  rw [hend, hstart, growthInsideRec_append rec (s.accruals evs) il iu,
    growthInsideRec_of_inRange (s.accruals evs) il iu (accruals_inRange s evs il iu hin)]
  ring

/-! ## Adjacent ranges merge: the piecewise structure -/

/-- A position on a degenerate range `[a, a]` is worth `0` at every square-root price. -/
theorem v3PositionValue_self (L a s : ℝ) : v3PositionValue L a a s = 0 := by
  unfold v3PositionValue realReserveX realReserveY
  split_ifs <;> ring

/-- **Adjacent equal-liquidity ranges merge**: a position of liquidity `L` over `[a, b]` next
to one of the same liquidity over `[b, c]` is worth, at every square-root price `s`, exactly
the single position of liquidity `L` over `[a, c]`. The liquidity is a step function of price,
constant on ranges and jumping at range boundaries by the net position sizes; over a span
covered by equal-liquidity steps, the value is the sum of the per-range pieces, and the pieces
telescope into one. -/
theorem v3PositionValue_merge {L a b c s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    v3PositionValue L a b s + v3PositionValue L b c s = v3PositionValue L a c s := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  rcases le_or_gt s a with h1 | h1
  · have h2 : s ≤ b := le_trans h1 hab
    have h3 : s ≤ c := le_trans h2 hbc
    simp only [v3PositionValue]
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2]
    simp only [realReserveX]
    ring
  rcases le_or_gt s b with h2 | h2
  · have h3 : s ≤ c := le_trans h2 hbc
    have h0s : s ≠ 0 := (ha.trans h1).ne'
    simp only [v3PositionValue]
    rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2, ite_eq_left h3,
      ite_eq_right (not_le.mpr h1), ite_eq_left h2, ite_eq_left h3]
    simp only [realReserveX, realReserveY]
    field_simp
    ring
  rcases le_or_gt s c with h3 | h3
  · have h0s : s ≠ 0 := (hb.trans h2).ne'
    simp only [v3PositionValue]
    rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2),
      ite_eq_left h3, ite_eq_right (not_le.mpr h2), ite_eq_left h3]
    simp only [realReserveY]
    field_simp
    ring
  · simp only [v3PositionValue]
    rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2),
      ite_eq_right (not_le.mpr h2), ite_eq_right (not_le.mpr h3), ite_eq_right (not_le.mpr h3)]
    simp only [realReserveY]
    ring

private theorem chain_le (t : ℕ → ℝ) : ∀ n : ℕ, (∀ k, k < n → t k ≤ t (k + 1)) → t 0 ≤ t n := by
  intro n
  induction n with
  | zero => exact fun _ => le_rfl
  | succ m ih =>
    exact fun hmono =>
      le_trans (ih fun k hk => hmono k (Nat.lt_succ_of_lt hk))
        (hmono m (Nat.lt_succ_self m))

/-- **A ladder of adjacent equal-liquidity ranges is one range**: for boundaries
`t 0 ≤ t 1 ≤ … ≤ t n`, the sum of the per-range position values of liquidity `L` equals the
single position value over the whole span `[t 0, t n]` — the value over a price span is the
sum of its per-range pieces, telescoping over the lattice. -/
theorem v3PositionValue_ladder (L : ℝ) (t : ℕ → ℝ) (s : ℝ) (n : ℕ) (ht0 : 0 < t 0)
    (hmono : ∀ k, k < n → t k ≤ t (k + 1)) :
    ∑ k ∈ Finset.range n, v3PositionValue L (t k) (t (k + 1)) s
      = v3PositionValue L (t 0) (t n) s := by
  induction n with
  | zero => simp [v3PositionValue_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun k hk => hmono k (Nat.lt_succ_of_lt hk))]
    exact v3PositionValue_merge (L := L) (a := t 0) (b := t m) (c := t (m + 1)) (s := s) ht0
      (chain_le t m fun k hk => hmono k (Nat.lt_succ_of_lt hk))
      (hmono m (Nat.lt_succ_self m))

/-! ## The priced fee claim -/

/-- **The uncollected fee is priced additively** (eq. 6.28, priced): paying the
concentrated-liquidity position `lpPayoff L a b T` and its uncollected fee `f` at `T` is worth
the position's price plus `f` times the discounted unit claim. The uncollected fee
`f_u = l·(f_r(t₁) − f_r(t₀))` of eq. 6.28 — the per-unit-of-liquidity growth of `f_r` scaled by
the position's liquidity — is a deterministic amount of the token, so its claim pays the same
amount in every scenario. The identity holds under any measure `Q`, with both legs' deflated
present values integrable; the position's leg is the discounted `v3PositionValue` integral by
`price_lpPayoff`. -/
theorem price_lpPayoff_add_feeClaim {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω)
    (Q : Measure Ω) (T : ℝ≥0) (L a b f : ℝ) (ha : 0 < a)
    (hab : a ≤ b)
    (hv : Integrable (fun ω ↦ M.deflator T ω *
      v3PositionValue L a b (Real.sqrt (M.asset () T ω))) Q)
    (hD : Integrable (M.deflator T) Q) :
    M.price Q (Contract.both (Contract.pay T (lpPayoff L a b T))
        (Contract.pay T (Payoff.const f)))
      = ∫ ω, M.deflator T ω * v3PositionValue L a b (Real.sqrt (M.asset () T ω)) ∂Q
        + f * ∫ ω, M.deflator T ω ∂Q := by
  have hA : Integrable (fun ω ↦
      (Contract.pay T (lpPayoff L a b T)).pathPV (fun t ↦ M.deflator t ω)
        (scenarioAt M.asset ω)) Q := by
    have heval : Integrable (fun ω ↦
        M.deflator T ω * (lpPayoff L a b T).eval (scenarioAt M.asset ω)) Q :=
      hv.congr (Filter.Eventually.of_forall fun ω ↦ congrArg (fun v ↦ M.deflator T ω * v)
        (eval_lpPayoff ha hab T (scenarioAt M.asset ω)).symm)
    exact heval.congr (Filter.Eventually.of_forall fun ω ↦
      (Contract.pathPV_pay (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) T
        (lpPayoff L a b T)).symm)
  have hB : Integrable (fun ω ↦
      (Contract.pay T (Payoff.const f)).pathPV (fun t ↦ M.deflator t ω)
        (scenarioAt M.asset ω)) Q := by
    have him := hD.mul_const f
    exact him.congr (Filter.Eventually.of_forall fun ω ↦
      (Contract.pathPV_pay (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) T
        (Payoff.const f)).symm)
  have hpt : ∀ ω : Ω, M.deflator T ω * (Payoff.const f).eval (scenarioAt M.asset ω)
      = f * M.deflator T ω := fun ω => mul_comm _ _
  have hconst : ∫ ω, M.deflator T ω * (Payoff.const f).eval (scenarioAt M.asset ω) ∂Q
      = f * ∫ ω, M.deflator T ω ∂Q := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
  have hmain : (∫ ω, M.deflator T ω * (lpPayoff L a b T).eval (scenarioAt M.asset ω) ∂Q)
      = ∫ ω, M.deflator T ω * v3PositionValue L a b (Real.sqrt (M.asset () T ω)) ∂Q := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact congrArg (fun v ↦ M.deflator T ω * v)
      (eval_lpPayoff ha hab T (scenarioAt M.asset ω))
  rw [Market.price_contract, Contract.value_both Q M.deflator M.asset _ _ hA hB,
    Contract.value_pay, Contract.value_pay, hmain, hconst]

end DeFi

end MathFin
