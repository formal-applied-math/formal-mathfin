/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Markets.Execution.AlmgrenChriss
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Transient price impact: no price manipulation iff the propagator is positive semidefinite

In the propagator model of transient price impact, a trade `xⱼ` at time `tⱼ` moves the price by
`G (s - tⱼ) · xⱼ` at every later time `s`, where the decay kernel `G` is the propagator. For a
finite schedule of trades `x` at distinct times `t`, the impact seen by the trade at `tᵢ` is
`impact G t x (t i) = ∑_{tⱼ < tᵢ} G (tᵢ - tⱼ) xⱼ`, and the trade executes at the unaffected price
plus this impact plus half of its own instantaneous impact, `G 0 · xᵢ / 2` (the average of the
price path the trade itself walks along). `impactCost` is the resulting cost in excess of the
unaffected price,
`∑ᵢ xᵢ (impact G t x (tᵢ) + G 0 · xᵢ / 2)`.

This is the discrete form of Gatheral's criterion. The cost equals `½ x ⬝ᵥ Γ x`, with
`Γ = propagatorMatrix G t`, `Γᵢⱼ = G |tᵢ - tⱼ|` (`impactCost_eq_half_quadForm`), so every schedule
has nonnegative impact cost exactly when `Γ` is positive semidefinite
(`noPriceManipulation_iff_posSemidef`). A round trip (`∑ xᵢ = 0`) pays no unaffected-price
term, so positive semidefiniteness also excludes manipulation by round trips
(`NoPriceManipulation.noRoundTripManipulation`). The exponential kernel `exp (-ρ s)`, `ρ ≥ 0`, is
positive semidefinite (`posSemidef_propagatorMatrix_exp`), so it admits no manipulation; a
nonincreasing kernel that is not convex, the indicator of `[0, 1]`, does, by an explicit round trip
of three trades (`impactCost_indicator_roundTrip`).

## Main definitions

* `impact`: the transient impact `∑_{tⱼ < s} G (s - tⱼ) xⱼ` of a schedule at time `s`.
* `impactCost`: the cost of a schedule in excess of the unaffected price.
* `propagatorMatrix`: the matrix `Γᵢⱼ = G |tᵢ - tⱼ|`.
* `NoPriceManipulation`, `NoRoundTripManipulation`: nonnegative impact cost of every finite
  schedule at distinct times, respectively of every one with `∑ xᵢ = 0`.

## Main results

* `impactCost_eq_half_quadForm`: `impactCost G t x = ½ x ⬝ᵥ (Γ *ᵥ x)` for distinct times.
* `noPriceManipulation_iff_posSemidef`: no manipulation iff every `Γ` is `Matrix.PosSemidef`.
* `posSemidef_propagatorMatrix_exp`, `noPriceManipulation_exp`: the exponential kernel.
* `noPriceManipulation_const_iff`: the constant kernel `G ≡ c` (permanent linear impact) admits
  no manipulation iff `c ≥ 0`; its cost is `c/2 · (∑ xᵢ)²`.
* `impactCost_memorylessKernel_eq_liquidationCost`: the memoryless kernel `2η/Δ · 1_{s = 0}` gives
  the temporary-impact part of the Almgren–Chriss `liquidationCost` (the case `c = 0`).
* `not_noRoundTripManipulation_indicator`: a nonincreasing kernel admitting a round-trip
  manipulation, with `impactCost_indicator_roundTrip` the certificate `-1`.

## What is not proved

The model is discrete: finitely many distinct trading times, deterministic schedules, an
unaffected price that is a martingale (only its mean enters), linear impact. Not proved: the
continuous-time Bochner form (`G` positive definite as a function on `ℝ` iff its Fourier transform
is a positive measure), the Alfonsi–Schied theorem that a nonincreasing convex kernel admits no
transaction-triggered manipulation, the converse of `NoPriceManipulation.noRoundTripManipulation`
(round trips alone only force `Γ` to be positive semidefinite on `∑ xᵢ = 0`), and the nonlinear
and cross-impact cases.

## References

* [Gatheral, *No-dynamic-arbitrage and market impact*][Gatheral2010], §2
* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §1

## Tags

price impact, propagator, transient impact, price manipulation, positive semidefinite kernel,
optimal execution, JEL G14, MSC 91G80, MSC 15A63
-/

@[expose] public section

namespace MathFinLib

namespace Propagator

open Finset Matrix Real

variable {n : ℕ}

/-- The transient impact at time `s` of the schedule `x` at times `t`: each trade `xⱼ` strictly
before `s` contributes `G (s - tⱼ) · xⱼ`, the propagator `G` being the decay of its impact. -/
noncomputable def impact (G : ℝ → ℝ) (t x : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ j, if t j < s then G (s - t j) * x j else 0

/-- The cost of the schedule `x` at times `t` in excess of the unaffected price. Trade `i` of
size `xᵢ` executes at the unaffected price plus the impact `impact G t x (tᵢ)` of the earlier
trades plus half of its own instantaneous impact `G 0 · xᵢ`, so it costs
`xᵢ (impact G t x (tᵢ) + G 0 · xᵢ / 2)` above `xᵢ` times the unaffected price. -/
noncomputable def impactCost (G : ℝ → ℝ) (t x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * (impact G t x (t i) + G 0 * x i / 2)

/-- The propagator matrix `Γᵢⱼ = G |tᵢ - tⱼ|` of the trading times `t`. -/
noncomputable def propagatorMatrix (G : ℝ → ℝ) (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ G |t i - t j|

/-- The kernel `G` admits no price manipulation: every finite schedule at distinct trading times
has nonnegative impact cost. -/
def NoPriceManipulation (G : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → ∀ x : Fin n → ℝ, 0 ≤ impactCost G t x

/-- The kernel `G` admits no round-trip manipulation: every finite schedule at distinct trading
times that closes the position (`∑ xᵢ = 0`) has nonnegative impact cost. Such a schedule costs
exactly its impact cost, since the unaffected price is a martingale and the position is flat. -/
def NoRoundTripManipulation (G : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → ∀ x : Fin n → ℝ,
    ∑ i, x i = 0 → 0 ≤ impactCost G t x

theorem quadForm_propagatorMatrix (G : ℝ → ℝ) (t x : Fin n → ℝ) :
    x ⬝ᵥ (propagatorMatrix G t *ᵥ x) = ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  simp only [dotProduct, mulVec, propagatorMatrix, of_apply, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **The impact cost is half the propagator quadratic form** (Gatheral 2010): for distinct
trading times, `impactCost G t x = ½ x ⬝ᵥ (Γ *ᵥ x)` with `Γᵢⱼ = G |tᵢ - tⱼ|`. -/
theorem impactCost_eq_half_quadForm (G : ℝ → ℝ) {t : Fin n → ℝ} (ht : Function.Injective t)
    (x : Fin n → ℝ) :
    impactCost G t x = 1 / 2 * (x ⬝ᵥ (propagatorMatrix G t *ᵥ x)) := by
  have hrow (i : Fin n) : x i * (impact G t x (t i) + G 0 * x i / 2) =
      (∑ j, if t j < t i then x i * (G (t i - t j) * x j) else 0) + 1 / 2 * (G 0 * x i ^ 2) := by
    simp only [impact, mul_add, mul_sum, mul_ite, mul_zero]
    ring
  have hkey (i j : Fin n) : x i * x j * G |t i - t j| =
      (if t j < t i then x i * (G (t i - t j) * x j) else 0) +
      (if t i < t j then x j * (G (t j - t i) * x i) else 0) +
      (if i = j then G 0 * x i ^ 2 else 0) := by
    rcases lt_trichotomy (t i) (t j) with h | h | h
    · rw [abs_of_neg (sub_neg.2 h), neg_sub, if_neg (not_lt.2 h.le), if_pos h,
        if_neg fun e ↦ h.ne (congrArg t e)]
      ring
    · obtain rfl := ht h
      simp only [sub_self, abs_zero, lt_self_iff_false, if_true, if_false]
      ring
    · rw [abs_of_pos (sub_pos.2 h), if_pos h, if_neg (not_lt.2 h.le),
        if_neg fun e ↦ h.ne (congrArg t e).symm]
      ring
  have hU : (∑ i, ∑ j, if t i < t j then x j * (G (t j - t i) * x i) else 0) =
      ∑ i, ∑ j, if t j < t i then x i * (G (t i - t j) * x j) else 0 := sum_comm
  have hD : (∑ i, ∑ j : Fin n, if i = j then G 0 * x i ^ 2 else 0) = ∑ i, G 0 * x i ^ 2 := by
    simp
  have hdiv : ∑ i, 1 / 2 * (G 0 * x i ^ 2) = 1 / 2 * ∑ i, G 0 * x i ^ 2 := (mul_sum ..).symm
  rw [quadForm_propagatorMatrix]
  simp only [impactCost, hrow, hkey, sum_add_distrib, hU, hD, hdiv]
  ring

theorem propagatorMatrix_isHermitian (G : ℝ → ℝ) (t : Fin n → ℝ) :
    (propagatorMatrix G t).IsHermitian :=
  IsHermitian.ext fun i j ↦ by simp [propagatorMatrix, abs_sub_comm]

/-- The propagator matrix is positive semidefinite iff its quadratic form is nonnegative (it is
always symmetric). -/
theorem posSemidef_propagatorMatrix_iff (G : ℝ → ℝ) (t : Fin n → ℝ) :
    (propagatorMatrix G t).PosSemidef ↔ ∀ x, 0 ≤ x ⬝ᵥ (propagatorMatrix G t *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [propagatorMatrix_isHermitian, true_and, star_trivial]

/-- **No price manipulation iff the propagator is positive semidefinite** (Gatheral 2010; the
discrete form): every finite schedule at distinct times has nonnegative impact cost exactly when
every propagator matrix `Γᵢⱼ = G |tᵢ - tⱼ|` of distinct times is positive semidefinite. -/
theorem noPriceManipulation_iff_posSemidef (G : ℝ → ℝ) :
    NoPriceManipulation G ↔
      ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosSemidef := by
  refine forall_congr' fun n ↦ forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  rw [posSemidef_propagatorMatrix_iff]
  refine forall_congr' fun x ↦ ?_
  rw [impactCost_eq_half_quadForm G ht]
  exact mul_nonneg_iff_of_pos_left (by norm_num)

/-- A positive semidefinite propagator admits no round-trip manipulation. -/
theorem NoPriceManipulation.noRoundTripManipulation {G : ℝ → ℝ} (h : NoPriceManipulation G) :
    NoRoundTripManipulation G :=
  fun n t ht x _ ↦ h n t ht x

/-- The cost of a schedule that closes the position, in expectation, with `S₀` the mean of the
(martingale) unaffected price: the unaffected-price term `S₀ ∑ xᵢ` vanishes, leaving the impact
cost. -/
theorem expected_roundTrip_cost (G : ℝ → ℝ) (t x : Fin n → ℝ) (S₀ : ℝ) (hx : ∑ i, x i = 0) :
    S₀ * ∑ i, x i + impactCost G t x = impactCost G t x := by
  rw [hx, mul_zero, zero_add]

/-! ### The exponential kernel is positive semidefinite -/

/-- The quadratic form of the exponential kernel over a finite set of times is nonnegative. The
proof peels off the latest time `m`: with `p` the latest of the others and
`a = exp (-ρ (t m - t p)) ≤ 1`, the Markov property `K m i = a · K p i` shows that the form is
that of the remaining times with the trade at `m` folded into `p` (as `a x m`), plus
`(1 - a²) (x m)²`. -/
theorem sum_exp_quadForm_nonneg {ι : Type*} [DecidableEq ι] {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ι → ℝ) :
    ∀ (k : ℕ) (s : Finset ι), s.card = k → ∀ x : ι → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, x i * x j * exp (-ρ * |t i - t j|) := by
  intro k
  induction k with
  | zero => intro s hs x; simp [card_eq_zero.1 hs]
  | succ k ih =>
    intro s hs x
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨a, rfl⟩ := card_eq_one.1 hs
      simpa using mul_self_nonneg (x a)
    obtain ⟨m, hm, hmax⟩ := exists_max_image s t (card_pos.1 (by omega))
    have hs' : (s.erase m).card = k := by simp [card_erase_of_mem hm, hs]
    obtain ⟨p, hp, hpmax⟩ := exists_max_image (s.erase m) t (card_pos.1 (by omega))
    have hpm : t p ≤ t m := hmax p (mem_of_mem_erase hp)
    set a := exp (-ρ * (t m - t p)) with ha
    have ha1 : a ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg hρ (sub_nonneg.2 hpm)])
    have ha0 : 0 ≤ a := (exp_pos _).le
    -- the Markov property of the kernel against the latest time
    have hmk (i : ι) (hi : i ∈ s.erase m) :
        exp (-ρ * |t m - t i|) = a * exp (-ρ * |t p - t i|) := by
      rw [abs_of_nonneg (sub_nonneg.2 (hmax i (mem_of_mem_erase hi))),
        abs_of_nonneg (sub_nonneg.2 (hpmax i hi)), ha, ← exp_add]
      congr 1
      ring
    set S := ∑ i ∈ s.erase m, x i * exp (-ρ * |t p - t i|) with hS
    -- split off the latest time
    have hsplit : ∑ i ∈ s, ∑ j ∈ s, x i * x j * exp (-ρ * |t i - t j|) =
        x m ^ 2 + 2 * (a * x m) * S +
          ∑ i ∈ s.erase m, ∑ j ∈ s.erase m, x i * x j * exp (-ρ * |t i - t j|) := by
      simp only [← add_sum_erase s _ hm, sub_self, abs_zero, mul_zero, exp_zero, mul_one,
        sum_add_distrib]
      have h1 : ∑ j ∈ s.erase m, x m * x j * exp (-ρ * |t m - t j|) = a * x m * S := by
        rw [hS, mul_sum]
        exact sum_congr rfl fun j hj ↦ by rw [hmk j hj]; ring
      have h2 : ∑ i ∈ s.erase m, x i * x m * exp (-ρ * |t i - t m|) = a * x m * S := by
        rw [← h1]
        exact sum_congr rfl fun j _ ↦ by rw [abs_sub_comm (t j) (t m)]; ring
      rw [h1, h2]
      ring
    -- the same form for the schedule with the latest trade folded into `p`
    have hfold : ∑ i ∈ s.erase m, ∑ j ∈ s.erase m,
          (x i + if i = p then a * x m else 0) * (x j + if j = p then a * x m else 0) *
            exp (-ρ * |t i - t j|) =
        (∑ i ∈ s.erase m, ∑ j ∈ s.erase m, x i * x j * exp (-ρ * |t i - t j|)) +
          2 * (a * x m) * S + (a * x m) ^ 2 := by
      have e1 : ∑ i ∈ s.erase m, ∑ j ∈ s.erase m,
          x i * (if j = p then a * x m else 0) * exp (-ρ * |t i - t j|) = (a * x m) * S := by
        calc _ = ∑ i ∈ s.erase m, x i * (a * x m) * exp (-ρ * |t i - t p|) :=
              sum_congr rfl fun i _ ↦ by
                refine (sum_eq_single_of_mem p hp (fun j _ hjp ↦ by simp [hjp])).trans ?_
                simp
          _ = _ := by
              rw [hS, mul_sum]
              exact sum_congr rfl fun i _ ↦ by rw [abs_sub_comm (t i) (t p)]; ring
      have e2 : ∑ i ∈ s.erase m, ∑ j ∈ s.erase m,
          (if i = p then a * x m else 0) * x j * exp (-ρ * |t i - t j|) = (a * x m) * S := by
        refine (sum_eq_single_of_mem p hp (fun i _ hip ↦ by simp [hip])).trans ?_
        rw [hS, mul_sum]
        exact sum_congr rfl fun j _ ↦ by simp; ring
      have e3 : ∑ i ∈ s.erase m, ∑ j ∈ s.erase m,
          (if i = p then a * x m else 0) * (if j = p then a * x m else 0) *
            exp (-ρ * |t i - t j|) = (a * x m) ^ 2 := by
        refine (sum_eq_single_of_mem p hp (fun i _ hip ↦ by simp [hip])).trans ?_
        refine (sum_eq_single_of_mem p hp (fun j _ hjp ↦ by simp [hjp])).trans ?_
        simp [sq]
      have hexp (i j : ι) : (x i + if i = p then a * x m else 0) *
            (x j + if j = p then a * x m else 0) * exp (-ρ * |t i - t j|) =
          x i * x j * exp (-ρ * |t i - t j|) +
          (x i * (if j = p then a * x m else 0) * exp (-ρ * |t i - t j|) +
            (if i = p then a * x m else 0) * x j * exp (-ρ * |t i - t j|)) +
          (if i = p then a * x m else 0) * (if j = p then a * x m else 0) *
            exp (-ρ * |t i - t j|) := by ring
      simp only [hexp, sum_add_distrib, e1, e2, e3]
      ring
    have key : 0 ≤ ∑ i ∈ s.erase m, ∑ j ∈ s.erase m,
          (x i + if i = p then a * x m else 0) * (x j + if j = p then a * x m else 0) *
            exp (-ρ * |t i - t j|) :=
      ih (s.erase m) hs' (fun i ↦ x i + if i = p then a * x m else 0)
    rw [hfold] at key
    rw [hsplit]
    nlinarith [mul_nonneg (sq_nonneg (x m)) (sub_nonneg.2 (by nlinarith : a ^ 2 ≤ 1))]

/-- **The exponential propagator is positive semidefinite**: for `ρ ≥ 0` the matrix
`exp (-ρ |tᵢ - tⱼ|)` of any finitely many times is `Matrix.PosSemidef` (the covariance of a
stationary Ornstein–Uhlenbeck process, here proved directly). -/
theorem posSemidef_propagatorMatrix_exp {ρ : ℝ} (hρ : 0 ≤ ρ) (t : Fin n → ℝ) :
    (propagatorMatrix (fun s ↦ exp (-ρ * s)) t).PosSemidef := by
  rw [posSemidef_propagatorMatrix_iff]
  intro x
  rw [quadForm_propagatorMatrix]
  exact sum_exp_quadForm_nonneg hρ t n univ (by simp) x

/-- **An exponentially decaying propagator admits no price manipulation**: the decay kernel
`exp (-ρ s)`, `ρ ≥ 0`, is positive semidefinite, hence no schedule has negative impact cost. -/
theorem noPriceManipulation_exp {ρ : ℝ} (hρ : 0 ≤ ρ) :
    NoPriceManipulation (fun s ↦ exp (-ρ * s)) :=
  (noPriceManipulation_iff_posSemidef _).2 fun _ t _ ↦ posSemidef_propagatorMatrix_exp hρ t

/-! ### The constant kernel: permanent linear impact -/

/-- **A permanent linear impact admits no price manipulation iff its coefficient is
nonnegative**: for the constant kernel `G ≡ c`, a trade moves the price by `c` per unit at every
later time, never decaying, and the impact cost of a schedule is `c/2 · (∑ xᵢ)²`. -/
theorem noPriceManipulation_const_iff (c : ℝ) :
    NoPriceManipulation (fun _ ↦ c) ↔ 0 ≤ c := by
  refine ⟨fun h ↦ ?_, fun hc ↦ (noPriceManipulation_iff_posSemidef _).2 fun n t _ ↦
    (posSemidef_propagatorMatrix_iff _ _).2 fun x ↦ ?_⟩
  · have h1 := (posSemidef_propagatorMatrix_iff _ _).1
      ((noPriceManipulation_iff_posSemidef _).1 h 1 (fun _ ↦ 0)
        fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ 1)
    rw [quadForm_propagatorMatrix] at h1
    simpa using h1
  · rw [quadForm_propagatorMatrix]
    have : ∑ i, ∑ j, x i * x j * c = c * (∑ i, x i) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    rw [this]
    exact mul_nonneg hc (sq_nonneg _)

/-! ### The Almgren–Chriss temporary impact is the memoryless propagator -/

/-- The memoryless propagator `g · 1_{s = 0}`: an impact that has decayed completely by the next
trade, the temporary impact of Almgren and Chriss. -/
noncomputable def memorylessKernel (g s : ℝ) : ℝ := if s = 0 then g else 0

theorem impact_memorylessKernel (g : ℝ) (t x : Fin n → ℝ) (s : ℝ) :
    impact (memorylessKernel g) t x s = 0 :=
  sum_eq_zero fun j _ ↦ by
    split_ifs with h
    · simp [memorylessKernel, (sub_pos.2 h).ne']
    · rfl

/-- **The Almgren–Chriss temporary impact is the memoryless propagator**: trading the increments
`xₖ₊₁ - xₖ` of an inventory path at the times `kΔ` against the memoryless kernel `(2η/Δ) 1_{s = 0}`
costs exactly the impact part `∑ₖ η ((xₖ₊₁ - xₖ)/Δ)² Δ` of `liquidationCost` (`c = 0`). The
risk term `c xₖ²` of `liquidationCost` is not an impact cost and is not represented. -/
theorem impactCost_memorylessKernel_eq_liquidationCost {N : ℕ} {Δ : ℝ} (η : ℝ) (hΔ : 0 < Δ)
    (x : Fin (N + 1) → ℝ) :
    impactCost (memorylessKernel (2 * η / Δ)) (fun k : Fin N ↦ (k : ℕ) * Δ)
        (fun k ↦ x k.succ - x k.castSucc) = liquidationCost N Δ η 0 x := by
  simp only [impactCost, impact_memorylessKernel, liquidationCost]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [memorylessKernel, ↓reduceIte, zero_add, zero_mul, add_zero]
  field_simp <;> ring

/-! ### A nonincreasing kernel that admits manipulation -/

/-- The indicator `1_{[0, 1]}`, a nonincreasing nonconvex propagator. -/
noncomputable def indicatorKernel (s : ℝ) : ℝ := if s ≤ 1 then 1 else 0

theorem antitone_indicatorKernel : Antitone indicatorKernel := by
  intro a b hab
  simp only [indicatorKernel]
  split_ifs <;> first | exact le_rfl | (exfalso; linarith) | norm_num

theorem injective_natCast_fin3 : Function.Injective fun i : Fin 3 ↦ ((i : ℕ) : ℝ) :=
  Nat.cast_injective.comp Fin.val_injective

/-- **A certified round-trip manipulation**: with the propagator `1_{[0, 1]}`, buying one unit at
time `0`, selling two at time `1` and buying one at time `2` closes the position and costs `-1`:
the trader is paid `1` in expectation. -/
theorem impactCost_indicator_roundTrip :
    impactCost indicatorKernel (fun i : Fin 3 ↦ ((i : ℕ) : ℝ)) ![1, -2, 1] = -1 := by
  rw [impactCost_eq_half_quadForm _ injective_natCast_fin3]
  simp [propagatorMatrix, dotProduct, mulVec, Fin.sum_univ_three, indicatorKernel] <;> norm_num

/-- **Nonincreasing propagators can admit round-trip manipulation**: `1_{[0, 1]}` is nonincreasing
and nonnegative, yet it admits a round trip of negative cost. -/
theorem not_noRoundTripManipulation_indicator : ¬ NoRoundTripManipulation indicatorKernel := by
  intro h
  have := h 3 (fun i : Fin 3 ↦ ((i : ℕ) : ℝ)) injective_natCast_fin3
    ![1, -2, 1] (by norm_num [Fin.sum_univ_three])
  rw [impactCost_indicator_roundTrip] at this
  norm_num at this

end Propagator

end MathFinLib
