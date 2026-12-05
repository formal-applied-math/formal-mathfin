/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Strictly increasing knots

The nodes `x 0 < x 1 < ⋯ < x n` that a one-dimensional interpolation scheme is built on. The
natural cubic spline over pillars (`CubicSplineSmile`) and the piecewise-linear call-price
interpolant over quoted strikes (`CallPriceInterpolation`) both take their nodes from one
`IsKnots`, whichever way the nodes are named (pillar log-strikes, quoted strikes).

## Main definitions

* `IsKnots x n`: the nodes `x 0, …, x n` are strictly increasing, that is, `x` is strictly
  monotone on `{0, …, n}`.

## Main results

* `IsKnots.of_lt_succ`, `IsKnots.lt_succ`: `IsKnots x n` is the same as `x i < x (i + 1)` for
  every `i < n`.
* `IsKnots.mono`, `IsKnots.monotoneOn`: the first `m + 1` nodes of knots are knots, and the nodes
  are monotone on `{0, …, n}`.

## Tags

knots, nodes, strictly increasing sequence, interpolation, MSC 26A48
-/

@[expose] public section

namespace MathFin

open Set

/-- The nodes `x 0 < x 1 < ⋯ < x n` are strictly increasing. -/
def IsKnots (x : ℕ → ℝ) (n : ℕ) : Prop := StrictMonoOn x (Iic n)

namespace IsKnots

variable {x : ℕ → ℝ} {n m : ℕ}

/-- Knots are given by their consecutive gaps being positive. -/
theorem of_lt_succ (h : ∀ i < n, x i < x (i + 1)) : IsKnots x n :=
  show StrictMonoOn x (Iic n) from fun a _ b hb hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero => exact h a (by have := mem_Iic.1 hb; omega)
    | succ d ih =>
      have hb' := mem_Iic.1 hb
      exact (ih (mem_Iic.2 (by omega))).trans (h (a + d + 1) (by omega))

/-- Consecutive knots are strictly increasing. -/
theorem lt_succ (h : IsKnots x n) {i : ℕ} (hi : i < n) : x i < x (i + 1) :=
  h (mem_Iic.2 hi.le) (mem_Iic.2 hi) (Nat.lt_succ_self i)

/-- The first `m + 1` knots are knots. -/
theorem mono (h : IsKnots x n) (hmn : m ≤ n) : IsKnots x m :=
  StrictMonoOn.mono h (Iic_subset_Iic.2 hmn)

/-- Knots are monotone on `{0, …, n}`. -/
theorem monotoneOn (h : IsKnots x n) : MonotoneOn x (Iic n) :=
  StrictMonoOn.monotoneOn h

end IsKnots

end MathFin
