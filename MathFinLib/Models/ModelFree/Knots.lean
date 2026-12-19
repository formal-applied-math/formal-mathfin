/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Monotone

/-!
# The knot structure shared by the spline, the interpolant and the quotes

A smile dataset is `n + 1` knots: nodes, the values carried at them, and the strict
monotonicity of the nodes across `0, …, n`. One structure carries them together, the count
as its type parameter, so the natural cubic spline (`CubicSplineSmile.lean`), the
arbitrage-free call-price interpolant (`CallPriceInterpolation.lean`) and its quote
predicate consume the same object instead of each carrying nodes, values, a count and a
monotonicity hypothesis separately.

`restrict` keeps the same node and value functions and shrinks the monotonicity to an
initial segment — the shape the interpolant's induction on the number of segments needs,
and the reason the node and value functions are total rather than `Fin (n + 1)`-indexed.

## Main definitions

* `Knots n` — the knot structure: `node`, `value`, `node_mono`.
* `Knots.restrict` — the same node and value functions, monotone on the smaller range.

## Main results

* `Knots.node_restrict`, `Knots.value_restrict` — restricting keeps the node and value
  functions, so a statement about the restricted knots is a statement about the same data.

## References

The consumers carry the mathematics and its sources: [J. Stoer and R. Bulirsch,
*Introduction to Numerical Analysis*][StoerBulirsch2002], §2.4.2, for the spline, and
[N. Kahalé, *An arbitrage-free interpolation of volatilities*][Kahale2004] for the
interpolant.

## Tags

knots, pillar data, smile interpolation, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

variable {n m : ℕ}

/-- **One set of knots**: `n + 1` nodes, the values carried at them, and the nodes strictly
increasing across `0, …, n`. The cubic-spline smile and the arbitrage-free call-price
interpolant consume this structure; nodes, values and the monotonicity hypothesis are its
fields, and the count is the type parameter `n`. -/
structure Knots (n : ℕ) where
  /-- The nodes, for example the pillar strikes of a quoted smile. -/
  node : ℕ → ℝ
  /-- The values carried at the nodes, for example the quoted prices. -/
  value : ℕ → ℝ
  /-- The nodes are strictly increasing across the knot range. -/
  node_mono : StrictMonoOn node (Set.Iic n)


/-- The same nodes and values, with the monotonicity restricted to `0, …, m` for `m ≤ n`. -/
def Knots.restrict (q : Knots n) (hmn : m ≤ n) : Knots m where
  node := q.node
  value := q.value
  node_mono := q.node_mono.mono (Set.Iic_subset_Iic.2 hmn)

@[simp] theorem Knots.node_restrict (q : Knots n) (hmn : m ≤ n) :
    (q.restrict hmn).node = q.node := rfl

@[simp] theorem Knots.value_restrict (q : Knots n) (hmn : m ≤ n) :
    (q.restrict hmn).value = q.value := rfl

end MathFinLib
