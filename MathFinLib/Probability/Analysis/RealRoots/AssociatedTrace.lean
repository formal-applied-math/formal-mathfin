/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.RealRoots.ProductSignature
public import MathFinLib.Probability.Analysis.RealRoots.TraceForm
public import Mathlib.RingTheory.Trace.Basic

/-! # Weighted trace forms of associated polynomials

Replacing the defining polynomial by an associate gives an equivalent weighted trace form, hence
the same signature.

## Main results

* `weightedTraceForm_associated_equivalent`: if `f` and `g` are associated, the weighted trace forms
  of `f` and `g` against `q` are equivalent quadratic maps.
* `weightedTraceForm_associated_signature`: they have the same signature.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*][BasuPollackRoy2006]

## Tags

Hermite trace form, associated polynomial, signature, MSC 15A63, MSC 12D10
-/

@[expose] public section

namespace MathFinLib
open Polynomial

/-- Changing the defining polynomial by a unit preserves the weighted trace
form, including its degenerate directions. -/
theorem weightedTraceForm_associated_equivalent (f g q : ℝ[X])
    (h : Associated f g) :
    QuadraticMap.Equivalent (weightedTraceForm f q).toQuadraticMap
      (weightedTraceForm g q).toQuadraticMap := by
  let e := AdjoinRoot.algEquivOfAssociated ℝ f g h
  refine ⟨{ e.toLinearEquiv with map_app' := ?_ }⟩
  intro x
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, weightedTraceForm_apply]
  rw [← Algebra.trace_eq_of_algEquiv e]
  simp only [map_mul, ← aeval_algHom_apply]
  simp only [e, AdjoinRoot.algEquivOfAssociated_root]
  rfl

theorem weightedTraceForm_associated_signature (f g q : ℝ[X])
    (h : Associated f g) :
    formSignature (weightedTraceForm f q).toQuadraticMap =
      formSignature (weightedTraceForm g q).toQuadraticMap :=
  formSignature_eq_of_equivalent (weightedTraceForm_associated_equivalent f g q h)

end MathFinLib
