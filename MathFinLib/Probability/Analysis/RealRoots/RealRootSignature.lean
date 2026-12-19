/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.RealRoots.RealRootTrace
public import MathFinLib.Probability.Analysis.RealRoots.RankOneSignature
public import MathFinLib.Probability.Analysis.RealRoots.TraceForm

/-! # A repeated real root contributes one sign

On `ℝ[X]/((X − c)ʳ)` the weighted trace form has signature `SignType.sign (q c)`, whatever the
multiplicity `r`.

## Main results

* `realRootEval_aeval`: for `r > 0`, `realRootEval c r hr` sends the class of `q` in
  `AdjoinRoot ((X - C c)^r)` to `q.eval c`.
* `weightedTraceForm_realRoot_signature`: for `r > 0`, the weighted trace form of `(X - C c)^r`
  with weight `q` has signature `SignType.sign (q.eval c)`, whatever `r` is.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*][BasuPollackRoy2006]

## Tags

repeated real root, trace form signature, multiplicity, MSC 15A63, MSC 12D10
-/

@[expose] public section

namespace MathFinLib
open Polynomial

theorem realRootEval_aeval (c : ℝ) (r : ℕ) (hr : 0 < r) (q : ℝ[X]) :
    realRootEval c r hr (aeval (AdjoinRoot.root ((X-C c)^r)) q) = q.eval c := by
  rw [AdjoinRoot.aeval_eq, realRootEval_mk]

/-- A repeated real root contributes exactly sign(q(c)), not multiplicity
 times that sign, to the weighted trace-form signature. -/
theorem weightedTraceForm_realRoot_signature (c : ℝ) (r : ℕ) (hr : 0 < r) (q : ℝ[X]) :
    formSignature (weightedTraceForm ((X-C c)^r) q).toQuadraticMap = SignType.sign (q.eval c) := by
  have hf : (X-C c)^r ≠ (0 : ℝ[X]) := pow_ne_zero _ (X_sub_C_ne_zero c)
  let pb := AdjoinRoot.powerBasis hf
  let : FiniteDimensional ℝ (AdjoinRoot ((X-C c)^r)) := Module.Finite.of_basis pb.basis
  have hQ (x : AdjoinRoot ((X-C c)^r)) :
      (weightedTraceForm ((X-C c)^r) q).toQuadraticMap x =
        ((r : ℝ)*q.eval c) * (realRootEval c r hr x)^2 := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, weightedTraceForm_apply,
      trace_realRoot_component c r hr]
    simp only [map_mul, realRootEval_aeval]
    ring
  have hh := formSignature_rankOne (weightedTraceForm ((X-C c)^r) q).toQuadraticMap
    (realRootEval c r hr).toLinearMap 1 (by simp) ((r : ℝ)*q.eval c) hQ
  rw [hh, sign_mul, sign_pos (by exact_mod_cast hr), one_mul]

end MathFinLib
