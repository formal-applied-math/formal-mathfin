/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Models.LocalVol.ForwardSmile
public import MathFinLib.Models.ModelFree.SVI.Durrleman.BlackSmile

/-! # The Dupire denominator and Durrleman's function

For a tilted implied-volatility smile and an SVI slice, matching total variance,
slope and curvature gives the same normalized density factor.

## Main results

* `SVI.durrleman_eq_one_add_smileDelta`: equality of the two factors at matching data.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014],
  Lemma 2.2.

## Tags

Dupire, Durrleman condition, total variance, SVI, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.SVI

/-- **`1 + smileDelta` is Durrleman's function.** The denominator deformation `1 + δ` of Dupire's
ratio on the tilted surface (`smileDelta`) has the algebraic form of Durrleman's `g`: at a
log-strike where the SVI slice and the tilted surface have the same total variance, slope and
curvature (`w'' = 2(εψ₁/√(T+T₀))²T`, the surface's constant `∂_kk w`), with the variance nonzero,
`durrleman p k = 1 + smileDelta σ ψ₁ T₀ ε k T`. -/
theorem durrleman_eq_one_add_smileDelta (p : Params) {σ ψ₁ T₀ ε k T : ℝ}
    (hw : variance p k = ForwardSmile.totalVar σ ψ₁ T₀ ε k T)
    (hw0 : ForwardSmile.totalVar σ ψ₁ T₀ ε k T ≠ 0)
    (hs : slope p k = ForwardSmile.wSlope σ ψ₁ T₀ ε T k)
    (hc : curvature p k = 2 * ((ε * ψ₁ / Real.sqrt (T + T₀)) ^ 2 * T)) :
    durrleman p k = 1 + ForwardSmile.smileDelta σ ψ₁ T₀ ε k T := by
  rw [durrleman, hw, hs, hc, ForwardSmile.smileDelta]
  field_simp
  ring

end MathFinLib.SVI
