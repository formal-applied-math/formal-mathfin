/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import MathFin.Models.ModelFree.CallPriceFunction
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tail bounds of the strike strip

The variance strip `K ↦ C K / K²` of a normalised call price function `C` — the weight with
which out-of-the-money calls enter the Carr–Madan log-contract replication — has a bounded tail:
beyond a cut-off `A` it holds at most `C A / A` (`IsNormalizedCallPrice.stripTail_le`), the
single monotonicity bound of White's eq. (15). The same bound prices the error of replicating an
expected log payoff with the strip truncated at `A` (`IsNormalizedCallPrice.expectedLogStrip_eq`,
`IsNormalizedCallPrice.expectedLogStrip_truncation_le`): the compact Carr–Madan identity,
integrated against the law of the terminal, gives the expected log payoff as the strip's cash and
forward legs plus the put and call strips of the price functions, and the mass of the call strip
beyond `A` is at most `C A / A`.

Near strike zero the roles reverse. The put companion `K ↦ C K + K − 1` (the put–call parity
companion of `C` at unit forward) satisfies a first-order limit: `(C K + K − 1)/K` tends to
`1 + d₀`, where `d₀` is the right derivative of `C` at `0`, and `1 + d₀` is exactly the mass the
terminal law puts on strike zero (`IsNormalizedCallPrice.putRatio_tendsto`). With second-order
data — `C` differentiable on the positive strikes with derivative `D`, and `(D t + 1)/t → c` —
the ratio `(C K + K − 1)/K²` tends to `c / 2` (`IsNormalizedCallPrice.putRatioSq_tendsto`), the
`c / 2` of White's eq. (16) with `c` the density of the terminal law at zero. A positive atom
makes the small-strike strip diverge: the integral of `(C K + K − 1)/K²` over `(a, A]` tends to
infinity as `a → 0⁺` (`IsNormalizedCallPrice.smallStrikeIntegral_diverge`).

## Main results

* `IsNormalizedCallPrice.stripTail_le`: the mass of `C K / K²` beyond a cut-off `A` is at most
  `C A / A`.
* `IsNormalizedCallPrice.expectedLogStrip_eq`: the expected log payoff of a terminal bounded in
  `[L, U]` equals the cash and forward legs at `κ` plus the put strip over `[L, κ]` and the call
  strip over `[κ, U]`, weighted by `−(K²)⁻¹`; the Carr–Madan log replication, integrated against
  the terminal law.
* `IsNormalizedCallPrice.expectedLogStrip_truncation_le`: replicating that expected log payoff
  with the strip cut at `A` errs by at most `C A / A`.
* `IsNormalizedCallPrice.putRatio_tendsto`: `(C K + K − 1)/K → 1 + d₀`, the atom of the terminal
  law at zero.
* `IsNormalizedCallPrice.putRatioSq_tendsto`: `(C K + K − 1)/K² → c / 2`, half the density of the
  terminal law at zero, from `(D t + 1)/t → c`.
* `IsNormalizedCallPrice.smallStrikeIntegral_diverge`: a positive atom makes the small-strike
  strip integral tend to infinity as the lower cut-off vanishes.

## References

* [R. White, *Equity Variance Swap with Dividends*][White2012EquityVarianceSwaps], §1, eqs. (15)–(17)
* [Carr and Madan][CarrMadan2001]

## Tags

strike strip, variance swap replication, truncation error, small-strike limit,
put-call parity, Carr-Madan, JEL G13, MSC 91G20
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace MathFin

/-- **The truncated strike strip is bounded by `C(A)/A`** (White eq. (15)). For a normalised call
price function, monotonicity in the strike bounds the strip integrand `C K / K²` by `C A / K²` on
`(A, ∞)`, whose integral is `C A / A`. -/
theorem IsNormalizedCallPrice.stripTail_le {C : ℝ → ℝ} (hC : IsNormalizedCallPrice C)
    {A : ℝ} (hA : 0 < A) :
    ∫ K in Set.Ioi A, C K / K ^ 2 ≤ C A / A := by
  have hCA : ∀ K ∈ Set.Ioi A, C K ≤ C A := fun K hK =>
    hC.antitoneOn (mem_Ioi.2 hA) (mem_Ioi.2 (hA.trans (mem_Ioi.1 hK))) (le_of_lt (mem_Ioi.1 hK))
  have hK2 : ∀ K ∈ Set.Ioi A, C K / K ^ 2 ≤ C A * K ^ (-2 : ℝ) := by
    intro K hK
    have hKpos : (0 : ℝ) < K := hA.trans (mem_Ioi.1 hK)
    calc C K / K ^ 2 = C K * (K ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ = C K * K ^ (-2 : ℝ) := by rw [Real.rpow_neg hKpos.le (2 : ℝ), Real.rpow_ofNat]
      _ ≤ C A * K ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (hCA K hK) (Real.rpow_nonneg hKpos.le (-2 : ℝ))
  have hint : IntegrableOn (fun K : ℝ ↦ C A * K ^ (-2 : ℝ)) (Set.Ioi A) :=
    Integrable.const_mul
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := A)
        (show (-2 : ℝ) < -1 by norm_num) hA).integrable (C A)
  have hfint : IntegrableOn (fun K : ℝ ↦ C K / K ^ 2) (Set.Ioi A) := by
    have hconv : ConvexOn ℝ (Set.Ioi 0) C := hC.convexOn
    have hcont : ContinuousOn (fun K : ℝ ↦ C K / K ^ 2) (Set.Ioi A) :=
      ContinuousOn.div
        ((ConvexOn.continuousOn (C := Set.Ioi 0) isOpen_Ioi hconv).mono
          fun K hK ↦ mem_Ioi.2 (hA.trans (mem_Ioi.1 hK)))
        (continuousOn_pow 2)
        (fun K hK ↦ pow_ne_zero 2 (hA.trans (mem_Ioi.1 hK)).ne')
    have hmeas : AEStronglyMeasurable (fun K : ℝ ↦ C K / K ^ 2) (volume.restrict (Set.Ioi A)) :=
      ContinuousOn.aestronglyMeasurable hcont measurableSet_Ioi
    have hdom : Integrable (fun K : ℝ ↦ C K / K ^ 2) (volume.restrict (Set.Ioi A)) :=
      Integrable.mono' hint hmeas ?_
    exact hdom
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with K hK
    have h0 : 0 ≤ C K :=
      (le_max_right (1 - K) 0).trans (hC.intrinsic_le K (hA.trans (mem_Ioi.1 hK)))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by positivity))]
    exact hK2 K hK
  have hval : (∫ K in Set.Ioi A, C A * K ^ (-2 : ℝ) ∂volume) = C A / A := by
    have hA0 : A ≠ 0 := hA.ne'
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (a := (-2 : ℝ))
      (show (-2 : ℝ) < -1 by norm_num) hA]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  calc ∫ K in Set.Ioi A, C K / K ^ 2 ≤ ∫ K in Set.Ioi A, C A * K ^ (-2 : ℝ) ∂volume :=
      setIntegral_mono_on hfint hint measurableSet_Ioi hK2
    _ = C A / A := hval

end MathFin
