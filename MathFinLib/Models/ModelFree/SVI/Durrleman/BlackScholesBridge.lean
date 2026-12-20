/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.ModelFree.SVI.Durrleman.CallConvexity
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.Price

/-! # The certificate and MathFinLib's Black–Scholes price

Part of the SVI market bridge (#174).

`bsSmile` is `MathFinLib.bsCallPrice` with the SVI volatility substituted strike by strike, spot,
maturity
and discount factor normalised to one. `fullCertificateFormula_iff_bsSmile_convex`: the finite
sign formula holds exactly when `σ > 0`, `b ≥ 0`, `ρ² ≤ 1`, the variance is positive, and that
price is convex in the strike.

## Main definitions

* `bsSmile`: `MathFinLib.bsCallPrice` with the SVI volatility substituted strike by strike, spot,
maturity and
  discount factor normalised to one.

## Main results

* `blackCall_eq_bsCallFormula`: for `K > 0` and positive variance at `log K`, the forward-normalised
Black
  call `blackCall p K` is the Black–Scholes formula at the SVI volatility.
* `blackCall_eq_bsSmile` identifies the analytic smile with the canonical call value on that domain.
* `bsSmile_convex_iff`: for `σ > 0` and positive variance, `bsSmile p` is convex on `(0, ∞)` iff
  `durrleman p k ≥ 0` for all `k`.
* `fullCertificateFormula_iff_bsSmile_convex`: the finite sign formula holds iff `σ > 0`, `b ≥ 0`,
  `ρ² ≤ 1`, the variance is positive and `bsSmile p` is convex on `(0, ∞)`.

## References

* [R. Martin, *A polynomial-sign certificate for butterfly-free raw SVI*][MartinButterflyFreeSVI]
* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014], Lemma 2.2

## Tags

SVI smile, convex call price, butterfly arbitrage, Durrleman condition, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib
namespace SVI
open Real Set
open ForwardSmile (dpl dmi blackForm bsd1_eq_dpl)

/-- The SVI-smiled Black–Scholes price in MathFinLib's existing price API,
with spot, maturity and discount factor normalized to one. -/
noncomputable def bsSmile (p : Params) (K : ℝ) : ℝ :=
  MathFinLib.totalVarianceCall K 1 (variance p (Real.log K))

/-- At positive strikes and total variance the canonical smile is the Black–Scholes formula. -/
theorem bsSmile_eq_formula (p : Params) {K : ℝ} (hK : 0 < K)
    (hw : 0 < variance p (Real.log K)) :
    bsSmile p K = MathFinLib.bsCallFormula K 0 (rootVariance p (Real.log K)) 1 1 :=
  MathFinLib.totalVarianceCall_eq_formula hK one_pos hw

/-- A strike with zero total variance has the intrinsic normalized call value. -/
theorem bsSmile_eq_intrinsic_of_variance_eq_zero (p : Params) {K : ℝ}
    (hw : variance p (Real.log K) = 0) : bsSmile p K = max (1 - K) 0 := by
  rw [bsSmile, hw, totalVarianceCall_zero]

/-- **The forward-normalised Black call is the Black–Scholes call at the SVI volatility**: for
`K > 0` and positive variance at `log K`, `blackCall p K` is `bsCallFormula` at strike `K`, rate
`0`,
volatility `√w(log K)`, spot `1` and maturity `1`. -/
theorem blackCall_eq_bsCallFormula (p : Params) (K : ℝ) (hK : 0 < K)
    (hw : 0 < variance p (Real.log K)) :
    blackCall p K = MathFinLib.bsCallFormula K 0 (rootVariance p (Real.log K)) 1 1 := by
  have hd1 : MathFinLib.bsd1 1 K 0 (rootVariance p (Real.log K)) 1 =
      dpl (Real.log K) (variance p (Real.log K)) := by
    have h := bsd1_eq_dpl (F := 1) (k := Real.log K) one_ne_zero (rootVariance_pos p _ hw) one_pos
    rwa [one_mul, Real.exp_log hK, mul_one, rootVariance_sq p _ hw.le] at h
  have hd2 : MathFinLib.bsd2 1 K 0 (rootVariance p (Real.log K)) 1 =
      dmi (Real.log K) (variance p (Real.log K)) := by
    rw [MathFinLib.bsd2, hd1]
    simp only [Real.sqrt_one, mul_one, dpl_eq_rootVariance, dmi_eq_rootVariance]
    ring
  simp [blackCall, ForwardSmile.blackForm, MathFinLib.bsCallFormula, hd1, hd2, Real.exp_log hK]

/-- Where total variance is positive, the analytic Black form is the canonical smiled call. -/
theorem blackCall_eq_bsSmile (p : Params) (K : ℝ) (hK : 0 < K)
    (hw : 0 < variance p (Real.log K)) : blackCall p K = bsSmile p K :=
  (blackCall_eq_bsCallFormula p K hK hw).trans (bsSmile_eq_formula p hK hw).symm

/-- The certificate applies to the existing Black–Scholes function with SVI
volatility substituted strike by strike, not a constant-volatility derivative. -/
theorem bsSmile_convex_iff (p : Params) (hs : 0 < p.sigma)
    (hw : ∀ k : ℝ, 0 < variance p k) :
    ConvexOn ℝ (Ioi 0) (bsSmile p) ↔ ∀ k : ℝ, 0 ≤ durrleman p k := by
  have he : EqOn (blackCall p) (bsSmile p) (Ioi 0) :=
    fun K hK ↦ blackCall_eq_bsSmile p K hK (hw _)
  constructor
  · intro hc
    exact (blackCall_convex_iff p hs hw).mp (hc.congr he.symm)
  · intro hg
    exact ((blackCall_convex_iff p hs hw).mpr hg).congr he

theorem fullCertificateFormula_iff_bsSmile_convex (p : Params) :
    fullCertificateFormula.eval p = true ↔
      0 < p.sigma ∧ 0 ≤ p.b ∧ 0 ≤ 1-p.rho^2 ∧
      (∀ k : ℝ, 0 < variance p k) ∧ ConvexOn ℝ (Ioi 0) (bsSmile p) := by
  rw [fullCertificateFormula_iff]
  constructor
  · rintro ⟨hs,hb,hr,hw,hg⟩
    exact ⟨hs,hb,hr,hw,(bsSmile_convex_iff p hs hw).mpr hg⟩
  · rintro ⟨hs,hb,hr,hw,hc⟩
    exact ⟨hs,hb,hr,hw,(bsSmile_convex_iff p hs hw).mp hc⟩

end SVI
end MathFinLib
