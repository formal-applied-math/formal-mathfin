/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Models.Credit.Cox

/-!
# Deterministic funding and the risky annuity

Pallavicini, Perini and Brigo give a continuous-funding valuation formula in §4.3.2.
For a constant funding rate and an interval-integrable function `lam`, its deterministic
discount kernel factors into the funding discount and `hazardSurvival lam`.
Integrating the unit stream gives the existing `Cox.cdsAnnuity`. The algebra works for
signed `lam` and oriented horizons. A survival interpretation assumes a nonnegative
intensity and a nonnegative horizon. The proof starts with the displayed integral;
convergence of discrete funding dates remains open here.

## Main results

* `stream_eq_riskyAnnuityWeighted`: a deterministic payoff stream funded continuously at
  deterministic rate `f` against intensity `lam` equals the survival-weighted stream at
  rate `f`.
* `unitStream_eq_cdsAnnuity`: the funded unit stream is `Cox.cdsAnnuity` at the funding rate.
* `unitStream_const_eq_cdsAnnuity`: at flat funding and flat intensity the funded discount
  collapses to one rate, `∫₀ᵀ e^{−(f+lam)s} ds = Cox.cdsAnnuity f (fun _ ↦ lam) T`, with no
  hypotheses.

## References

* [A. Pallavicini, D. Perini and D. Brigo, *Funding Valuation Adjustment: a consistent framework
  including CVA, DVA, collateral, netting rules and re-hypothecation*][PallaviciniPeriniBrigo2011],
  §4.3.2 (the continuous-funding limit; the stream identity below states its printed form at
  `t = 0` in the deterministic case)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 9 (FVA and MVA defined
  narratively; no formula is taken from it)

## Tags

funding valuation adjustment, continuous funding limit, FVA, risky annuity, CDS annuity,
funding rate, default intensity, MSC 91G40, JEL G32
-/

@[expose] public section

namespace MathFin.Funding

open Real MeasureTheory intervalIntegral

/-- The funded discount of a deterministic stream: with funding rate `f` and intensity `lam`
integrable on `[0, T]`, `exp{−∫₀ˢ(f+lam)} = e^{−fs}·hazardSurvival lam s` for every `s` in the
span of `0` and `T`. -/
private theorem fundedDiscount_eq {f : ℝ} {lam : ℝ → ℝ} {T : ℝ}
    (hlam : IntervalIntegrable lam volume 0 T) {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) T) :
    rexp (-(∫ u in (0:ℝ)..s, f + lam u)) = rexp (-(f * s)) * hazardSurvival lam s := by
  have hlams : IntervalIntegrable lam volume 0 s :=
    hlam.mono_set (Set.uIcc_subset_uIcc (by simp) hs)
  have hexp : ∫ u in (0:ℝ)..s, f + lam u = f * s + ∫ u in (0:ℝ)..s, lam u := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ f) intervalIntegrable_const hlams,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hexp, neg_add, Real.exp_add]
  congr 1

/-- **Factorization for a deterministic stream**: a payoff stream `c` funded
continuously at the deterministic rate `f` against the deterministic default intensity `lam`
prices as the same stream read against the risky annuity kernel at rate `f`,
`∫₀ᵀ c(s)·exp{−∫₀ˢ(f+lam)} ds = ∫₀ᵀ c(s)·e^{−fs}·hazardSurvival lam s ds`. -/
theorem stream_eq_riskyAnnuityWeighted {c lam : ℝ → ℝ} {f T : ℝ}
    (hlam : IntervalIntegrable lam volume 0 T) :
    ∫ s in (0:ℝ)..T, c s * rexp (-(∫ u in (0:ℝ)..s, f + lam u))
      = ∫ s in (0:ℝ)..T, c s * rexp (-(f * s)) * hazardSurvival lam s := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [fundedDiscount_eq hlam hs]
  ring

/-- **The unit stream with deterministic funding**: a unit payoff stream funded
continuously at the rate `f` against intensity `lam` prices as the risky annuity at the
funding rate, `∫₀ᵀ exp{−∫₀ˢ(f+lam)} ds = Cox.cdsAnnuity f lam T`. -/
theorem unitStream_eq_cdsAnnuity {lam : ℝ → ℝ} {f T : ℝ}
    (hlam : IntervalIntegrable lam volume 0 T) :
    ∫ s in (0:ℝ)..T, rexp (-(∫ u in (0:ℝ)..s, f + lam u)) = Cox.cdsAnnuity f lam T := by
  have h := stream_eq_riskyAnnuityWeighted (c := fun _ : ℝ ↦ 1) (f := f) hlam
  simp only [one_mul] at h
  rw [Cox.cdsAnnuity]
  exact h

/-- **Flat funding and flat intensity**: with funding rate `f` and intensity `lam` constant,
the funded discount collapses to one flat rate and the funded unit stream is the risky annuity
at the funding rate, `∫₀ᵀ e^{−(f+lam)·s} ds = Cox.cdsAnnuity f (fun _ ↦ lam) T`, for every
horizon `T`. -/
theorem unitStream_const_eq_cdsAnnuity (f lam T : ℝ) :
    ∫ s in (0:ℝ)..T, rexp (-((f + lam) * s)) = Cox.cdsAnnuity f (fun _ ↦ lam) T := by
  rw [Cox.cdsAnnuity_eq_riskyAnnuity]
  rfl

end MathFin.Funding
