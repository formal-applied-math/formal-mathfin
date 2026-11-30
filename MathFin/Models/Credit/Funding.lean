/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Credit.Cox

/-!
# The continuous-funding limit

The funding-without-collateral limit of the funding pricing equation at continuous funding
(Pallavicini–Perini–Brigo §4.3.2): `V̄_t(0;F) = E_t[∫_t^T Π(u,u+du)·exp{−∫_t^u (f⁺_v +
λ^{C<I}_v) dv}]`. At a deterministic funding rate `f` (the source's borrowing rate `f⁺`, read
positive), a deterministic default intensity `lam` (the source's conditional intensity
`λ^{C<I}`, modelled here as a plain deterministic rate) and a deterministic payoff stream `c`,
the conditional expectation collapses and the value of the stream funded continuously is
`∫₀ᵀ c(s)·exp{−∫₀ˢ(f+lam)} ds`. This file proves that the funded value is the same stream read
against the risky annuity kernel at rate `f`, `∫₀ᵀ c(s)·e^{−fs}·hazardSurvival lam s ds`, so
the unit stream is exactly `Cox.cdsAnnuity f lam T` — the risky annuity at the funding rate.
The recursive funding pricing equation itself (§4.1, §4.4) and the funding valuation adjustment
`FVA = V̄(C;0) − V̄(C;F)` (§5) are not modelled: no stochastic exposure, no discrete funding
dates, no close-out default term. What is derived is the limit the recursion reaches in this
deterministic instance, not the recursion.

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

/-- **The continuous-funding limit for a deterministic stream**: a payoff stream `c` funded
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

/-- **The continuous-funding limit for the unit stream**: a unit payoff stream funded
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
