/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Credit.DefaultTimeMesh

/-!
# Deterministic funding and the risky annuity

Pallavicini, Perini and Brigo give a continuous-funding valuation formula in §4.3.2.
For a constant funding rate and an interval-integrable function `lam`, its deterministic
discount kernel factors into the funding discount and `survivalFromIntensity lam`.
Integrating the unit stream gives the existing `Cox.cdsAnnuity`. The algebra works for
signed `lam` and oriented horizons. A survival interpretation assumes a nonnegative
intensity and a nonnegative horizon. For continuous positive intensity, the discrete
unit-stream roll converges to this integral as the funding mesh tends to zero.

## Main definitions

* `fundedUnitRoll` values the coupon and continuation recursively on a finite funding grid.

## Main results

* `tendsto_fundedUnitRoll` bounds the finite-grid error and proves the continuous limit.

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

namespace MathFinLib.Funding

open Real MeasureTheory intervalIntegral

/-- The funded discount of a deterministic stream: with funding rate `f` and intensity `lam`
integrable on `[0, T]`, `exp{−∫₀ˢ(f+lam)} = e^{−fs}·survivalFromIntensity lam s` for every `s` in
the
span of `0` and `T`. -/
private theorem fundedDiscount_eq {f : ℝ} {lam : ℝ → ℝ} {T : ℝ}
    (hlam : IntervalIntegrable lam volume 0 T) {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) T) :
    rexp (-(∫ u in (0:ℝ)..s, f + lam u)) = rexp (-(f * s)) * survivalFromIntensity lam s := by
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
has the same weighted integral under the risky annuity kernel at rate `f`. For an integrable
weighted stream this gives its deterministic valuation,
`∫₀ᵀ c(s)·exp{−∫₀ˢ(f+lam)} ds = ∫₀ᵀ c(s)·e^{−fs}·survivalFromIntensity lam s ds`. -/
theorem stream_eq_riskyAnnuityWeighted {c lam : ℝ → ℝ} {f T : ℝ}
    (hlam : IntervalIntegrable lam volume 0 T) :
    ∫ s in (0:ℝ)..T, c s * rexp (-(∫ u in (0:ℝ)..s, f + lam u))
      = ∫ s in (0:ℝ)..T, c s * rexp (-(f * s)) * survivalFromIntensity lam s := by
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

open Contracts Filter Topology
open scoped NNReal

/-- Value alive at grid date i, with m periods left. Each unit coupon accrues over one
period and is paid at its end if the modeled default had not occurred by its start. The continuation
is multiplied by the conditional probability of surviving that period. -/
noncomputable def fundedUnitRoll (f : ℝ) (lam : ℝ → ℝ) (t : ℕ → ℝ≥0) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, i =>
    Real.exp (-(f * ((t (i + 1) : ℝ) - t i))) *
      (((t (i + 1) : ℝ) - t i) +
        survivalFromIntensity lam (t (i + 1)) / survivalFromIntensity lam (t i) *
          fundedUnitRoll f lam t m (i + 1))

/-- The discrete funding recursion is the sum of discounted unit coupons weighted by survival
at the start of each period, for any grid starting at zero. -/
theorem fundedUnitRoll_eq_sum (f : ℝ) (lam : ℝ → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (h₀ : t 0 = 0) :
    fundedUnitRoll f lam t n 0 = ∑ i ∈ Finset.range n,
      Real.exp (-(f * t (i + 1))) * (((t (i + 1) : ℝ) - t i) * survivalFromIntensity lam (t i)) :=
          by
  let D (i : ℕ) := Real.exp (-(f * t i))
  let S (i : ℕ) := survivalFromIntensity lam (t i)
  let Y (i : ℕ) := D i * S i * fundedUnitRoll f lam t (n - i) i
  have step (i : ℕ) (hi : i ∈ Finset.range n) : Y i - Y (i + 1) =
      D (i + 1) * (((t (i + 1) : ℝ) - t i) * S i) := by
    have hn : n - i = (n - (i + 1)) + 1 := by have := Finset.mem_range.mp hi; omega
    have hdisc : D i * Real.exp (-(f * ((t (i + 1) : ℝ) - t i))) = D (i + 1) := by
      dsimp [D]
      rw [← Real.exp_add]
      congr 1
      ring
    have hS : S i ≠ 0 := (survivalFromIntensity_pos _ _).ne'
    dsimp only [Y]
    rw [hn, fundedUnitRoll]
    change D i * S i * (Real.exp _ * (_ + S (i + 1) / S i * _)) - _ = _
    rw [show D i * S i * (Real.exp (-(f * ((t (i + 1) : ℝ) - t i))) *
        (((t (i + 1) : ℝ) - t i) + S (i + 1) / S i *
          fundedUnitRoll f lam t (n - (i + 1)) (i + 1))) =
      D (i + 1) * S i * (((t (i + 1) : ℝ) - t i) +
        S (i + 1) / S i * fundedUnitRoll f lam t (n - (i + 1)) (i + 1)) by rw [← hdisc]; ring]
    field_simp
    ring
  calc _ = Y 0 - Y n := by simp [Y, D, S, h₀, fundedUnitRoll, survivalFromIntensity_zero]
       _ = ∑ i ∈ Finset.range n, (Y i - Y (i + 1)) := (Finset.sum_range_sub' Y n).symm
       _ = _ := Finset.sum_congr rfl step

/-- The opening-survival coupon recursion differs from the closing-survival CDS premium leg by
at most one mesh width times the discounted default losses. -/
theorem fundedUnitRoll_grid_bounds {lam : ℝ → ℝ} (hlam : Continuous lam) (hnonneg : ∀ s, 0 ≤ lam s)
    (f : ℝ) {t : ℕ → ℝ≥0} {n : ℕ} {T δ : ℝ} (hgrid : IsGridOfMesh t n T δ) :
    let D := fun u : ℝ≥0 ↦ Real.exp (-(f * u))
    let S := survivalFromIntensity lam
    cdsAnnuityGrid D S t n ≤ fundedUnitRoll f lam t n 0 ∧
      fundedUnitRoll f lam t n 0 ≤ cdsAnnuityGrid D S t n + δ * cdsLossesGrid D S t n := by
  let D := fun u : ℝ≥0 ↦ Real.exp (-(f * u))
  let S := survivalFromIntensity lam
  let Δ (i : ℕ) := (t (i + 1) : ℝ) - t i
  have hΔ (i : ℕ) : 0 ≤ Δ i := sub_nonneg.mpr (by exact_mod_cast hgrid.1 (Nat.le_succ i))
  have hS (i : ℕ) : 0 ≤ S (t i) - S (t (i + 1)) := by
    rw [show S = survivalFromIntensity lam from rfl, ← DefaultDensity.integral_defaultDensity hlam]
    exact intervalIntegral.integral_nonneg (by exact_mod_cast hgrid.1 (Nat.le_succ i))
      (fun _ _ ↦ DefaultDensity.defaultDensity_nonneg hnonneg _)
  change cdsAnnuityGrid D S t n ≤ _ ∧ _ ≤ cdsAnnuityGrid D S t n + δ * cdsLossesGrid D S t n
  rw [fundedUnitRoll_eq_sum f lam t n hgrid.2.1]
  unfold cdsAnnuityGrid cdsLossesGrid
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro i hi
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_nonneg.mp (hS i)) (hΔ i))
      (Real.exp_nonneg _)
  · have hb := mul_le_mul_of_nonneg_right (hgrid.2.2.2 i (Finset.mem_range.mp hi))
      (mul_nonneg (Real.exp_nonneg (-(f * t (i + 1)))) (hS i))
    change D (t (i+1)) * (Δ i * S (t i)) ≤ D (t (i+1)) * (Δ i * S (t (i+1))) +
      δ * (D (t (i+1)) * (S (t i) - S (t (i+1))))
    change Δ i * (D (t (i+1)) * _) ≤ _ at hb
    linarith

/-- As the funding-date mesh tends to zero, the discrete recursion converges to the continuous
unit stream discounted at the sum of the deterministic funding rate and default intensity. -/
theorem tendsto_fundedUnitRoll {lam : ℝ → ℝ} (hlam : Continuous lam) (hpos : ∀ s, 0 < lam s)
    (f : ℝ) {T : ℝ} (hT : 0 ≤ T) {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ fundedUnitRoll f lam (t k) (n k) 0) atTop
      (𝓝 (∫ s in (0:ℝ)..T, Real.exp (-(∫ u in (0:ℝ)..s, f + lam u)))) := by
  rw [unitStream_eq_cdsAnnuity (hlam.intervalIntegrable 0 T)]
  have ha := tendsto_cdsAnnuityGrid hlam f hT hgrid hδ
  have hL := tendsto_cdsLossesGrid hlam hpos f T hgrid hδ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha (by simpa using ha.add (hδ.mul hL))
    (fun k ↦ (fundedUnitRoll_grid_bounds hlam (fun s ↦ (hpos s).le) f (hgrid k)).1)
    (fun k ↦ (fundedUnitRoll_grid_bounds hlam (fun s ↦ (hpos s).le) f (hgrid k)).2)

end MathFinLib.Funding
