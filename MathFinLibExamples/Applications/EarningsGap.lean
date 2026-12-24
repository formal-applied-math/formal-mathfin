/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Does an earnings gap need its own model?

A stock opens after its earnings at `100 e^{0.08}` or at `100 e^{-0.08}`. From the open on, its
log-price `X`, measured from `log 100`, follows the local volatility equation

`dX = -½ s(X)² dt + s(X) dB`, with `s(x) = 0.2 - x / 2` cut off at `0.1` and `0.3`.

The desk has one simulation for each of the two levels. Must the book with the unknown open be
simulated again, with the gap as a jump of the model?

No. On one space, with one driver `B`, the process from the unknown open is, almost surely and at
all times, the run from the level at which the stock opened (`gap_eq_run`). The value of a claim on
the whole path is the sum of the values of the two runs, each on the event that its level is the
open (`gap_value`). The gap may depend on anything that is known at the open.

**Illustrative.** The level `100`, the gap of 8% and the local volatility function `s`.

**Assumed.** Zero rates and dividends, and `B` is a Brownian motion under the pricing measure for a
filtration that knows the open at time zero. The existence of the runs (`exists_run`) also uses that
the filtration contains the null sets.

**Limits.** The two runs and the process from the unknown open are driven by the same `B`. That the
value is the average of two *prices*, computed on other spaces, needs the independence of the open
from `B` and uniqueness in law, and is not shown here.
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.EarningsGap

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- The local volatility function: `0.2 - x / 2`, cut off at `0.1` and `0.3`. -/
def localVol (x : ℝ) : ℝ := max (1 / 10) (min (3 / 10) (1 / 5 - x / 2))

lemma localVol_mem (x : ℝ) : 0 ≤ localVol x ∧ localVol x ≤ 3 / 10 :=
  ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (min_le_left _ _)⟩

lemma lipschitzWith_localVol : LipschitzWith (1 / 2) localVol := by
  have h : LipschitzWith (1 / 2) fun x : ℝ ↦ 1 / 5 - x / 2 := .of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show 1 / 5 - x / 2 - (1 / 5 - y / 2) = -(1 / 2) * (x - y) by
      ring, abs_mul]
    norm_num
  exact (h.const_min _).const_max _

/-- The drift `-½ s(x)²` of the log-price is Lipschitz, because `s` is Lipschitz and bounded. -/
lemma lipschitzWith_drift : LipschitzWith (3 / 20) fun x ↦ -(localVol x ^ 2) / 2 :=
  .of_dist_le_mul fun x y ↦ by
    have h1 := lipschitzWith_localVol.dist_le_mul x y
    have h2 := localVol_mem x
    have h3 := localVol_mem y
    rw [Real.dist_eq] at h1 ⊢
    push_cast at h1 ⊢
    rw [show -(localVol x ^ 2) / 2 - -(localVol y ^ 2) / 2
      = -((localVol x + localVol y) / 2) * (localVol x - localVol y) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by linarith)]
    calc (localVol x + localVol y) / 2 * |localVol x - localVol y| ≤ 3 / 10 * (1 / 2 * dist x y) :=
          mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
      _ = 3 / 20 * dist x y := by ring

/-- The drift of the equation, for a state with one coordinate. -/
def drift (_ : ℝ≥0) (x : Unit → ℝ) (_ : Unit) : ℝ := -(localVol (x ()) ^ 2) / 2

/-- The volatility of the equation, for one coordinate and one driver. -/
def vol (_ : ℝ≥0) (x : Unit → ℝ) (_ _ : Unit) : ℝ := localVol (x ())

lemma isLipschitzCoeff : IsLipschitzCoeff drift vol :=
  isLipschitzCoeff_scalar (σ := fun x _ ↦ localVol x) lipschitzWith_drift fun _ ↦
    lipschitzWith_localVol

/-- The log-price at the open: `0.08` after good earnings (`true`), `-0.08` after bad ones. -/
def level (good : Bool) (_ : Unit) : ℝ := if good then 8 / 100 else -(8 / 100)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ P}

/-- Each of the two runs exists. -/
theorem exists_run (h0 : nullsAlg mΩ P ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (good : Bool) : ∃ X, SolvesSDE hB drift vol X ∧ ∀ᵐ ω ∂P, X ω 0 = level good :=
  isLipschitzCoeff.exists_solvesSDE h0 hB hBc measurable_const

/-- **The process from the unknown open is the run from the level of the open**, almost surely at
all times. `good` says whether the earnings were good and is known at time zero. -/
theorem gap_eq_run (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {good : Ω → Bool}
    (hgood : Measurable[ℱ 0] good) {run : Bool → Ω → C(ℝ≥0, Unit → ℝ)}
    (hrun : ∀ g, SolvesSDE hB drift vol (run g)) (hrun0 : ∀ g, ∀ᵐ ω ∂P, run g ω 0 = level g)
    {X : Ω → C(ℝ≥0, Unit → ℝ)} (hX : SolvesSDE hB drift vol X)
    (hX0 : ∀ᵐ ω ∂P, X ω 0 = level (good ω)) : ∀ᵐ ω ∂P, X ω = run (good ω) ω := by
  refine hX.ae_eq_of_lipschitzWith hBc isLipschitzCoeff.exists_lipschitzWith
    (.piecewise hBc hgood hrun) ?_
  filter_upwards [hX0, ae_all_iff.2 hrun0] with ω h1 h2 using h1.trans (h2 _).symm

/-- **The value with the unknown open is the sum of the two runs**, each on the event that its
level is the open. The claim `H` may depend on the whole path. -/
theorem gap_value (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {good : Ω → Bool}
    (hgood : Measurable[ℱ 0] good) {run : Bool → Ω → C(ℝ≥0, Unit → ℝ)}
    (hrun : ∀ g, SolvesSDE hB drift vol (run g)) (hrun0 : ∀ g, ∀ᵐ ω ∂P, run g ω 0 = level g)
    {X : Ω → C(ℝ≥0, Unit → ℝ)} (hX : SolvesSDE hB drift vol X)
    (hX0 : ∀ᵐ ω ∂P, X ω 0 = level (good ω)) {H : C(ℝ≥0, Unit → ℝ) → ℝ}
    (hH : Integrable (fun ω ↦ H (X ω)) P) :
    ∫ ω, H (X ω) ∂P = ∫ ω in {ω | good ω = true}, H (run true ω) ∂P
      + ∫ ω in {ω | good ω = true}ᶜ, H (run false ω) ∂P := by
  have hm : MeasurableSet {ω | good ω = true} :=
    ℱ.le 0 _ (hgood (measurableSet_singleton true))
  have h := gap_eq_run hBc hgood hrun hrun0 hX hX0
  rw [← integral_add_compl hm hH]
  congr 1
  · exact setIntegral_congr_ae hm (h.mono fun ω h1 h2 ↦ by rw [h1, show good ω = true from h2])
  · refine setIntegral_congr_ae hm.compl (h.mono fun ω h1 h2 ↦ ?_)
    rw [h1, Bool.eq_false_of_not_eq_true h2]

end MathFinLib.Examples.EarningsGap
