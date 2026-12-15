/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.PutGreeks
public import MathFin.Models.BlackScholes.American.AmericanPutEuropeanBound
public import MathFin.Models.BlackScholes.American.Stopping.Canonical.StrictExerciseGeometry
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary
public import MathFin.Models.BlackScholes.BlackScholesPhysical
public import MathFin.Models.BlackScholes.Market

/-!
# The strict American premium over the European put

`AmericanPutEuropeanBound.lean` bounds the American put value below by the Black–Scholes
European put and discloses strictness as not proved. This file turns the bound strict: with
`r > 0` the early-exercise premium of the American put over the European put is positive, on
the parameter sets stated below. The region hypotheses become empty at `r = 0`, where
classically no premium exists.

Three results. First, the closed-form European put is strictly below its intrinsic value
`K - S` once the spot is below the discount gap `K * (1 - e^{-rT})`
(`bsP_lt_intrinsic_of_deep_in_the_money`): only the range of the normal CDF enters, so the
step is elementary. Second, on the model side the strictness holds at every spot strictly
below the exercise threshold, a model-dependent region distinct from the deep-in-the-money
strip of the first result: the threshold of the stopping tower identifies the region where
the value equals the payoff
(`exerciseSet_eq_interval`), and
`K - S - bsP` is strictly decreasing in the spot (`hasDerivAt_bsP_S`, `Phi_pos`), so at every
spot below the threshold the European closed form is strictly under the payoff the American
value equals there (`bsP_lt_americanPutValue_of_lt_exerciseThreshold`,
`bsP_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold`). The canonical boundary of the
constructed Brownian model is strictly positive at positive maturities
(`canonicalStockBoundary_pos`), so that region is nonempty. Third, the strictness lifts to the
Black–Scholes market of `Market.lean`: the market price of the European put equals `bsP` at
the Girsanov pricing measure (`price_europeanPut_constGirsanovMeasure`), strictly below the
intrinsic value `K - S`, which the tower value dominates
(`price_europeanPut_lt_americanPutValue_of_deep_in_the_money`).

Not proved here: the Carr–Jarrow–Myneni integral decomposition of the premium; strictness at
spots of the continuation region above the deep-in-the-money strip; strictness at the
threshold spot or above, the threshold spot itself being an exercise spot; and that `r > 0`
is necessary for a premium (the regions named here simply become empty at `r = 0`).

## Main results

* `bsP_lt_intrinsic_of_deep_in_the_money`: the closed form is strictly below `K - S` when
  `S < K * (1 - e^{-rT})`.
* `bsP_lt_americanPutValue_of_lt_exerciseThreshold`: the tower value is strictly above the
  closed form at every spot strictly below the exercise threshold.
* `bsP_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold`: the same on the constructed
  Brownian model's usual filtration.
* `brownianUsualExerciseBoundary_canonical_pos`: the canonical exercise boundary is strictly
  positive.
* `MathFin.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money`:
  the market price of the European put is strictly below the American tower value on the
  deep-in-the-money strip.

## References

* [P. Carr, R. A. Jarrow and R. Myneni, *Alternative characterizations of American put
  options*][CarrJarrowMyneni1992]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 11
* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998], §2.5

## Tags

American put, early exercise premium, strict inequality, exercise region, Black-Scholes market,
MSC 91G20, MSC 60G40, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory Set Boundary
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The Black–Scholes put closed form is strictly below its intrinsic value in the deep
in-the-money strip.** For `r > 0`, `T > 0`, `S > 0` with `S < K * (1 - e^{-rT})`, the closed
form `bsP K r σ S T` is strictly below `K - S`. Only the range `Φ ≤ 1` of the normal CDF
enters, so no hypothesis on `σ` is needed: inside the strip the decomposition
`K - S - bsP = K * (1 - e^{-rT}) + K * e^{-rT} * (1 - Φ(-d₂)) - S * Φ(d₁)` is positive. The
theorem claims the strip only; it does not locate the full positivity region of the
decomposition. -/
theorem bsP_lt_intrinsic_of_deep_in_the_money {K r σ S : ℝ} {T : ℝ≥0}
    (hr : 0 < r) (hT : 0 < (T : ℝ)) (hS : 0 < S)
    (hregion : S < K * (1 - Real.exp (-(r * T)))) :
    bsP K r σ S T < K - S := by
  have hK : 0 < K := by
    have hgap0 : 0 < 1 - Real.exp (-(r * T)) := by
      have hexp : Real.exp (-(r * T)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [mul_pos hr hT] : -(r * T) < 0)
      linarith
    have hprod : 0 < K * (1 - Real.exp (-(r * T))) := lt_trans hS hregion
    by_contra hle
    exact absurd hprod
      (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hgap0.le))
  have hgap : 0 < 1 - Real.exp (-(r * T)) := by
    have hexp : Real.exp (-(r * T)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [mul_pos hr hT] : -(r * T) < 0)
    linarith
  have hΦ2 : Phi (-bsd2 S K r σ T) ≤ 1 := Phi_le_one _
  have hΦ1 : Phi (bsd1 S K r σ T) ≤ 1 := Phi_le_one _
  have hpar : Phi (bsd1 S K r σ T) = 1 - Phi (-bsd1 S K r σ T) := by
    rw [← Phi_add_Phi_neg]; ring
  have hsplit : K - S - bsP K r σ S T
      = K * (1 - Real.exp (-(r * T)))
        + K * Real.exp (-(r * T)) * (1 - Phi (-bsd2 S K r σ T))
        - S * Phi (bsd1 S K r σ T) := by
    rw [bsP, hpar]; ring
  have hmid : 0 ≤ K * Real.exp (-(r * T)) * (1 - Phi (-bsd2 S K r σ T)) :=
    mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (sub_nonneg.mpr hΦ2)
  have hΦ1' : S * Phi (bsd1 S K r σ T) ≤ S := by
    simpa using mul_le_mul_of_nonneg_left hΦ1 hS.le
  have hfin : 0 < K * (1 - Real.exp (-(r * T))) - S := by linarith
  linarith

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ}
  {K r σ S : ℝ} {T : ℝ≥0}

/-- **The tower value is strictly above the European closed form at every spot strictly
below the exercise threshold.**
For `K > 0`, `r > 0`, `σ > 0`, `T > 0`, `S > 0` at any spot below the exercise threshold of the
`(K, r, q = 0, σ)` tower, the closed form `bsP K r σ S T` is strictly below the American put
value. The threshold itself is an exercise spot (`exerciseSet_eq_interval`), so the spot
monotone `K - s - bsP K r σ s T`, strictly decreasing because its derivative is `-Φ(d₁) < 0`,
is nonnegative at the threshold; strict antitonicity pushes the positivity down to `S`. The
pointwise bound `hbound` is `bsP_le_brownianUsualAmericanPut` on the constructed model. -/
theorem bsP_lt_americanPutValue_of_lt_exerciseThreshold
    (hWm : Measurable W.uncurry) (hzero : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hK : 0 < K) (hr : 0 < r) (hσ : 0 < σ) (hS : 0 < S) (hT : 0 < (T : ℝ))
    (hbound : ∀ u : ℝ, 0 < u → bsP K r σ u T ≤ americanPutValue P 𝓕 W K r 0 σ u T)
    (hregion : S < exerciseThreshold P 𝓕 W K r 0 σ T) :
    bsP K r σ S T < americanPutValue P 𝓕 W K r 0 σ S T := by
  have hthr : 0 < exerciseThreshold P 𝓕 W K r 0 σ T := hS.trans hregion
  have hset : exerciseSet P 𝓕 W K r 0 σ T
      = Icc 0 (exerciseThreshold P 𝓕 W K r 0 σ T) :=
    exerciseSet_eq_interval (P := P) (𝓕 := 𝓕) (W := W) (K := K) (r := r) (q := 0) (σ := σ)
      (T := T) hWm hzero hK.le hr.le
  have hmemS : S ∈ exerciseSet P 𝓕 W K r 0 σ T := by
    rw [hset]; exact ⟨le_of_lt hS, le_of_lt hregion⟩
  have hvalS : americanPutValue P 𝓕 W K r 0 σ S T = K - S := hmemS.2.2
  have hmemT : exerciseThreshold P 𝓕 W K r 0 σ T ∈ exerciseSet P 𝓕 W K r 0 σ T := by
    rw [hset]; exact ⟨le_of_lt hthr, le_rfl⟩
  have hbT := hbound _ hthr
  rw [hmemT.2.2] at hbT
  have hg : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun s : ℝ => K - s - bsP K r σ s T) (-(Phi (bsd1 s K r σ T))) s := by
    intro s hs
    have hp := hasDerivAt_bsP_S (K := K) (r := r) (σ := σ) hK hσ hs hT
    have h2 := ((hasDerivAt_const (c := K) s).sub (hasDerivAt_id s)).sub hp
    rwa [show ((0 : ℝ) - 1) - (Phi (bsd1 s K r σ T) - 1)
        = -(Phi (bsd1 s K r σ T)) from by ring] at h2
  have hcont : ContinuousOn (fun s : ℝ => K - s - bsP K r σ s T) (Ioi 0) := by
    intro s hs; exact (hg s hs).continuousAt.continuousWithinAt
  have hdw : ∀ s ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt (fun s : ℝ => K - s - bsP K r σ s T)
        (-(Phi (bsd1 s K r σ T))) (interior (Ioi (0 : ℝ))) s := by
    intro s hs
    rw [interior_Ioi] at hs ⊢
    exact (hg s hs).hasDerivWithinAt
  have hneg : ∀ s ∈ interior (Ioi (0 : ℝ)), -(Phi (bsd1 s K r σ T)) < 0 := by
    intro s hs
    rw [interior_Ioi] at hs
    exact neg_lt_zero.mpr (Phi_pos _)
  have hanti : StrictAntiOn (fun s : ℝ => K - s - bsP K r σ s T) (Ioi 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) hcont hdw hneg
  have hgt := hanti (mem_Ioi.mpr hS) (mem_Ioi.mpr hthr) hregion
  have hfin : 0 < K - S - bsP K r σ S T := by linarith
  rw [hvalS]; linarith

/-- **The constructed Brownian model's put value is strictly above the European closed form
at every spot strictly below its exercise threshold.** The instance of
`bsP_lt_americanPutValue_of_lt_exerciseThreshold` at the usual filtration of `brownian`, with
the pointwise bound `bsP_le_brownianUsualAmericanPut`. -/
theorem bsP_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold {K r σ S : ℝ} {T : ℝ≥0}
    (hK : 0 < K) (hr : 0 < r) (hσ : 0 < σ) (hS : 0 < S) (hT : 0 < (T : ℝ))
    (hregion : S < brownianUsualExerciseBoundary K r 0 σ T) :
    bsP K r σ S T < brownianUsualAmericanPut K r 0 σ S T := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  exact bsP_lt_americanPutValue_of_lt_exerciseThreshold
    (P := μ) (𝓕 := brownianUsualFiltration) (W := brownian)
    brownian_completed_measurable hz hK hr hσ hS hT
    (fun u hu => bsP_le_brownianUsualAmericanPut hK hr.le hσ hu hT) hregion

/-- **The canonical exercise boundary is strictly positive.** In the canonical normalization
`K = 1`, dividend `q = 0`, volatility `σ = √2`, the exercise boundary of the constructed
Brownian model is strictly positive at every maturity `t ≥ 0`: this is
`canonicalStockBoundary_pos` at dividend zero. -/
theorem brownianUsualExerciseBoundary_canonical_pos {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    0 < brownianUsualExerciseBoundary 1 k 0 (Real.sqrt 2) t.toNNReal :=
  canonicalStockBoundary_pos hk le_rfl hk.le ht

end MathFin.BlackScholes.AmericanPut.Stopping

namespace MathFin.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFin MathFin.BlackScholes.AmericanPut.Stopping
open MathFin.ItoIntegralL2 (natFiltration)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **The market price of the European put is strictly below the American tower value in the
deep-in-the-money strip.** Under the hypotheses of
`price_europeanPut_le_americanPutValue`, with `σ > 0`, `r > 0`, `T > 0`, `S₀ > 0` and the spot
below the discount gap `K * (1 - e^{-rT})`, the price of `europeanPut K T` in
`BlackScholes.market` under the Girsanov measure `Q` of `θ = (m - r)/σ` is strictly below the
American put value (no dividends) of `B^θ` over the natural filtration of `W`, for the
stopping rules bounded by `T`. The market price equals the Black–Scholes closed form
(`price_europeanPut_constGirsanovMeasure`, with `K > 0` strengthening the bound's `0 ≤ K`),
which is strictly below the intrinsic value `K - S`, which the tower value dominates
(`payoff_le_value`). -/
theorem price_europeanPut_lt_americanPutValue_of_deep_in_the_money
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S_0 m r σ K : ℝ} {T H : ℝ≥0} (hσ : 0 < σ) (hTH : T ≤ H)
    (hB : Measurable (constBtheta (μ := μ) hWmeas ((m - r) / σ) H).uncurry)
    (hK : 0 < K) (hr : 0 < r) (hS : 0 < S_0) (hT : 0 < (T : ℝ))
    (hregion : S_0 < K * (1 - Real.exp (-(r * T)))) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPut K T) <
      americanPutValue (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (natFiltration hWmeas)
        (constBtheta (μ := μ) hWmeas ((m - r) / σ) H) K r 0 σ S_0 T := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hBmeas : ∀ t, Measurable (constBtheta (μ := μ) hWmeas ((m - r) / σ) H t) :=
    fun t => hB.comp (measurable_const.prodMk measurable_id)
  have hzeroQ : ∀ᵐ ω ∂(constGirsanovMeasure hW hWmeas ((m - r) / σ) H),
      constBtheta (μ := μ) hWmeas ((m - r) / σ) H 0 ω = 0 :=
    ItoIntegralBrownian.eval_zero_ae (isPreBrownianReal_constBtheta hW hWmeas ((m - r) / σ) H)
      hBmeas
  have hprice : (market μ hWmeas S_0 m r σ).price
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanPut K T)
      = bsP K r σ S_0 T := by
    rw [bsP, ← neg_mul]
    exact price_europeanPut_constGirsanovMeasure (K := K) (T := T) (H := H) (m := m) (r := r)
      hW hWmeas hTH hS hK hσ hT
  have h1 := bsP_lt_intrinsic_of_deep_in_the_money (K := K) (r := r) (σ := σ) (S := S_0)
    (T := T) hr hT hS hregion
  have hSK : S_0 < K := by
    have hexp : (0 : ℝ) < Real.exp (-(r * T)) := Real.exp_pos _
    have hgap : 0 < 1 - Real.exp (-(r * T)) := by
      have hneg := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hr hT] : -(r * T) < 0)
      linarith
    have hprod : 0 < K * Real.exp (-(r * T)) := mul_pos hK hexp
    have hsplit : K * (1 - Real.exp (-(r * T))) = K - K * Real.exp (-(r * T)) := by ring
    rw [hsplit] at hregion
    linarith
  have h2 := payoff_le_value (P := constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
    (𝓕 := natFiltration hWmeas) (W := constBtheta (μ := μ) hWmeas ((m - r) / σ) H)
    (K := K) (r := r) (q := 0) (σ := σ) (S := S_0) (T := T)
    hB hzeroQ hK.le hr.le hS.le
  rw [max_eq_left (show 0 ≤ K - S_0 from by linarith)] at h2
  rw [hprice]
  linarith

end MathFin.Contracts.BlackScholes
