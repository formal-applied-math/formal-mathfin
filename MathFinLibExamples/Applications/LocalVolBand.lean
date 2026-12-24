/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What does a volatility band imply for the call surface?

An index at `100` follows `dX = δ_t dB` with path-dependent normal volatility
`δ_t = 15 + 10 cos B_t`, so that `5 ≤ δ_t ≤ 25`. The volatility depends on the driving motion
and is not given as a function of the index level. What does the band force on the surface
`C(t, K) = E[(X_t − K)⁺]`?

For every smooth compactly supported strike density `ψ ≥ 0` and `0 < t < 2`, Dupire's weak
equation gives

  `(5²/2) ∫ ψ'' C(t, ·) ≤ d/dt ∫ ψ C(t, ·) ≤ (25²/2) ∫ ψ'' C(t, ·)`.

In words, the local variance read from the surface lies in the band, in the weak sense
(`surface_variance_band`), and no smeared calendar spread has a negative price
(`smeared_calls_monotone`).

**Illustrative.** The level `100`, the volatility `15 + 10 cos B` and the horizon `2`.

**Assumed.** Zero rates; `X` is taken under the pricing law, which is the Wiener measure carrying
`B`. No regularity of `C` is assumed. The bounds are for strike averages, not for the pointwise
ratio `2 ∂_T C / ∂²_K C`.

## Main results

* `index_hasItoDifferential`: the explicit path functional `ito` solves `dX = δ dB` on `[0, 2]`.
* `surface_variance_band`: the derivative in maturity and its two bounds.
* `smeared_calls_monotone`: `t ↦ ∫ ψ C(t, ·)` is nondecreasing on `(0, 2)`.

The library supplies Itô's formula for Itô differentials, `Dupire.dupire_weak`,
`Dupire.breedenLitzenberger_weak` and the Doob–Dynkin coefficient function.

## References

* [B. Dupire, *Pricing with a smile*][Dupire1994]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 9

## Tags

Dupire formula, local volatility, volatility uncertainty band, call surface, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.LocalVolBand

open MeasureTheory ProbabilityTheory MathFinLib.Dupire MathFinLib.GyongyMimicry
  MathFinLib.ItoIntegralL2
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open scoped NNReal ContDiff

/-- The normal volatility `15 + 10 cos B_t`. -/
noncomputable def vol (t : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ := 15 + 10 * Real.cos (brownian t w)

/-- The drift of Itô's formula for `x ↦ 15 x + 10 sin x`, with its sign reversed. -/
noncomputable def correction (t : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ := 5 * Real.sin (brownian t w)

/-- The stochastic integral of the volatility up to `t ∧ 2`, written without a stochastic
integral. -/
noncomputable def ito (t : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ :=
  (15 * brownian (min t 2) w + 10 * Real.sin (brownian (min t 2) w))
    - (15 * brownian 0 w + 10 * Real.sin (brownian 0 w))
    + AdaptedDrift.driftPath correction (min t 2) w

/-- The index. -/
noncomputable def index (t : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ := 100 + ito t w

theorem vol_mem (t : ℝ≥0) (w : ℝ≥0 → ℝ) : 5 ≤ vol t w ∧ vol t w ≤ 25 := by
  have := Real.abs_cos_le_one (brownian t w)
  rw [abs_le] at this
  constructor <;> · unfold vol; linarith

theorem abs_vol_le (t : ℝ≥0) (w : ℝ≥0 → ℝ) : |vol t w| ≤ 25 := by
  rw [abs_of_nonneg (by linarith [(vol_mem t w).1])]
  exact (vol_mem t w).2

theorem vol_adapted (t : ℝ≥0) :
    StronglyMeasurable[natFiltration measurable_brownian t] (vol t) :=
  (by fun_prop : Continuous fun x : ℝ ↦ 15 + 10 * Real.cos x).comp_stronglyMeasurable
    (stronglyAdapted_natFiltration measurable_brownian t)

theorem vol_continuous (w : ℝ≥0 → ℝ) : Continuous fun t ↦ vol t w := by
  have := continuous_brownian w
  unfold vol
  fun_prop

theorem correction_adapted (t : ℝ≥0) :
    StronglyMeasurable[natFiltration measurable_brownian t] (correction t) :=
  (by fun_prop : Continuous fun x : ℝ ↦ 5 * Real.sin x).comp_stronglyMeasurable
    (stronglyAdapted_natFiltration measurable_brownian t)

theorem correction_continuous (w : ℝ≥0 → ℝ) : Continuous fun t ↦ correction t w := by
  have := continuous_brownian w
  unfold correction
  fun_prop

theorem abs_correction_le (t : ℝ≥0) (w : ℝ≥0 → ℝ) : |correction t w| ≤ 5 := by
  rw [correction, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  linarith [Real.abs_sin_le_one (brownian t w)]

theorem ito_continuous (w : ℝ≥0 → ℝ) : Continuous fun t ↦ ito t w := by
  have hB : Continuous fun t : ℝ≥0 ↦ brownian (min t 2) w :=
    (continuous_brownian w).comp (continuous_id.min continuous_const)
  have hD : Continuous fun t : ℝ≥0 ↦ AdaptedDrift.driftPath correction (min t 2) w :=
    (AdaptedDrift.continuous_driftPath correction_continuous abs_correction_le w).comp
      (continuous_id.min continuous_const)
  unfold ito
  fun_prop

theorem ito_adapted (t : ℝ≥0) :
    StronglyMeasurable[natFiltration measurable_brownian t] (ito t) := by
  have hB (s : ℝ≥0) (hs : s ≤ t) :
      StronglyMeasurable[natFiltration measurable_brownian t] (brownian s) :=
    (stronglyAdapted_natFiltration measurable_brownian s).mono
      ((natFiltration measurable_brownian).mono hs)
  have hF : Continuous fun x : ℝ ↦ 15 * x + 10 * Real.sin x := by fun_prop
  exact ((hF.comp_stronglyMeasurable (hB _ (min_le_left t 2))).sub
      (hF.comp_stronglyMeasurable (hB 0 zero_le))).add
    ((AdaptedDrift.stronglyMeasurable_driftPath measurable_brownian correction_adapted
      correction_continuous abs_correction_le (min t 2)).mono
        ((natFiltration measurable_brownian).mono (min_le_left t 2)))

/-- `B`, on its natural filtration, as a Brownian family with one member. -/
theorem isBrownianFamily_brownian :
    IsBrownianFamily (fun _ : Unit ↦ brownian) (natFiltration measurable_brownian)
      gaussianLimit :=
  .singleton
    (isBrownianReal_brownian.toIsPreBrownianReal.isFilteredPreBrownian measurable_brownian)

/-- **The path functional is the stochastic integral of the volatility**: on `[0, 2]`,
`dX = δ dB`. Itô's formula for `x ↦ 15 x + 10 sin x` leaves the drift that `correction`
cancels. -/
theorem index_hasItoDifferential :
    HasItoDifferential isBrownianFamily_brownian.nullAugmentation 2 index (fun _ _ ↦ 0)
      fun _ : Unit ↦ vol := by
  have hBc : ∀ (_ : Unit) w, Continuous fun t ↦ brownian t w := fun _ ↦ continuous_brownian
  have hW := (HasItoDifferential.drift_add_brownian isBrownianFamily_brownian hBc 2 0
    fun _ ↦ 1).nullAugmentation hBc
  have hg : ContDiff ℝ 2 fun x : ℝ ↦ 15 * x + 10 * Real.sin x := by fun_prop
  have h1 := hW.comp_scalar hBc le_sup_right isOpen_univ hg.contDiffOn
    (ae_of_all _ fun _ _ _ ↦ Set.mem_univ _)
  have hd : deriv (fun x : ℝ ↦ 15 * x + 10 * Real.sin x) = fun x ↦ 15 + 10 * Real.cos x :=
    funext fun x ↦ (show HasDerivAt _ (15 + 10 * Real.cos x) x by
      simpa using ((hasDerivAt_id x).const_mul 15).fun_add
        ((Real.hasDerivAt_sin x).const_mul 10)).deriv
  have hd' : deriv (fun x : ℝ ↦ 15 + 10 * Real.cos x) = fun x ↦ -(10 * Real.sin x) :=
    funext fun x ↦ (show HasDerivAt _ (-(10 * Real.sin x)) x by
      simpa using ((Real.hasDerivAt_cos x).const_mul 10).const_add 15).deriv
  rw [hd, hd'] at h1
  have hx : Measurable[natFiltration measurable_brownian 0]
      fun w ↦ 100 - (15 * brownian 0 w + 10 * Real.sin (brownian 0 w)) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ 100 - (15 * x + 10 * Real.sin x))
      |>.comp_stronglyMeasurable
        (stronglyAdapted_natFiltration measurable_brownian 0)).measurable
  have h2 := HasItoDifferential.of_driftPath (T := 2) (a := correction)
    (X := fun t w ↦ 100 - (15 * brownian 0 w + 10 * Real.sin (brownian 0 w))
      + AdaptedDrift.driftPath correction t w)
    isBrownianFamily_brownian.nullAugmentation hBc (hx.mono le_sup_left le_rfl)
    (.of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun t ↦ (correction_adapted t).mono le_sup_left)
      fun w _ ↦ (correction_continuous w).continuousWithinAt)
      fun w ↦ (correction_continuous w).continuousOn)
    (ae_of_all _ fun _ _ _ ↦ rfl)
  refine (h1.add h2 hBc).congr (ae_of_all _ fun w t ht ↦ ?_)
    (ae_of_all _ fun w ↦ ae_of_all _ fun s ↦ ?_) fun _ ↦ ae_of_all _ fun w ↦ ae_of_all _ fun s ↦ ?_
  · simp only [index, ito, min_eq_left ht, zero_mul, zero_add, one_mul, Finset.univ_unique,
      Finset.sum_singleton]
    ring
  · simp only [correction, mul_zero, zero_mul, zero_add, one_mul, mul_one, Finset.univ_unique,
      Finset.sum_singleton]
    ring
  · simp only [vol, zero_mul, zero_add, one_mul, mul_one, add_zero, Finset.univ_unique,
      Finset.sum_singleton]

/-- **The index is a bounded-volatility Itô process** on `[0, 2]`, with no drift. -/
theorem index_isBoundedItoProcess :
    IsBoundedCoeffItoProcess isBrownianFamily_brownian.nullAugmentation 2 index (fun _ _ ↦ 0)
      fun _ : Unit ↦ vol where
  ito := index_hasItoDifferential
  continuous_noise _ := continuous_brownian
  measurable_state t := measurable_const.add
    ((ito_adapted t).mono ((natFiltration measurable_brownian).le t)).measurable
  continuous_state w := continuous_const.add (ito_continuous w)
  integrable_init := by
    have h0 : index 0 = fun _ ↦ 100 := funext fun w ↦ by
      simp [index, ito, min_eq_left (zero_le : (0 : ℝ≥0) ≤ 2), AdaptedDrift.driftPath]
    rw [h0]
    exact integrable_const _
  measurable_drift _ := measurable_const
  continuous_drift _ := continuous_const
  bdd_drift := ⟨0, by simp⟩
  measurable_diffusion _ t :=
    ((vol_adapted t).mono ((natFiltration measurable_brownian).le t)).measurable
  continuous_diffusion _ := vol_continuous
  bdd_diffusion := ⟨25, fun _ ↦ abs_vol_le⟩

theorem integrable_index (t : ℝ≥0) : Integrable (index t) gaussianLimit := by
  have h : index (min t 2) = index t := funext fun w ↦ by simp [index, ito]
  exact h ▸ index_isBoundedItoProcess.integrable (min_le_right t 2)

/-- **Local variance stays in the band.** For a smooth compactly supported strike density
`ψ ≥ 0` and `0 < t < 2`, the smeared call value is differentiable in maturity and its derivative
lies between `5²/2` and `25²/2` times the smeared second strike derivative of the surface. -/
theorem surface_variance_band {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ K, 0 ≤ ψ K) {t : ℝ} (ht : 0 < t) (ht2 : t < 2) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ ∫ K, ψ K * callSurface gaussianLimit index s K) d t ∧
      5 ^ 2 / 2 * (∫ K, deriv (deriv ψ) K * callSurface gaussianLimit index t K) ≤ d ∧
      d ≤ 25 ^ 2 / 2 * ∫ K, deriv (deriv ψ) K * callSurface gaussianLimit index t K := by
  choose bfn hbfn hbeq using exists_diffCoeffSq_fn (μ := gaussianLimit) (X := index)
    (δ := fun _ : Unit ↦ vol)
  have hderiv := dupire_weak index_isBoundedItoProcess (bfn := bfn)
    (fun s ↦ ⟨hbfn s, fun w ↦ by simpa [reindexed] using hbeq s w⟩) hψ hψc t ht
    (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.le]; exact_mod_cast ht2)
  refine ⟨_, hderiv, ?_⟩
  have hm : Measurable (index t.toNNReal) :=
    measurable_const.add
      ((ito_adapted _).mono ((natFiltration measurable_brownian).le _)).measurable
  -- the conditional local variance inherits the band
  have hsq (w : ℝ≥0 → ℝ) : 5 ^ 2 ≤ vol t.toNNReal w * vol t.toNNReal w ∧
      vol t.toNNReal w * vol t.toNNReal w ≤ 25 ^ 2 := by
    obtain ⟨h1, h2⟩ := vol_mem t.toNNReal w
    constructor <;> nlinarith
  have hint : Integrable (fun w ↦ vol t.toNNReal w * vol t.toNNReal w) gaussianLimit := by
    have hv : AEStronglyMeasurable (vol t.toNNReal) gaussianLimit :=
      ((vol_adapted _).mono ((natFiltration measurable_brownian).le _)).aestronglyMeasurable
    refine .of_bound (hv.mul hv) (25 ^ 2) (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) (hsq w).1)]
    exact (hsq w).2
  have hle : sigmaGen (reindexed index) t ≤ MeasurableSpace.pi :=
    sigmaGen_le (X := reindexed index) (t := t) hm
  have hlow : (fun _ ↦ (5 : ℝ) ^ 2) ≤ᵐ[gaussianLimit]
      diffCoeffSq gaussianLimit (reindexed index) (fun _ : Unit ↦ reindexed vol) t := by
    have := condExp_mono (m := sigmaGen (reindexed index) t) (integrable_const ((5 : ℝ) ^ 2))
      hint (.of_forall fun w ↦ (hsq w).1)
    rw [condExp_const hle] at this
    simpa [diffCoeffSq, reindexed, max_eq_left ht.le] using this
  have hupp : diffCoeffSq gaussianLimit (reindexed index) (fun _ : Unit ↦ reindexed vol) t
      ≤ᵐ[gaussianLimit] fun _ ↦ (25 : ℝ) ^ 2 := by
    have := condExp_mono (m := sigmaGen (reindexed index) t) hint
      (integrable_const ((25 : ℝ) ^ 2)) (.of_forall fun w ↦ (hsq w).2)
    rw [condExp_const hle] at this
    simpa [diffCoeffSq, reindexed, max_eq_left ht.le] using this
  have hb : ∀ᵐ w ∂gaussianLimit, 5 ^ 2 ≤ bfn t (index t.toNNReal w) ∧
      bfn t (index t.toNNReal w) ≤ 25 ^ 2 := by
    filter_upwards [hlow, hupp] with w h1 h2
    have he : diffCoeffSq gaussianLimit (reindexed index) (fun _ : Unit ↦ reindexed vol) t w
        = bfn t (index t.toNNReal w) := by simpa [reindexed] using hbeq t w
    exact ⟨he ▸ h1, he ▸ h2⟩
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hψi : Integrable (fun w ↦ ψ (index t.toNNReal w)) gaussianLimit :=
    .of_bound (hψ.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable) C
      (.of_forall fun w ↦ hC _)
  have hψb : Integrable (fun w ↦ ψ (index t.toNNReal w) * bfn t (index t.toNNReal w))
      gaussianLimit := by
    refine hψi.mul_bdd (c := 25 ^ 2)
      ((hbfn t).comp hm).aestronglyMeasurable (hb.mono fun w h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) h.1)]
    exact h.2
  rw [breedenLitzenberger_weak (integrable_index _) hψ hψc]
  have h1 := integral_mono_ae (hψi.mul_const (5 ^ 2)) hψb
    (hb.mono fun w h ↦ mul_le_mul_of_nonneg_left h.1 (hψ0 _))
  have h2 := integral_mono_ae hψb (hψi.mul_const (25 ^ 2))
    (hb.mono fun w h ↦ mul_le_mul_of_nonneg_left h.2 (hψ0 _))
  rw [integral_mul_const] at h1 h2
  constructor <;> linarith

/-- **No smeared calendar spread has a negative price**: for a smooth compactly supported strike
density `ψ ≥ 0`, the value of `∫ ψ(K) C(t, K) dK` is nondecreasing on `(0, 2)`. -/
theorem smeared_calls_monotone {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ K, 0 ≤ ψ K) :
    MonotoneOn (fun s ↦ ∫ K, ψ K * callSurface gaussianLimit index s K) (Set.Ioo 0 2) := by
  have h (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
      ∃ d, HasDerivAt (fun s ↦ ∫ K, ψ K * callSurface gaussianLimit index s K) d t ∧ 0 ≤ d := by
    obtain ⟨d, hd, hlow, -⟩ := surface_variance_band hψ hψc hψ0 ht.1 ht.2
    refine ⟨d, hd, le_trans (mul_nonneg (by norm_num) ?_) hlow⟩
    rw [breedenLitzenberger_weak (integrable_index _) hψ hψc]
    exact integral_nonneg fun w ↦ hψ0 _
  choose! d hd hd0 using h
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 2) (f' := d)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ioo] at ht ⊢
    exact (hd t ht).hasDerivWithinAt
  · rw [interior_Ioo] at ht
    exact hd0 t ht

end MathFinLib.Examples.LocalVolBand
