/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.StochasticIntegral.SquareIntegrable
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Analysis.IntegrableCombinations
public import MathFinLib.Probability.Analysis.RightContinuousModification
public import MathFinLib.Probability.Martingales.DoobLp
public import MathFinLib.Probability.Martingales.Semimartingale.Compensator
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralCriteria

/-!
# The predictable bracket

The **predictable bracket** `⟨M, N⟩` of two processes is the predictable compensator of
`M N - M₀ N₀` (`IsPredictableBracket`): the predictable càdlàg process `B` of finite variation from
`0` for which `M N - M₀ N₀ - B` is a local martingale. For a finite measure and a complete
filtration it is unique up to indistinguishability. For local martingales it is also the compensator
of the quadratic covariation `[M, N]`. If the processes jump at the same time, `[M, N]` need not be
predictable, and then the two brackets differ. In the rest of this overview the measure is finite
and the filtration satisfies the usual conditions.

A local martingale `M` with càdlàg paths has a bracket `⟨M⟩ = ⟨M, M⟩` if and only if it is **locally
square integrable**. Then `⟨M⟩` is increasing. Locally square integrable is BrownianMotion's
`IsLocallySquareIntegrable`: the stopped process is set to `0` where `τₙ = 0`, so `M₀` need not be
square integrable (Jacod and Shiryaev ask for that); hence the bracket compensates `M² - M₀²`.

If `M` is continuous, `⟨M, N⟩` exists for every local martingale `N` and is `[M, N]`, and the
continuous brackets of `LocalBracket` are predictable brackets.

BrownianMotion's `predQuadVariation` picks such a process by a Doob-Meyer theorem for local
submartingales which that package states and does not prove yet. So existence is proved here, and
nothing depends on that definition.

For a local martingale `Y` from `0` and an increasing process `A` such that `Y² - A` is a local
martingale, for example `[Y, Y]` or `⟨Y⟩`, the module gives the estimates in `L²`:
`E A_T ≤ E sup_{t ≤ T} Y_t² ≤ 4 E A_T` in `[0, ∞]`, and `E Y_T² = E A_T` in `[0, ∞]` if `Y` is a
martingale.

The **inequality of Kunita and Watanabe**, `∫ f g |d⟨M, N⟩| ≤ (∫ f² d⟨M⟩)^(1/2) (∫ g² d⟨N⟩)^(1/2)`,
holds along almost every path, on all intervals `(0, T]` and for all measurable `f, g ≥ 0` at once,
and also for `[M, N]`. It comes from a statement on three measures: it is enough that
`2 q ρ ≤ μ + q² ν` for all `q ≥ 0`.

## Main definitions

* `IsPredictableBracket`: the predictable bracket of two processes.

## Main results

* `lintegral_supUpTo_sq_le`, `lintegral_le_lintegral_supUpTo_sq`, `lintegral_sq_eq_of_martingale`,
  `martingale_of_lintegral_ne_top`: local martingales in `L²`.
* `exists_isCadlagIncreasing_covariation_self`, `exists_isIncreasingProcess_covariation_self`,
  `stochInt_covariation_self_ae_eq`: an increasing version of `[X, X]`, continuous if `X` is, and
  the integral against it along each path.
* `isPredictableBracket_zero_iff`: the bracket is `0` iff the product is a local martingale.
* `IsPredictableBracket.ae_eq`: uniqueness.
* `isPredictableBracket_iff_covariation`: the bracket is the compensator of `[M, N]`.
* `exists_isPredictableBracket_self_iff`, `exists_isPredictableBracket`: existence.
* `IsPredictableBracket.ae_monotone`: `⟨M⟩` is increasing.
* `lintegral_mul_le_of_forall_two_mul_le`: the inequality for three measures.
* `IsPredictableBracket.ae_lintegral_mul_variation_le`,
  `ae_lintegral_mul_variation_covariation_le`: the inequality of Kunita and Watanabe for `⟨M, N⟩`
  and for `[X, Y]`.
* `isLocalBracket_iff_isPredictableBracket`, `exists_isPredictableBracket_covariation_ae_eq`,
  `IsPredictableBracket.covariation_ae_eq`: continuous local martingales.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapters II, III
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I, §4
* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982],
  chapter VII

## Tags

predictable bracket, predictable quadratic variation, sharp bracket, Kunita–Watanabe inequality,
square-integrable martingale, compensator, Doob's inequality, MSC 60G44, MSC 60H05, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A A' B B' C D M N X Y : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 × Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
  {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-! ### Increasing processes that compensate a square -/

section Square

variable [IsFiniteMeasure P]

variable (hY : IsLocalMartingale Y 𝓕 P) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hA : IsCadlagIncreasing 𝓕 A)
  (hYA : IsLocalMartingale (fun t ω ↦ Y t ω ^ 2 - A t ω) 𝓕 P)

include hY h0 hA hYA in
/-- Along a localising sequence `Y` is a martingale and `Y²`, `A` have equal means. -/
private theorem exists_localizing_sq : ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 σ P ∧
    ∀ n, (Martingale (stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (Y i)) (σ n)) 𝓕 P ∧
      ∀ ω, IsCadlag (stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (Y i)) (σ n) · ω)) ∧
      ∀ T, ∫⁻ ω, ‖stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (Y i)) (σ n) T ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (σ n) T ω) ∂P := by
  obtain ⟨τ, hτ, h1⟩ := hY
  obtain ⟨ρ, hρ, h2⟩ := hYA
  have hs := isStable_martingale (E := ℝ) (𝓕 := 𝓕) (P := P)
  refine ⟨τ ⊓ ρ, hτ.min hρ, fun n ↦ ?_⟩
  have h3 := stable_stoppedProcess_inf hs hρ n (h1 n)
  have h4 := stable_stoppedProcess_inf hs hτ n (h2 n)
  rw [inf_comm ρ τ] at h4
  refine ⟨h3, fun T ↦ ?_⟩
  set σ := (τ ⊓ ρ) n
  set Z := stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator (Y i)) σ
  have e : stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator fun ω ↦ Y i ω ^ 2 - A i ω) σ
      = fun t ω ↦ Z t ω ^ 2 - stoppedProcess A σ t ω := by
    ext t ω
    by_cases h : ⊥ < σ ω
    · simp only [Z, stoppedProcess, indicator_of_mem (show ω ∈ {ω | ⊥ < σ ω} from h)]
    · have h5 : (min (t : WithTop ℝ≥0) (σ ω)).untopA = 0 := by
        rw [not_bot_lt_iff.1 h, min_eq_right bot_le]
        rfl
      simp only [Z, stoppedProcess, indicator_of_notMem (show ω ∉ {ω | ⊥ < σ ω} from h), h5,
        hA.zero]
      ring
  rw [e] at h4
  have hAs := hA.isCadlagFiniteVariation.stoppedProcess ((hτ.min hρ).isStoppingTime n)
  have h5 : ∫ ω, (Z T ω ^ 2 - stoppedProcess A σ T ω) ∂P = 0 := by
    have h6 := h4.1.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    simp only [setIntegral_univ] at h6
    rw [← h6]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with ω h0
    have h7 : Z 0 ω = 0 := by
      simp only [Z, stoppedProcess, untopA_min_zero]
      by_cases h : ω ∈ {ω | ⊥ < σ ω}
      · rw [indicator_of_mem h, h0]
      · rw [indicator_of_notMem h]
    have h8 : stoppedProcess A σ 0 ω = 0 := hAs.zero ω
    simp only [h7, h8, Pi.zero_apply]
    ring
  have h9 := lintegral_ofReal_eq_of_integral_sub_eq_zero (μ := P) (f := fun ω ↦ Z T ω ^ 2)
    (g := stoppedProcess A σ T)
    (((h3.1.stronglyMeasurable T).mono (𝓕.le T)).aestronglyMeasurable.pow 2)
    (.of_forall fun ω ↦ sq_nonneg (Z T ω)) (.of_forall fun ω ↦ hA.nonneg _ ω) (h4.1.integrable T) h5
  rw [← h9]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Doob's inequality in `L²`, written with `supUpTo`. -/
theorem lintegral_supUpTo_sq_le_of_martingale (hm : Martingale Y 𝓕 P)
    (hr : ∀ ω, IsRightContinuous (Y · ω)) (T : ℝ≥0) :
    ∫⁻ ω, supUpTo T Y ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P := by
  have h := hm.lintegral_iSup_le_enorm_rpow_le T hr (p := 2) one_lt_two
  rw [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num, ENNReal.ofReal_ofNat] at h
  simpa only [ENNReal.rpow_two, supUpTo, iSup_subtype, mem_Iic] using h

include hY h0 hA hYA in
/-- **Doob's inequality for a local martingale and the process which compensates its square.** Let
`Y` be an adapted càdlàg local martingale from `0` and `A` an increasing process such that `Y² - A`
is a local martingale. Then `E sup_{t ≤ T} Y_t² ≤ 4 E A_T`, both sides finite or not. -/
theorem lintegral_supUpTo_sq_le (T : ℝ≥0) :
    ∫⁻ ω, supUpTo T Y ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P := by
  obtain ⟨σ, hσ, h⟩ := exists_localizing_sq hY h0 hA hYA
  set Z := fun n ↦ stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (Y i)) (σ n)
  have h1 (n : ℕ) : ∫⁻ ω, supUpTo T (Z n) ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P := by
    refine (lintegral_supUpTo_sq_le_of_martingale (h n).1.1
      (fun ω ↦ ((h n).1.2 ω).isRightContinuous) T).trans ?_
    rw [(h n).2 T]
    gcongr with ω
    exact hA.mono ω (WithTop.coe_le_coe.1 ((coe_untopA_min _ _).trans_le (min_le_left _ _)))
  refine le_trans ?_ (liminf_le_of_le (f := atTop) (u := fun n ↦
    ∫⁻ ω, supUpTo T (Z n) ω ^ 2 ∂P) (by isBoundedDefault) fun b hb ↦
      (hb.exists.choose_spec).trans (h1 _))
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun n ↦
    ((measurable_supUpTo (𝓕 := 𝓕) (h n).1.1.stronglyAdapted
      (fun ω ↦ ((h n).1.2 ω).isRightContinuous) T).mono (𝓕.le T) le_rfl).pow_const 2)
  filter_upwards [hσ.tendsto_top] with ω hω
  refine le_liminf_of_le (by isBoundedDefault)
    ((hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ ?_)
  refine (congrArg (· ^ 2) (iSup_congr fun t : Iic T ↦ ?_)).le
  have ht : ((t : ℝ≥0) : WithTop ℝ≥0) ≤ σ n ω :=
    (WithTop.coe_le_coe.2 (mem_Iic.1 t.2)).trans (le_of_lt hn)
  simp only [Z]
  rw [stoppedProcess_eq_of_le ht, indicator_of_mem (s := {ω | ⊥ < σ n ω}) (bot_le.trans_lt hn)]

include hY h0 hA hYA in
/-- With `Y` and `A` as in `lintegral_supUpTo_sq_le`: `E A_T ≤ E sup_{t ≤ T} Y_t²`, both sides
finite or not. -/
theorem lintegral_le_lintegral_supUpTo_sq (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P ≤ ∫⁻ ω, supUpTo T Y ω ^ 2 ∂P := by
  obtain ⟨σ, hσ, h⟩ := exists_localizing_sq hY h0 hA hYA
  have h1 (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (σ n) T ω) ∂P
      ≤ ∫⁻ ω, supUpTo T Y ω ^ 2 ∂P := by
    rw [← (h n).2 T]
    refine lintegral_mono fun ω ↦ ?_
    gcongr
    refine (eNorm_indicator_le_eNorm_self _ _).trans (enorm_le_supUpTo Y
      (WithTop.coe_le_coe.1 ((coe_untopA_min _ _).trans_le (min_le_left _ _))) ω)
  refine le_trans ?_ (liminf_le_of_le (f := atTop) (u := fun n ↦
    ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (σ n) T ω) ∂P) (by isBoundedDefault) fun b hb ↦
      (hb.exists.choose_spec).trans (h1 _))
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun n ↦
    (((hA.isCadlagFiniteVariation.stoppedProcess (hσ.isStoppingTime n)).adapted T).mono
      (𝓕.le T)).measurable.ennreal_ofReal)
  filter_upwards [hσ.tendsto_top] with ω hω
  exact le_liminf_of_le (by isBoundedDefault) ((hω.eventually
    (lt_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ by rw [stoppedProcess_eq_of_le hn.le])

include hY h0 hA hYA in
/-- With `Y` and `A` as in `lintegral_supUpTo_sq_le`: if `E A_T < ∞`, then `E Y_T² = E A_T`. -/
theorem lintegral_sq_eq_of_ne_top {T : ℝ≥0} (hT : ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P ≠ ∞) :
    ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P := by
  obtain ⟨σ, hσ, h⟩ := exists_localizing_sq hY h0 hA hYA
  have hle (n : ℕ) (ω : Ω) : (min (T : WithTop ℝ≥0) (σ n ω)).untopA ≤ T :=
    WithTop.coe_le_coe.1 ((coe_untopA_min _ _).trans_le (min_le_left _ _))
  have hsup := lintegral_supUpTo_sq_le hY h0 hA hYA T
  have h1 : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (σ n) T ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (A T ω) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω ↦ ENNReal.ofReal (A T ω))
      (fun n ↦ (((hA.isCadlagFiniteVariation.stoppedProcess (hσ.isStoppingTime n)).adapted
        T).mono (𝓕.le T)).measurable.ennreal_ofReal) (fun n ↦ .of_forall fun ω ↦
          ENNReal.ofReal_le_ofReal (hA.mono ω (hle n ω))) hT ?_
    filter_upwards [hσ.tendsto_top] with ω hω
    exact tendsto_const_nhds.congr' ((hω.eventually
      (lt_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ by
        dsimp only
        rw [stoppedProcess_eq_of_le hn.le])
  refine tendsto_nhds_unique (tendsto_lintegral_of_dominated_convergence
    (F := fun n ω ↦ ‖stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (Y i)) (σ n) T ω‖ₑ ^ 2)
    (fun ω ↦ supUpTo T Y ω ^ 2)
    (fun n ↦ (((h n).1.1.stronglyMeasurable T).mono (𝓕.le T)).measurable.eNorm.pow_const 2)
    (fun n ↦ .of_forall fun ω ↦ ?_) ?_ ?_) (h1.congr fun n ↦ ((h n).2 T).symm)
  · dsimp only
    gcongr
    exact (eNorm_indicator_le_eNorm_self _ _).trans (enorm_le_supUpTo Y (hle n ω) ω)
  · exact ne_top_of_le_ne_top (by finiteness) hsup
  · filter_upwards [hσ.eventuallyEq_stoppedProcess_indicator Y T] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn ↦ by
      dsimp only
      rw [hn])

include hY h0 hA hYA in
/-- **The identity `E Y_T² = E A_T` for a martingale**, finite or not. Let `Y` be a càdlàg
martingale from `0` and `A` an increasing process such that `Y² - A` is a local martingale. -/
theorem lintegral_sq_eq_of_martingale (hm : Martingale Y 𝓕 P)
    (hr : ∀ ω, IsRightContinuous (Y · ω)) (T : ℝ≥0) :
    ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P := by
  by_cases h : ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P = ∞
  · by_contra h1
    rw [h] at h1
    have h2 := lintegral_supUpTo_sq_le_of_martingale hm hr T
    exact (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h1) (top_le_iff.1 (h.symm.trans_le
      ((lintegral_le_lintegral_supUpTo_sq hY h0 hA hYA T).trans h2)))
  · exact lintegral_sq_eq_of_ne_top hY h0 hA hYA h

omit [IsFiniteMeasure P] in
/-- On `[0, T]` a càdlàg path is bounded by its running supremum, taken as a real number. -/
theorem norm_le_toReal_supUpTo {ω : Ω} (hc : IsCadlag (Y · ω)) {t T : ℝ≥0} (ht : t ≤ T) :
    ‖Y t ω‖ ≤ (supUpTo T Y ω).toReal := by
  have h1 := ENNReal.toReal_mono (supUpTo_lt_top hc T).ne (enorm_le_supUpTo Y ht ω)
  rwa [toReal_eNorm] at h1

omit [IsFiniteMeasure P] in
/-- The running supremum is in `L²` if its square has a finite mean. -/
theorem memLp_toReal_supUpTo (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω)) {T : ℝ≥0}
    (h : ∫⁻ ω, supUpTo T Y ω ^ 2 ∂P ≠ ∞) : MemLp (fun ω ↦ (supUpTo T Y ω).toReal) 2 P := by
  refine (memLp_two_iff_lintegral ((measurable_supUpTo ha (fun ω ↦ (hc ω).isRightContinuous)
    T).mono (𝓕.le T) le_rfl).ennreal_toReal.aestronglyMeasurable).2
      ((lintegral_congr fun ω ↦ ?_).trans_ne h)
  rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (supUpTo_lt_top (hc ω) T).ne]

/-- The running supremum of a càdlàg martingale is in `L²` with its last value. -/
theorem memLp_toReal_supUpTo_of_martingale (hm : Martingale Y 𝓕 P) (hc : ∀ ω, IsCadlag (Y · ω))
    {T : ℝ≥0} (h : MemLp (Y T) 2 P) : MemLp (fun ω ↦ (supUpTo T Y ω).toReal) 2 P :=
  memLp_toReal_supUpTo hm.stronglyAdapted hc (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top ((memLp_two_iff_lintegral h.aestronglyMeasurable).1 h))
      (lintegral_supUpTo_sq_le_of_martingale hm (fun ω ↦ (hc ω).isRightContinuous) T))

include hY h0 hA hYA in
/-- With `Y` and `A` as in `lintegral_supUpTo_sq_le`: if `E A_T < ∞` for all `T`, then `Y` is a
martingale with `Y_T` in `L²`. -/
theorem martingale_of_lintegral_ne_top (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω))
    (hT : ∀ T, ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P ≠ ∞) :
    Martingale Y 𝓕 P ∧ ∀ T, MemLp (Y T) 2 P := by
  have hsm (T : ℝ≥0) := memLp_toReal_supUpTo (P := P) ha hc (T := T) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hT T)) (lintegral_supUpTo_sq_le hY h0 hA hYA T))
  exact ⟨Locally.martingale_of_dominated hY.left ha fun T ↦ ⟨_, (hsm T).integrable one_le_two,
    .of_forall fun ω t ht ↦ norm_le_toReal_supUpTo (hc ω) ht⟩, fun T ↦ (hsm T).mono'
      ((ha T).mono (𝓕.le T)).aestronglyMeasurable
        (.of_forall fun ω ↦ norm_le_toReal_supUpTo (hc ω) le_rfl)⟩

end Square

/-! ### The square bracket of a local martingale -/

section SquareBracket

variable [IsFiniteMeasure P]

/-- An increasing version of `[X, X]` with a property `p` which almost every path of `[X, X]`
has. -/
private theorem exists_covariation_self_version [𝓕.IsComplete P] (hI : IsIntegralOperator 𝓕 P X I)
    (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) {p : (ℝ≥0 → ℝ) → Prop}
    (hp0 : p fun _ ↦ 0) (hp : ∀ᵐ ω ∂P, p (covariation I I X X · ω)) :
    ∃ A : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 A ∧ (∀ ω, p (A · ω) ∧ A 0 ω = 0 ∧ Monotone (A · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, covariation I I X X t ω = A t ω :=
  exists_stronglyAdapted_forall_of_ae (P := P) (stronglyAdapted_covariation hI hI ha hc ha hc)
    (p := fun a ↦ p a ∧ a 0 = 0 ∧ Monotone a) (c := fun _ ↦ 0) ⟨hp0, rfl, monotone_const⟩ (by
      filter_upwards [hp, ae_covariation_zero hI hI ha hc ha hc,
        ae_monotone_covariation_self hI ha hc] with ω h0 h1 h2 using ⟨h0, h1, h2⟩)

/-- `[X, X]` has an increasing version, for a complete filtration. -/
theorem exists_isCadlagIncreasing_covariation_self [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) :
    ∃ A, IsCadlagIncreasing 𝓕 A ∧ ∀ᵐ ω ∂P, ∀ t, covariation I I X X t ω = A t ω := by
  obtain ⟨A, hA, hp, h⟩ := exists_covariation_self_version hI ha hc (p := IsCadlag) .const
    (.of_forall fun ω ↦ isCadlag_covariation hI hI ha hc ha hc ω)
  exact ⟨A, ⟨hA, fun ω ↦ (hp ω).1.isRightContinuous, fun ω ↦ (hp ω).2.1, fun ω ↦ (hp ω).2.2⟩, h⟩

/-- For a process `X` with continuous paths `[X, X]` has a continuous increasing version, for a
complete filtration. -/
theorem exists_isIncreasingProcess_covariation_self [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω)) :
    ∃ A, IsIncreasingProcess 𝓕 A ∧ ∀ᵐ ω ∂P, ∀ t, covariation I I X X t ω = A t ω := by
  have hc' (ω : Ω) := (hc ω).isCadlag
  obtain ⟨A, hA, hp, h⟩ := exists_covariation_self_version hI ha hc' (p := Continuous)
    continuous_const (by
      filter_upwards [hI.ae_continuous (.of_forall hc) (stronglyMeasurable_leftProcess ha hc')
        (isLocallyBounded_leftProcess ha hc')] with ω h1
      simp only [covariation]
      exact ((((hc ω).mul (hc ω)).sub continuous_const).sub h1).sub h1)
  exact ⟨A,
    { adapted := hA
      continuous := fun ω ↦ (hp ω).1
      zero := fun ω ↦ (hp ω).2.1
      mono := fun ω ↦ (hp ω).2.2 }, h⟩

/-- The integral against `[X, X]` is the Stieltjes integral along the paths of an increasing version
`A` of it. -/
theorem stochInt_covariation_self_ae_eq [𝓕.IsComplete P] (hI : IsIntegralOperator 𝓕 P X I)
    (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) (hA : IsCadlagIncreasing 𝓕 A)
    (h : ∀ᵐ ω ∂P, ∀ t, covariation I I X X t ω = A t ω)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P (covariation I I X X) H t ω = hA.pathIntegral H t ω := by
  have hI' := isIntegralOperator_stochInt (exists_isIntegralOperator_covariation hI hI ha hc ha hc)
  filter_upwards [((hI'.iff_of_sub_zero (Y := A)).2 (h.mono fun ω hω t ↦ by
    rw [hω, hω])).ae_eq_stieltjes hA.isCadlagFiniteVariation hH hb] with ω h1 t
  rw [h1, hA.integral_eq_pathIntegral]

/-- **For local martingales `M N - M₀ N₀ - [M, N]` is a local martingale**, for a finite measure. -/
theorem isLocalMartingale_mul_sub_covariation (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hN : IsLocalMartingale N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P N J) : IsLocalMartingale
      ((fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω) - covariation I J M N) 𝓕 P := by
  convert isLocalMartingale_add
    (hI.isLocalMartingale hM (stronglyMeasurable_leftProcess hNa hNc)
      (isLocallyBounded_leftProcess (P := P) hNa hNc))
    (hJ.isLocalMartingale hN (stronglyMeasurable_leftProcess hMa hMc)
      (isLocallyBounded_leftProcess (P := P) hMa hMc)) using 1
  ext t ω
  simp only [Pi.sub_apply, covariation]
  ring

/-- A local martingale `Y` from `0` and an increasing version `A` of `[Y, Y]` satisfy the hypothesis
of `lintegral_supUpTo_sq_le`: `Y² - A` is a local martingale. -/
theorem isLocalMartingale_sq_sub (hY : IsLocalMartingale Y 𝓕 P) (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hA : IsCadlagIncreasing 𝓕 A) (h : ∀ᵐ ω ∂P, ∀ t, covariation J J Y Y t ω = A t ω) :
    IsLocalMartingale (fun t ω ↦ Y t ω ^ 2 - A t ω) 𝓕 P := by
  refine isLocalMartingale_congr_ae (isLocalMartingale_mul_sub_covariation hY ha hc hY ha hc hJ hJ)
    (fun t ↦ ((ha t).pow 2).sub (hA.adapted t))
    (fun ω ↦ by
      simp only [pow_two]
      exact ((hc ω).mul (hc ω)).sub (hA.cadlag ω)) ?_
  filter_upwards [h, h0] with ω h h0 t
  simp only [Pi.sub_apply, h, h0]
  ring

end SquareBracket

/-! ### The predictable bracket -/

/-- `B` is a **predictable bracket** `⟨M, N⟩` of `M` and `N`: the predictable compensator of
`M N - M₀ N₀`. So `B` is predictable, càdlàg, of finite variation, from `0`, and
`M N - M₀ N₀ - B` is a local martingale. For local martingales it is the compensator of `[M, N]`
(`isPredictableBracket_iff_covariation`). Nothing is asked of `M` and `N` here; for processes which
are not local martingales the two notions differ, and this one is not the textbook bracket. -/
def IsPredictableBracket (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M N B : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCompensator 𝓕 P (fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω) B

/-- The bracket is symmetric. -/
theorem IsPredictableBracket.swap (h : IsPredictableBracket 𝓕 P M N B) :
    IsPredictableBracket 𝓕 P N M B := by
  simpa only [IsPredictableBracket, mul_comm] using h

/-- **The predictable bracket is zero iff the product is a local martingale**, for a finite measure
and `M 0 N 0` known at the time `0`. -/
theorem isPredictableBracket_zero_iff [IsFiniteMeasure P]
    (h0 : StronglyMeasurable[𝓕 0] fun ω ↦ M 0 ω * N 0 ω) :
    IsPredictableBracket 𝓕 P M N 0 ↔ IsLocalMartingale (fun t ω ↦ M t ω * N t ω) 𝓕 P := by
  have hc := isLocalMartingale_const (P := P) h0
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨⟨fun t ↦ stronglyMeasurable_const, fun _ ↦ .const, fun _ ↦ rfl,
    fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩,
    show StronglyMeasurable[𝓕.predictable] _ from stronglyMeasurable_const, ?_⟩⟩
  · convert isLocalMartingale_add h.isLocalMartingale hc using 1
    ext t ω
    simp
  · rw [sub_zero]
    exact isLocalMartingale_sub h hc

/-- **The predictable bracket is unique** up to indistinguishability, for a finite measure and a
complete filtration. -/
theorem IsPredictableBracket.ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hB : IsPredictableBracket 𝓕 P M N B) (hC : IsPredictableBracket 𝓕 P M N C) :
    ∀ᵐ ω ∂P, ∀ t, B t ω = C t ω :=
  IsCompensator.ae_eq hB hC

/-- The bracket is linear in the first argument. -/
theorem IsPredictableBracket.add_smul_left [IsFiniteMeasure P]
    (hB : IsPredictableBracket 𝓕 P M N B) (hC : IsPredictableBracket 𝓕 P X N C) (a : ℝ) :
    IsPredictableBracket 𝓕 P (M + a • X) N (B + a • C) := by
  have h := IsCompensator.add_smul hB hC a
  rw [IsPredictableBracket]
  convert h using 1
  ext t ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The bracket is linear in the second argument. -/
theorem IsPredictableBracket.add_smul_right [IsFiniteMeasure P]
    (hB : IsPredictableBracket 𝓕 P M N B) (hC : IsPredictableBracket 𝓕 P M X C) (a : ℝ) :
    IsPredictableBracket 𝓕 P M (N + a • X) (B + a • C) :=
  (hB.swap.add_smul_left hC.swap a).swap

section LocalMartingale

variable [IsFiniteMeasure P] (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
  (hMc : ∀ ω, IsCadlag (M · ω)) (hN : IsLocalMartingale N 𝓕 P) (hNa : StronglyAdapted 𝓕 N)
  (hNc : ∀ ω, IsCadlag (N · ω)) (hI : IsIntegralOperator 𝓕 P M I)
  (hJ : IsIntegralOperator 𝓕 P N J)

include hM hMa hMc hN hNa hNc hI hJ in
/-- **The predictable bracket of two local martingales is the compensator of `[M, N]`**, for a
finite measure. -/
theorem isPredictableBracket_iff_covariation :
    IsPredictableBracket 𝓕 P M N B ↔ IsCompensator 𝓕 P (covariation I J M N) B := by
  have h := isLocalMartingale_mul_sub_covariation hM hMa hMc hN hNa hNc hI hJ
  refine ⟨fun hB ↦ IsCompensator.of_isLocalMartingale_sub hB ?_,
    fun hB ↦ hB.of_isLocalMartingale_sub h⟩
  convert h.mul_of_measurable_bot (g := fun _ ↦ (-1 : ℝ)) measurable_const using 1
  ext t ω
  simp only [Pi.sub_apply]
  ring

end LocalMartingale

section Usual

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- The square of a locally square-integrable martingale is locally dominated. -/
theorem _root_.ProbabilityTheory.IsLocallySquareIntegrable.isLocallyDominated_sq
    (h : IsLocallySquareIntegrable M 𝓕 P) :
    IsLocallyDominated 𝓕 P fun t ω ↦ M t ω ^ 2 := by
  obtain ⟨τ, hτ, h⟩ := h
  refine isLocallyDominated_iff.2 ⟨τ, hτ, fun n T ↦ ?_⟩
  have h1 := memLp_toReal_supUpTo_of_martingale (h n).martingale (h n).cadlag
    ((le_iSup (fun i ↦ eLpNorm (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (M i)) (τ n) i)
      2 P) T).trans_lt (h n).bounded)
  refine ⟨_, h1.integrable_sq, fun ω h0 t ht hle ↦ ?_⟩
  have h2 := norm_le_toReal_supUpTo ((h n).cadlag ω) ht
  rw [stoppedProcess_eq_of_le hle, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h0)] at h2
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- `M N - M₀ N₀` is locally dominated for locally square-integrable `M` and `N`. -/
private theorem isLocallyDominated_mul_sub (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hN : IsLocallySquareIntegrable N 𝓕 P) :
    IsLocallyDominated 𝓕 P fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω := by
  obtain ⟨τ, hτ, h⟩ :=
    isLocallyDominated_iff.1 (hM.isLocallyDominated_sq.add hN.isLocallyDominated_sq)
  refine isLocallyDominated_iff.2 ⟨τ, hτ, fun n T ↦ ?_⟩
  obtain ⟨B, hB, h⟩ := h n T
  refine ⟨B + B, hB.add hB, fun ω h0 t ht hle ↦ (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
  · refine le_trans ?_ ((le_abs_self _).trans (h ω h0 t ht hle))
    rw [Pi.add_apply, Pi.add_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (M t ω + N t ω), sq_nonneg (M t ω - N t ω),
      sq_nonneg (M t ω), sq_nonneg (N t ω)]
  · refine le_trans ?_ ((le_abs_self _).trans (h ω h0 0 zero_le h0.le))
    rw [Pi.add_apply, Pi.add_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (M 0 ω + N 0 ω), sq_nonneg (M 0 ω - N 0 ω),
      sq_nonneg (M 0 ω), sq_nonneg (N 0 ω)]

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- **A local martingale is locally square integrable if and only if `M² - M₀²` is locally
dominated**, for a finite measure. -/
theorem isLocallySquareIntegrable_iff_isLocallyDominated (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) :
    IsLocallySquareIntegrable M 𝓕 P ↔
      IsLocallyDominated 𝓕 P fun t ω ↦ M t ω * M t ω - M 0 ω * M 0 ω := by
  refine ⟨fun h ↦ isLocallyDominated_mul_sub h h, fun h ↦ ?_⟩
  obtain ⟨τ, hτ, hm⟩ := hM
  obtain ⟨σ, hσ, h⟩ := isLocallyDominated_iff.1 h
  have hρ := (hσ.min (isLocalizingSequence_supReachTime (P := P) hMa hMc)).min
    (isLocalizingSequence_natCast 𝓕 P)
  set ρ := (σ ⊓ fun n : ℕ ↦ supReachTime M n) ⊓ fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0)
    with hρdef
  refine ⟨τ ⊓ ρ, hτ.min hρ, fun n ↦ ?_⟩
  have h1 := stable_stoppedProcess_inf (isStable_martingale (𝓕 := 𝓕) (P := P)) hρ n (hm n)
  refine ⟨h1.1, h1.2, ?_⟩
  obtain ⟨B, hB, hle⟩ := h n n
  have hg0 (ω : Ω) : 0 ≤ (n : ℝ) ^ 2 + |B ω| := by positivity
  have hg : MemLp (fun ω ↦ √((n : ℝ) ^ 2 + |B ω|)) 2 P := by
    have hi : Integrable (fun ω ↦ (n : ℝ) ^ 2 + |B ω|) P := (integrable_const _).add hB.abs
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hi.aestronglyMeasurable)).2 (hi.congr (.of_forall fun ω ↦ (Real.sq_sqrt (hg0 ω)).symm))
  refine (iSup_le fun t ↦ ?_).trans_lt (memLp_iff.1 hg)
  refine eLpNorm_mono_real (((h1.1.stronglyMeasurable t).mono (𝓕.le t)).aestronglyMeasurable)
    fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [stoppedProcess]
  by_cases h0 : ω ∈ {ω | ⊥ < (τ ⊓ ρ) n ω}
  · rw [indicator_of_mem h0]
    have h2 : 0 < ρ n ω := h0.trans_le inf_le_right
    have h3 := coe_untopA_min t ((τ ⊓ ρ) n ω)
    set u := (min (t : WithTop ℝ≥0) ((τ ⊓ ρ) n ω)).untopA
    have h4 : (u : WithTop ℝ≥0) ≤ ρ n ω := h3.trans_le ((min_le_right _ _).trans inf_le_right)
    have h5 := hle ω (h2.trans_le (inf_le_left.trans inf_le_left)) u
      (WithTop.coe_le_coe.1 (h4.trans inf_le_right)) (h4.trans (inf_le_left.trans inf_le_left))
    have h6 : |M 0 ω| ≤ n := abs_le_of_lt_supReachTime (hMc ω).isRightContinuous
      (h2.trans_le (inf_le_left.trans inf_le_right))
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
    rw [sq_abs] at h7
    nlinarith [(abs_le.1 (h5.trans (le_abs_self _))).2]
  · rw [indicator_of_notMem h0]
    simpa using hg0 ω

/-- **A locally square-integrable martingale has an increasing predictable bracket `⟨M⟩`**, for a
finite measure and under the usual conditions. -/
theorem exists_isCadlagIncreasing_isPredictableBracket (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) :
    ∃ B, IsCadlagIncreasing 𝓕 B ∧ IsPredictableBracket 𝓕 P M M B := by
  have hMl : IsLocalMartingale M 𝓕 P := hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have hI := (isIntegrator_of_isLocalMartingale hMl hMa hMc).isIntegralOperator_stochInt
  obtain ⟨A, hA, hAe⟩ := exists_isCadlagIncreasing_covariation_self hI hMa hMc
  have h1 := isLocalMartingale_mul_sub_covariation hMl hMa hMc hMl hMa hMc hI hI
  have h2 : IsLocalMartingale ((fun t ω ↦ M t ω * M t ω - M 0 ω * M 0 ω) - A) 𝓕 P :=
    isLocalMartingale_congr_ae h1
      (fun t ↦ (((hMa t).mul (hMa t)).sub (((hMa 0).mono (𝓕.mono zero_le)).mul
        ((hMa 0).mono (𝓕.mono zero_le)))).sub (hA.adapted t))
      (fun ω ↦ (((hMc ω).mul (hMc ω)).sub .const).sub (hA.cadlag ω)) (hAe.mono fun ω h t ↦ by
        simp only [Pi.sub_apply, h])
  have h3 : IsLocallyDominated 𝓕 P A := by
    have h4 := (isLocallyDominated_mul_sub hM hM).add ((isLocallyDominated_of_isLocalMartingale
      h2).mono (Y := A - fun t ω ↦ M t ω * M t ω - M 0 ω * M 0 ω) fun t ω ↦ (abs_sub_comm _ _).le)
    rwa [add_sub_cancel] at h4
  obtain ⟨B, hB, h4⟩ := hA.exists_isCompensator h3
  exact ⟨B, hB, h4.of_isLocalMartingale_sub h2⟩

/-- **Existence of the bracket `⟨M⟩`.** Let `M` be a local martingale, the measure finite, and let
the filtration satisfy the usual conditions. Then `M` has a predictable bracket with itself if and
only if it is locally square integrable. -/
theorem exists_isPredictableBracket_self_iff (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) :
    (∃ B, IsPredictableBracket 𝓕 P M M B) ↔ IsLocallySquareIntegrable M 𝓕 P := by
  refine ⟨fun ⟨B, hB⟩ ↦ (isLocallySquareIntegrable_iff_isLocallyDominated hM hMa hMc).2 ?_,
    fun h ↦ (exists_isCadlagIncreasing_isPredictableBracket h hMa hMc).imp fun _ h ↦ h.2⟩
  have h1 := (isLocallyDominated_of_isLocalMartingale hB.isLocalMartingale).add
    (IsLocallyBounded.isLocallyDominated hB.finiteVariation.adapted hB.finiteVariation.cadlag
      (isLocallyBounded_of_isStronglyPredictable hB.predictable hB.finiteVariation.cadlag))
  rwa [sub_add_cancel] at h1

/-- **Existence of `⟨M, N⟩`** for locally square-integrable `M` and `N`, for a finite measure and
under the usual conditions. -/
theorem exists_isPredictableBracket (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hNa : StronglyAdapted 𝓕 N)
    (hNc : ∀ ω, IsCadlag (N · ω)) : ∃ B, IsPredictableBracket 𝓕 P M N B := by
  have hMl : IsLocalMartingale M 𝓕 P := hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have hNl : IsLocalMartingale N 𝓕 P := hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have hI := (isIntegrator_of_isLocalMartingale hMl hMa hMc).isIntegralOperator_stochInt
  have hJ := (isIntegrator_of_isLocalMartingale hNl hNa hNc).isIntegralOperator_stochInt
  obtain ⟨A, hA, hAe⟩ := exists_isCadlagFiniteVariation_covariation hI hJ hMa hMc hNa hNc
  have h1 := isLocalMartingale_mul_sub_covariation hMl hMa hMc hNl hNa hNc hI hJ
  have h2 : IsLocalMartingale ((fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω) - A) 𝓕 P :=
    isLocalMartingale_congr_ae h1
      (fun t ↦ (((hMa t).mul (hNa t)).sub (((hMa 0).mono (𝓕.mono zero_le)).mul
        ((hNa 0).mono (𝓕.mono zero_le)))).sub (hA.adapted t))
      (fun ω ↦ (((hMc ω).mul (hNc ω)).sub .const).sub (hA.cadlag ω)) (hAe.mono fun ω h t ↦ by
        simp only [Pi.sub_apply, h])
  have h3 : IsLocallyDominated 𝓕 P A := by
    have h4 := (isLocallyDominated_mul_sub hM hN).add ((isLocallyDominated_of_isLocalMartingale
      h2).mono (Y := A - fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω) fun t ω ↦ (abs_sub_comm _ _).le)
    rwa [add_sub_cancel] at h4
  obtain ⟨B, h4⟩ := hA.exists_isCompensator_iff.2 h3
  exact ⟨B, h4.of_isLocalMartingale_sub h2⟩

/-- The bracket of a local martingale with itself is increasing, almost surely, for a finite measure
and under the usual conditions. -/
theorem IsPredictableBracket.ae_monotone (hB : IsPredictableBracket 𝓕 P M M B)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, Monotone (B · ω) := by
  obtain ⟨C, hC, h⟩ := exists_isCadlagIncreasing_isPredictableBracket
    ((exists_isPredictableBracket_self_iff hM hMa hMc).1 ⟨B, hB⟩) hMa hMc
  filter_upwards [hB.ae_eq h] with ω h1
  rw [funext h1]
  exact hC.mono ω

end Usual

/-! ### The inequality of Kunita and Watanabe -/

section KunitaWatanabe

/-- **A Cauchy–Schwarz inequality for three measures.** If the finite measures `μ`, `ν` and `ρ`
satisfy `2 q ρ ≤ μ + q² ν` for every number `q ≥ 0`, then
`∫ f g dρ ≤ (∫ f² dμ)^(1/2) (∫ g² dν)^(1/2)` for all measurable `f, g ≥ 0`. -/
theorem lintegral_mul_le_of_forall_two_mul_le {α : Type*} {m : MeasurableSpace α}
    {μ ν ρ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : ∀ q : ℝ≥0, ∀ s, MeasurableSet s → 2 * q * ρ s ≤ μ s + q ^ 2 * ν s) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : ∫⁻ x, f x * g x ∂ρ
      ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  set θ := μ + ν + ρ
  have hμ : μ ≪ θ := (Measure.le_add_right (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hν : ν ≪ θ := (Measure.le_add_right (Measure.le_add_left le_rfl)).absolutelyContinuous
  have hρ : ρ ≪ θ := (Measure.le_add_left le_rfl).absolutelyContinuous
  set a := μ.rnDeriv θ
  set b := ν.rnDeriv θ
  set r := ρ.rnDeriv θ
  have ham : Measurable a := Measure.measurable_rnDeriv _ _
  have hbm : Measurable b := Measure.measurable_rnDeriv _ _
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  -- the inequality for the densities, first for rational `q`
  have h1 : ∀ᵐ x ∂θ, ∀ q : ℚ, 2 * ((q : ℝ).toNNReal : ℝ≥0∞) * r x
      ≤ a x + ((q : ℝ).toNNReal : ℝ≥0∞) ^ 2 * b x := by
    refine ae_all_iff.2 fun q ↦ ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (hrm.const_mul _) fun s hs _ ↦ ?_
    rw [lintegral_const_mul _ hrm, lintegral_add_left ham, lintegral_const_mul _ hbm,
      Measure.setLIntegral_rnDeriv hμ, Measure.setLIntegral_rnDeriv hν,
      Measure.setLIntegral_rnDeriv hρ]
    exact h _ s hs
  have h2 : ∀ᵐ x ∂θ, r x ≤ a x ^ (1 / 2 : ℝ) * b x ^ (1 / 2 : ℝ) := by
    filter_upwards [h1, μ.rnDeriv_lt_top θ, ν.rnDeriv_lt_top θ, ρ.rnDeriv_lt_top θ]
      with x h1 ha hb hr
    lift a x to ℝ≥0 using ha.ne with a
    lift b x to ℝ≥0 using hb.ne with b
    lift r x to ℝ≥0 using hr.ne with r
    have h3 (q : ℝ) : 0 ≤ (b : ℝ) * (q * q) + -(2 * r) * q + a := by
      refine Rat.denseRange_cast.induction_on (p := fun q : ℝ ↦
        0 ≤ (b : ℝ) * (q * q) + -(2 * r) * q + a) q
          (isClosed_le continuous_const (by fun_prop)) fun q ↦ ?_
      rcases le_total 0 (q : ℝ) with h4 | h4
      · have h5 := h1 q
        norm_cast at h5
        have h6 := NNReal.coe_le_coe.2 h5
        push_cast [Real.coe_toNNReal _ h4] at h6
        nlinarith
      · nlinarith [mul_nonneg b.coe_nonneg (mul_self_nonneg (q : ℝ)),
          mul_nonneg r.coe_nonneg (neg_nonneg.2 h4), a.coe_nonneg]
    have h4 := discrim_le_zero h3
    have h5 : (r : ℝ) ^ 2 ≤ a * b := by
      rw [discrim] at h4
      nlinarith
    have h6 : (r : ℝ≥0∞) ^ (2 : ℝ) ≤ a * b := by
      rw [ENNReal.rpow_two]
      exact_mod_cast h5
    calc (r : ℝ≥0∞) = ((r : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ (a * b) ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have h3 (c u : α → ℝ≥0∞) (x : α) : (c x ^ (1 / 2 : ℝ) * u x) ^ (2 : ℝ) = c x * u x ^ 2 := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
    norm_num
  calc ∫⁻ x, f x * g x ∂ρ
      = ∫⁻ x, r x * (f x * g x) ∂θ := (lintegral_rnDeriv_mul hρ (by fun_prop)).symm
    _ ≤ ∫⁻ x, ((fun x ↦ a x ^ (1 / 2 : ℝ) * f x) * fun x ↦ b x ^ (1 / 2 : ℝ) * g x) x ∂θ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h2] with x h2
        rw [Pi.mul_apply, mul_mul_mul_comm]
        gcongr
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq θ Real.HolderConjugate.two_two
        (by fun_prop) (by fun_prop)
    _ = _ := by
        simp only [h3]
        rw [lintegral_rnDeriv_mul hμ (by fun_prop),
          lintegral_rnDeriv_mul hν (by fun_prop)]

/-- The path measure of a multiple. -/
private lemma pathMeasure_const_smul (hA : IsCadlagIncreasing 𝓕 A) {c : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (ω : Ω) : (hA.const_smul hc).pathMeasure T ω = ENNReal.ofReal c • hA.pathMeasure T ω :=
  Measure.ext_of_Iic _ _ fun x ↦ by
    rw [smul_apply, IsCadlagIncreasing.pathMeasure_Iic, hA.pathMeasure_Iic, smul_eq_mul,
      ← ENNReal.ofReal_mul hc]
    rfl

/-- **The inequality of Kunita and Watanabe along a path.** If `A + 2 a B + a² D` is increasing for
every real `a`, then `∫ f g |dB| ≤ (∫ f² dA)^(1/2) (∫ g² dD)^(1/2)`, where `|dB|` is the variation
of `B`. -/
theorem lintegral_mul_variation_le (hA : IsCadlagIncreasing 𝓕 A) (hD : IsCadlagIncreasing 𝓕 D)
    (hB : IsCadlagFiniteVariation 𝓕 B) {ω : Ω}
    (h : ∀ a : ℝ, Monotone fun t ↦ A t ω + 2 * a * B t ω + a ^ 2 * D t ω) (T : ℝ≥0)
    {f g : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ s, f s * g s ∂hB.variation.pathMeasure T ω
      ≤ (∫⁻ s, f s ^ 2 ∂hA.pathMeasure T ω) ^ (1 / 2 : ℝ)
        * (∫⁻ s, g s ^ 2 ∂hD.pathMeasure T ω) ^ (1 / 2 : ℝ) := by
  refine lintegral_mul_le_of_forall_two_mul_le (fun q s hs ↦ ?_) hf hg
  -- the variation of `2 q B` is dominated by the increasing path `A + q² D`
  have h1 {u v : ℝ≥0} (huv : u ≤ v) : 2 * q * (variationProcess B 0 v ω - variationProcess B 0 u ω)
      ≤ (A v ω + q ^ 2 * D v ω) - (A u ω + q ^ 2 * D u ω) := by
    rcases eq_or_lt_of_le (zero_le (a := q)) with rfl | hq
    · simpa using hA.mono ω huv
    have hq' : (0 : ℝ) < 2 * q := by positivity
    have h2 (x y : ℝ≥0) (hxy : x ≤ y) : |B y ω - B x ω|
        ≤ (2 * q : ℝ)⁻¹ * (A y ω + q ^ 2 * D y ω) - (2 * q : ℝ)⁻¹ * (A x ω + q ^ 2 * D x ω) := by
      rw [← mul_sub, inv_mul_eq_div, le_div_iff₀ hq', ← abs_of_pos hq', ← abs_mul, abs_le]
      have h3 := h q hxy
      have h4 := h (-q) hxy
      dsimp only at h3 h4
      constructor <;> linarith
    have hbv := hB.boundedVariation ω
    have h3 : eVariationOn (B · ω) (Icc u v) ≤ ENNReal.ofReal ((2 * q : ℝ)⁻¹ *
        (A v ω + q ^ 2 * D v ω) - (2 * q : ℝ)⁻¹ * (A u ω + q ^ 2 * D u ω)) := by
      have hm : Monotone fun t ↦ (2 * q : ℝ)⁻¹ * (A t ω + q ^ 2 * D t ω) := fun x y hxy ↦
        sub_nonneg.1 ((abs_nonneg _).trans (h2 x y hxy))
      have h4 := (hm.monotoneOn univ).eVariationOn_eq (mem_univ u) (mem_univ v)
      rw [univ_inter] at h4
      rw [← h4]
      refine iSup_mono fun p ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have h4 := h2 _ _ (p.2.2.1 i.le_succ)
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg ((abs_nonneg _).trans h4)]
      exact ENNReal.ofReal_le_ofReal h4
    have h4 := eVariationOn.Icc_add_Icc (B · ω) (s := univ) (zero_le (a := u)) huv (mem_univ u)
    simp only [univ_inter] at h4
    have h5 := hB.variation.mono ω huv
    rw [eVariationOn_Icc_eq_ofReal_variationProcess hbv,
      eVariationOn_Icc_eq_ofReal_variationProcess hbv] at h4
    have h6 : ENNReal.ofReal (variationProcess B 0 v ω - variationProcess B 0 u ω)
        = eVariationOn (B · ω) (Icc u v) := by
      rw [ENNReal.ofReal_sub _ (hB.variation.nonneg u ω), ← h4,
        ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have h7 := (ENNReal.ofReal_le_ofReal_iff ((abs_nonneg _).trans (h2 u v huv))).1 (h6.trans_le h3)
    rw [← mul_sub, inv_mul_eq_div, le_div_iff₀ hq'] at h7
    linarith
  -- the difference is an increasing path, which gives the inequality of the measures
  have hW : IsCadlagIncreasing 𝓕 fun t (_ : Ω) ↦
      A t ω + q ^ 2 * D t ω - 2 * q * variationProcess B 0 t ω := by
    refine ⟨fun t ↦ stronglyMeasurable_const, fun _ ↦ ?_, fun _ ↦ ?_, fun _ u v huv ↦ ?_⟩
    · exact ((hA.rightContinuous ω).add ((hD.rightContinuous ω).const_smul ((q : ℝ) ^ 2))).sub
        ((hB.variation.rightContinuous ω).const_smul (2 * (q : ℝ)))
    · simp [hA.zero, hD.zero, hB.variation.zero]
    · have := h1 huv
      dsimp only
      linarith
  have h2q : (0 : ℝ) ≤ 2 * q := by positivity
  have h3 : hW.pathMeasure T ω + (hB.variation.const_smul h2q).pathMeasure T ω
      = hA.pathMeasure T ω + (hD.const_smul (sq_nonneg (q : ℝ))).pathMeasure T ω := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [add_apply, add_apply]
    simp only [IsCadlagIncreasing.pathMeasure_Iic]
    rw [← ENNReal.ofReal_add (hW.nonneg _ ω) ((hB.variation.const_smul h2q).nonneg _ ω),
      ← ENNReal.ofReal_add (hA.nonneg _ ω) ((hD.const_smul (sq_nonneg (q : ℝ))).nonneg _ ω)]
    simp
  rw [pathMeasure_const_smul hB.variation h2q, pathMeasure_const_smul hD (sq_nonneg _)] at h3
  have h4 := congrArg (fun μ : Measure ℝ≥0 ↦ μ s) h3
  simp only [add_apply, smul_apply, smul_eq_mul] at h4
  have h5 : ENNReal.ofReal (2 * q) = 2 * q := by
    rw [ENNReal.ofReal_mul zero_le_two]; simp
  have h6 : ENNReal.ofReal ((q : ℝ) ^ 2) = q ^ 2 := by
    rw [ENNReal.ofReal_pow q.coe_nonneg]; simp
  rw [h5, h6] at h4
  exact le_add_self.trans_eq h4

/-- **The inequality of Kunita and Watanabe, almost surely.** If for every real `a` almost every
path of `A + 2 a B + a² D` is increasing, then for almost every path the inequality
`∫ f g |dB| ≤ (∫ f² dA)^(1/2) (∫ g² dD)^(1/2)` holds on every interval `(0, T]` and for all
measurable functions `f, g ≥ 0` of time, which may depend on the path. -/
theorem ae_lintegral_mul_variation_le (hA : IsCadlagIncreasing 𝓕 A) (hD : IsCadlagIncreasing 𝓕 D)
    (hB : IsCadlagFiniteVariation 𝓕 B)
    (h : ∀ a : ℝ, ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω + 2 * a * B t ω + a ^ 2 * D t ω) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (f g : ℝ≥0 → ℝ≥0∞), Measurable f → Measurable g →
      ∫⁻ s, f s * g s ∂hB.variation.pathMeasure T ω
        ≤ (∫⁻ s, f s ^ 2 ∂hA.pathMeasure T ω) ^ (1 / 2 : ℝ)
          * (∫⁻ s, g s ^ 2 ∂hD.pathMeasure T ω) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_all_iff.2 fun q : ℚ ↦ h q] with ω h1 T f g hf hg
  refine lintegral_mul_variation_le hA hD hB (fun a u v huv ↦ ?_) T hf hg
  exact Rat.denseRange_cast.induction_on (p := fun a : ℝ ↦
    A u ω + 2 * a * B u ω + a ^ 2 * D u ω ≤ A v ω + 2 * a * B v ω + a ^ 2 * D v ω) a
      (isClosed_le (by fun_prop) (by fun_prop)) fun q ↦ h1 q huv

/-- **The inequality of Kunita and Watanabe for the quadratic covariation.** For semimartingales `X`
and `Y`, almost surely `∫ f g |d[X, Y]| ≤ (∫ f² d[X, X])^(1/2) (∫ g² d[Y, Y])^(1/2)` on every
interval `(0, T]` and for all measurable functions `f, g ≥ 0` of time. Here `A`, `D` and `B` are
versions of `[X, X]`, `[Y, Y]` and `[X, Y]` with the regularity that the path integrals need. -/
theorem ae_lintegral_mul_variation_covariation_le [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hA : IsCadlagIncreasing 𝓕 A) (hD : IsCadlagIncreasing 𝓕 D)
    (hB : IsCadlagFiniteVariation 𝓕 B)
    (hAX : ∀ᵐ ω ∂P, ∀ t, covariation I I X X t ω = A t ω)
    (hDY : ∀ᵐ ω ∂P, ∀ t, covariation J J Y Y t ω = D t ω)
    (hBXY : ∀ᵐ ω ∂P, ∀ t, covariation I J X Y t ω = B t ω) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (f g : ℝ≥0 → ℝ≥0∞), Measurable f → Measurable g →
      ∫⁻ s, f s * g s ∂hB.variation.pathMeasure T ω
        ≤ (∫⁻ s, f s ^ 2 ∂hA.pathMeasure T ω) ^ (1 / 2 : ℝ)
          * (∫⁻ s, g s ^ 2 ∂hD.pathMeasure T ω) ^ (1 / 2 : ℝ) := by
  refine ae_lintegral_mul_variation_le hA hD hB fun a ↦ ?_
  filter_upwards [ae_monotone_covariation_add_smul hI hJ hX hXc hY hYc a, hAX, hDY, hBXY]
    with ω h h1 h2 h3
  simpa only [h1, h2, h3] using h

/-- **The inequality of Kunita and Watanabe for the predictable bracket.** Almost surely
`∫ f g |d⟨M, N⟩| ≤ (∫ f² d⟨M⟩)^(1/2) (∫ g² d⟨N⟩)^(1/2)` on every interval `(0, T]` and for all
measurable functions `f, g ≥ 0` of time, for local martingales whose brackets `A = ⟨M⟩`, `D = ⟨N⟩`
and `B = ⟨M, N⟩` exist. -/
theorem IsPredictableBracket.ae_lintegral_mul_variation_le [IsFiniteMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] (hB : IsPredictableBracket 𝓕 P M N B)
    (hMA : IsPredictableBracket 𝓕 P M M A) (hND : IsPredictableBracket 𝓕 P N N D)
    (hA : IsCadlagIncreasing 𝓕 A) (hD : IsCadlagIncreasing 𝓕 D)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hN : IsLocalMartingale N 𝓕 P) (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω)) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (f g : ℝ≥0 → ℝ≥0∞), Measurable f → Measurable g →
      ∫⁻ s, f s * g s ∂hB.finiteVariation.variation.pathMeasure T ω
        ≤ (∫⁻ s, f s ^ 2 ∂hA.pathMeasure T ω) ^ (1 / 2 : ℝ)
          * (∫⁻ s, g s ^ 2 ∂hD.pathMeasure T ω) ^ (1 / 2 : ℝ) := by
  refine MathFinLib.ae_lintegral_mul_variation_le hA hD hB.finiteVariation fun a ↦ ?_
  have h := (hMA.add_smul_right hB a).add_smul_left (hB.swap.add_smul_right hND a) a
  have hs := isLocalMartingale_add hM (hN.mul_of_measurable_bot (g := fun _ ↦ a) measurable_const)
  filter_upwards [h.ae_monotone hs (fun t ↦ (hMa t).add ((hNa t).const_smul a))
    fun ω ↦ (hMc ω).add ((hNc ω).const_smul a)] with ω h1
  convert h1 using 2 with t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end KunitaWatanabe

/-! ### Continuous local martingales -/

section Continuous

/-- **A bracket in the sense of `IsLocalBracket` is a predictable bracket**: a continuous increasing
`A` makes `M² - A` a local martingale exactly if it is the predictable bracket `⟨M⟩`. For a finite
measure and `M 0` measurable for `𝓕 0`. -/
theorem isLocalBracket_iff_isPredictableBracket [IsFiniteMeasure P]
    (h0 : StronglyMeasurable[𝓕 0] (M 0)) :
    IsLocalBracket 𝓕 P M A ↔ IsIncreasingProcess 𝓕 A ∧ IsPredictableBracket 𝓕 P M M A := by
  have hc := isLocalMartingale_const (P := P) (h0.mul h0)
  constructor
  · intro h
    have hA := h.toIsIncreasingProcess
    refine ⟨hA, ⟨⟨hA.adapted, fun ω ↦ (hA.continuous ω).isCadlag, hA.zero, fun ω ↦
      ((hA.mono ω).monotoneOn univ).locallyBoundedVariationOn⟩,
      hA.adapted.isStronglyPredictable_of_leftContinuous fun ω _ ↦
        (hA.continuous ω).continuousWithinAt, ?_⟩⟩
    convert isLocalMartingale_sub h.localMartingale hc using 1
    ext t ω
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    convert isLocalMartingale_add h.isLocalMartingale hc using 1
    ext t ω
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring

/-- **If one of two local martingales is continuous, they have a predictable bracket, and it is
`[M, N]`.** Here `M` has continuous paths almost surely; `N` may have jumps and need not be locally
square integrable. The measure is finite and the filtration complete. -/
theorem exists_isPredictableBracket_covariation_ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hN : IsLocalMartingale N 𝓕 P) (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω))
    (hI : IsIntegralOperator 𝓕 P M I) (hJ : IsIntegralOperator 𝓕 P N J)
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) :
    ∃ A, IsPredictableBracket 𝓕 P M N A ∧ ∀ᵐ ω ∂P, ∀ t, covariation I J M N t ω = A t ω := by
  have hca := stronglyAdapted_covariation hI hJ hMa hMc hNa hNc
  have hcc := isCadlag_covariation hI hJ hMa hMc hNa hNc
  obtain ⟨A, hA, hp, h⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hca
    (p := fun a ↦ Continuous a ∧ a 0 = 0 ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨continuous_const, rfl, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩ (by
      filter_upwards [hc, jump_covariation_ae_eq hI hJ hMa hMc hNa hNc,
        ae_covariation_zero hI hJ hMa hMc hNa hNc,
        ae_locallyBoundedVariationOn_covariation hI hJ hMa hMc hNa hNc] with ω h1 h2 h3 h4
      refine ⟨(continuous_iff_sub_leftLim_eq_zero (hcc ω)).2 fun t ↦ ?_, h3, h4⟩
      rw [h2, h1.continuousWithinAt.leftLim_eq, sub_self, zero_mul])
  have hAA : IsCompensator 𝓕 P A A := ⟨⟨hA, fun ω ↦ (hp ω).1.isCadlag, fun ω ↦ (hp ω).2.1,
    fun ω ↦ (hp ω).2.2⟩, hA.isStronglyPredictable_of_leftContinuous fun ω _ ↦
      (hp ω).1.continuousWithinAt, by
      rw [sub_self]
      exact isLocalMartingale_const (ξ := fun _ ↦ 0) stronglyMeasurable_const⟩
  exact ⟨A, (isPredictableBracket_iff_covariation hM hMa hMc hN hNa hNc hI hJ).2
    (hAA.of_isLocalMartingale_sub (isLocalMartingale_of_ae_eq_zero (fun t ↦ (hca t).sub (hA t))
      (fun ω ↦ (hcc ω).sub (hp ω).1.isCadlag) (h.mono fun ω h t ↦ by
        rw [Pi.sub_apply, Pi.sub_apply, h, sub_self]))), h⟩

/-- **For a continuous local martingale the two brackets agree**: every version of `⟨M, N⟩` is
`[M, N]`, if `M` or, by symmetry, `N` has continuous paths. The other local martingale may have
jumps. For a finite measure and a complete filtration. -/
theorem IsPredictableBracket.covariation_ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hB : IsPredictableBracket 𝓕 P M N B) (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hN : IsLocalMartingale N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P N J) (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J M N t ω = B t ω := by
  obtain ⟨A, hA, h⟩ :=
    exists_isPredictableBracket_covariation_ae_eq hM hMa hMc hN hNa hNc hI hJ hc
  filter_upwards [h, hA.ae_eq hB] with ω h1 h2 t
  rw [h1, h2]

end Continuous

end MathFinLib
