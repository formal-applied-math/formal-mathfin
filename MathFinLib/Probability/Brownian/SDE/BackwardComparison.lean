/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.PosPartPow
public import MathFinLib.Probability.Brownian.SDE.BackwardEquation

/-!
# Comparison of backward stochastic differential equations

For scalar backward equations `Y_t = ξ + ∫_t^T f(s, Y_s, Z_s) ds - ∫_t^T Z_s dB_s` a larger terminal
value and a larger driver give a larger solution. This is what makes `Y` a price: a claim that pays
more costs more.

**The comparison theorem** (Peng). Let `f` be Lipschitz in `(y, z)`, and let `(Y, Z)` and `(Y', Z')`
be square-integrable solutions for `(f, ξ)` and `(f', ξ')`. If `ξ ≤ ξ'` and `f ≤ f'` along
`(Y', Z')`, then `Y ≤ Y'` on `[0, T]`, almost surely. No filtration is singled out, and nothing but
the inequality is asked of `f'`. If both are Lipschitz drivers (`IsLipschitzDriver`: predictable at
fixed `(y, z)`, Lipschitz, and with a second moment of the integral of `|f(·, 0, 0)|`) and both
terminal values are square integrable, the comparison is strict: where `Y_t = Y'_t`, the two
solutions agree after `t`, `ξ = ξ'`, and `f = f'` along `(Y', Z')` after `t`.

**The proof.** Both parts are statements on one process `X = Y - Y'` with `dX = -g dt + ∑ⱼ σⱼ dBʲ`
and `g ≤ K (|X| + ‖σ‖)`. If `X_T ≤ 0` then `X ≤ 0`: apply Itô's formula in the mean to a smooth
version of `(X⁺)²`, in which the noise term absorbs `‖σ‖`. If `X ≤ 0`, then a zero of `X` persists:
up to an exponential factor `√(ε - X)` has no upward drift, and `ε` tends to zero. The drivers are
not linearised, and the measure is not changed.

**Linear equations.** For the driver `β y + ∑ⱼ γⱼ zⱼ + φ` the solution is
`Y_t = E[Γ_T ξ + ∫_t^T Γ_s φ_s ds | ℱ_t] / Γ_t`, where `dΓ = Γ (β dt + ∑ⱼ γⱼ dBʲ)`. In finance `Γ`
is a state-price density. The process `Γ` is an argument of the theorem, and its existence is not
shown here.

## Main definitions

* `FilteredIto.IsScalarBSDESolution`: a square-integrable solution of a scalar backward equation. It
  is `IsBSDESolution` for one component; `isScalarBSDESolution_iff` writes it out in real numbers.

## Main results

* `HasItoDifferential.ae_forall_nonpos_of_terminal`,
  `HasItoDifferential.ae_forall_eq_zero_of_eq_zero`: the maximum principle for Itô differentials
  and its strong form.
* `FilteredIto.IsScalarBSDESolution.ae_le`, `FilteredIto.IsScalarBSDESolution.ae_le'`: the
  comparison theorem, with the Lipschitz condition on the one or the other driver.
* `FilteredIto.IsScalarBSDESolution.ae_eq_of_eq`: strict comparison.
* `FilteredIto.IsScalarBSDESolution.mul_ae_eq_condExp`: the solution of a linear equation.
* `FilteredIto.IsLipschitzDriver.exists_unique_isScalarBSDESolution`: existence and uniqueness.

## References

* [S. Peng, *A generalized dynamic programming principle and Hamilton–Jacobi–Bellman
  equation*][Peng1992]
* [N. El Karoui, S. Peng and M. C. Quenez, *Backward Stochastic Differential Equations in
  Finance*][ElKarouiPengQuenez1997]
* [W. Yang, *Backward Stochastic Differential Equations in Financial Mathematics*][Yang2023BSDE],
  Theorem 1.23 and Proposition 1.18

## Tags

backward stochastic differential equation, comparison theorem, strict comparison, maximum principle,
linear equation, state-price density, MSC 60H10, MSC 60H30, MSC 91G20
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT trimMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T K : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ}

/-! ### The comparison principle for Itô differentials -/

/-- The comparison principle under moment conditions, for a filtration that contains the null
sets. -/
private lemma ae_forall_nonpos_of_moments (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X g : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ -g s ω) σ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (hg2 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hg : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, g t ω ≤ K * (|X t ω| + ‖fun j ↦ σ j t ω‖))
    (hT : ∀ᵐ ω ∂μ, X T ω ≤ 0) : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ 0 := by
  let L : ℝ≥0 := 2 * K + K ^ 2
  have hXm : Measurable (Function.uncurry X) :=
    ((hXa.isStronglyPredictable_of_leftContinuous
      fun ω _ ↦ (hXc ω).continuousWithinAt).mono ℱ.predictable_le_prod).measurable
  -- the bound for each time and each parameter of the smoothing
  have key (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ ω, ENNReal.ofReal (max (X t ω) 0 ^ 2) ∂μ
      ≤ ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ 2) * ENNReal.ofReal (Real.exp (L * T)) := by
    obtain ⟨ψ, hψ, hψ0, hψC, h1, h2, h3, h3', h4, h5, h6⟩ :=
      exists_contDiff_max_zero_sq_le (ε := 1 / (n + 1 : ℝ)) (by positivity)
        ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
    let e (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (ψ (X t ω)) ∂μ
    have hψm : Measurable fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (ψ (X p.1 p.2)) :=
      (hψ.continuous.measurable.comp hXm).ennreal_ofReal
    have hsw (t : ℝ≥0) : ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (L * ψ (X s ω)) ∂timeMeasure ∂μ
        = L * ∫⁻ s in Ioc t T, e s ∂timeMeasure := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_lintegral_swap (by
          simp only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          exact ((hψm.const_mul _).comp measurable_swap).aemeasurable)]
      refine lintegral_congr fun s ↦ ?_
      simp only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
    have hen (t : ℝ≥0) (ht : t ≤ T) : e t ≤ ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ 2)
        + L * ∫⁻ s in Ioc t T, e s ∂timeMeasure := by
      have h7 := hX.lintegral_comp_add_le h0 hBc hXa hXc hXs (by simpa only [eNorm_neg] using hg2)
        hσ hψ hψ0 (C := 3) hψC h1 h2 (p := fun _ _ ↦ 0) (q := fun s ω ↦ L * ψ (X s ω)) (by
          filter_upwards [hg] with ω h8
          filter_upwards [h8] with s h9
          refine ⟨le_rfl, ?_⟩
          have h10 := h6 K (X s ω) ‖fun j ↦ σ j s ω‖ K.coe_nonneg (norm_nonneg _)
          have h11 : deriv ψ (X s ω) * g s ω
              ≤ deriv ψ (X s ω) * (K * (|X s ω| + ‖fun j ↦ σ j s ω‖)) :=
            mul_le_mul_of_nonneg_left h9 (h3 _)
          have h12 : ‖fun j ↦ σ j s ω‖ ≤ √(∑ j, σ j s ω * σ j s ω) := by
            refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦
              Real.abs_le_sqrt ?_
            rw [sq]
            exact Finset.single_le_sum (f := fun j ↦ σ j s ω * σ j s ω)
              (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
          have h13 : ‖fun j ↦ σ j s ω‖ ^ 2 ≤ ∑ j, σ j s ω * σ j s ω :=
            (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)).1 h12
          have h14 := mul_le_mul_of_nonneg_left h13 (h3' (X s ω))
          have h15 : (L : ℝ) = 2 * K + K ^ 2 := by simp [L]
          rw [h15]
          linarith) ht
      simp only [ENNReal.ofReal_zero, lintegral_zero, add_zero, hsw] at h7
      refine h7.trans (add_le_add_left ?_ _)
      refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ 2)) ?_).trans ?_
      · filter_upwards [hT] with ω h8 using ENNReal.ofReal_le_ofReal (h4 _ h8)
      · simp
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h5 _)).trans
      (Volterra.le_mul_exp_of_le_add_lintegral_Ioc (e := e) ?_ hen ht)
    have h7 (s : ℝ≥0) (hs : s ≤ T) :
        e s ≤ 3 * (1 + ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ) := by
      have h8 : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) μ := aemeasurable_const
      calc e s ≤ ∫⁻ ω, 3 * (1 + runningSup (fun s ↦ X s ω) T ^ 2) ∂μ := by
            refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hψC _)).trans ?_
            rw [ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_ofNat,
              ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, ← sq_abs,
              ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
            gcongr
            exact enorm_le_runningSup (fun s ↦ X s ω) hs
        _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left' h8]
          simp
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ h7 s hs.2)
    rw [setLIntegral_const, timeMeasure_Ioc]
    finiteness
  have hzero (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, X t ω ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ 2)
        * ENNReal.ofReal (Real.exp (L * T))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1)
        (.inr (ENNReal.ofReal_ne_top (r := Real.exp (L * T))))
    have h1 : ∫⁻ ω, ENNReal.ofReal (max (X t ω) 0 ^ 2) ∂μ = 0 :=
      nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun n ↦ key n t ht)
    have hm : Measurable fun ω ↦ ENNReal.ofReal (max (X t ω) 0 ^ 2) :=
      (((hXm.comp measurable_prodMk_left).max measurable_const).pow_const 2).ennreal_ofReal
    filter_upwards [(lintegral_eq_zero_iff hm).1 h1] with ω h2
    have h3 : max (X t ω) 0 ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h2
    have h4 : max (X t ω) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    exact (le_max_left _ _).trans h4.le
  -- all times at once, by continuity
  filter_upwards [ae_all_iff.2 fun n ↦ hzero (min (TopologicalSpace.denseSeq ℝ≥0 n) T)
    (min_le_right _ _)] with ω hω t ht
  have h1 (s : ℝ≥0) : X (min s T) ω ≤ 0 :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on s
      (isClosed_le ((hXc ω).comp (continuous_id.min continuous_const)) continuous_const) hω
  simpa only [min_eq_left ht] using h1 t

/-- The moment conditions of `ae_forall_nonpos_of_moments` hold if the initial value is bounded. The
bound for the drift is one-sided; the other side follows from the equation, since `X_T ≤ 0`. -/
private lemma lintegral_sq_ne_top_of_bounded (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X g : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ -g s ω) σ)
    (hXm : Measurable (Function.uncurry X)) (hσm : ∀ j, Measurable (Function.uncurry (σ j)))
    (hX2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hσ2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖fun j ↦ σ j t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hg : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, g t ω ≤ K * (|X t ω| + ‖fun j ↦ σ j t ω‖))
    (hT : ∀ᵐ ω ∂μ, X T ω ≤ 0) {n : ℝ≥0} (hn : ∀ᵐ ω ∂μ, |X 0 ω| ≤ n) :
    ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞ ∧
      ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞ := by
  have hsup := hX.lintegral_runningSup_sq_le hBc
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := hX
  let M (ω : Ω) : ℝ := ∑ j, localItoMod (hB.filtered j) (hσ' j) T ω
  let σn (p : ℝ≥0 × Ω) : ℝ≥0∞ := ‖fun j ↦ σ j p.1 p.2‖ₑ
  have hσn : Measurable σn := (measurable_pi_iff.2 hσm).eNorm
  let R (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, (‖X s ω‖ₑ + σn (s, ω)) ∂timeMeasure
  have hσj (j : J) : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hσ2 (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
      pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (fun j ↦ σ j s ω) j)) 2)
  -- the equation at the horizon
  have heq : ∀ᵐ ω ∂μ, X T ω = X 0 ω - ∫ s in Ioc 0 T, g s ω ∂timeMeasure + M ω := by
    filter_upwards [he, hae, ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)] with ω h1 h2 h3
    have h4 := h1 0 zero_le
    simp only [h3, Pi.zero_apply, Finset.sum_const_zero, driftPath, Ioc_self, setIntegral_empty,
      add_zero] at h4
    have h5 : driftPath a' T ω = -∫ s in Ioc 0 T, g s ω ∂timeMeasure :=
      (integral_congr_ae h2).trans (integral_neg _)
    rw [h1 T le_rfl, h4, h5, sub_eq_add_neg]
  -- the noise at the horizon
  have hMm : AEMeasurable (fun ω ↦ ‖M ω‖ₑ ^ 2) μ :=
    ((Finset.aemeasurable_fun_sum _ fun j _ ↦ ((localItoMod_isStronglyPredictable (hB.filtered j)
      (hBc j) (hσ' j)).stronglyAdapted T |>.mono (ℱ.le T)).measurable.aemeasurable).eNorm).pow_const
        2
  have hM : ∫⁻ ω, ‖M ω‖ₑ ^ 2 ∂μ ≠ ∞ := by
    let N (j : J) (ω : Ω) : ℝ≥0∞ := ‖localItoMod (hB.filtered j) (hσ' j) T ω‖ₑ
    have hN (j : J) : AEMeasurable (fun ω ↦ N j ω ^ 2) μ :=
      (((localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hσ' j)).stronglyAdapted T
        |>.mono (ℱ.le T)).measurable.eNorm.pow_const 2).aemeasurable
    have hN2 (j : J) : ∫⁻ ω, N j ω ^ 2 ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 4) ENNReal.ofNat_ne_top (hσj j))
        ((lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le (enorm_le_runningSup
          (fun s ↦ localItoMod (hB.filtered j) (hσ' j) s ω) le_rfl) 2).trans
          ((lintegral_iSup_localItoMod_sq_le (hB.filtered j) (hBc j) (hσ' j) le_rfl).trans_eq ?_))
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hσe j] with ω hω
      exact lintegral_congr_ae (hω.mono fun s hs ↦ by simp only [hs])
    refine ne_top_of_le_ne_top (b := Fintype.card J * ∑ j, ∫⁻ ω, N j ω ^ 2 ∂μ)
      (ENNReal.mul_ne_top (by finiteness) (ENNReal.sum_ne_top.2 fun j _ ↦ hN2 j)) ?_
    rw [← lintegral_finsetSum' _ fun j _ ↦ hN j, ← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono fun ω ↦ (pow_le_pow_left₀ zero_le (eNorm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul _ _)
  -- the bound for the driver
  have hR : ∫⁻ ω, R ω ^ 2 ∂μ ≠ ∞ := by
    have h1 : Measurable fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2‖ₑ := hXm.eNorm
    have h2 : Measurable fun ω ↦ ∫⁻ s in Ioc 0 T, σn (s, ω) ^ 2 ∂timeMeasure :=
      Measurable.lintegral_prod_left' (hσn.pow_const 2)
    refine ne_top_of_le_ne_top (b := T * (2 * ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω‖ₑ ^ 2 ∂timeMeasure ∂μ
      + 2 * ∫⁻ ω, ∫⁻ t in Ioc 0 T, σn (t, ω) ^ 2 ∂timeMeasure ∂μ)) (by finiteness) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_right _ (h2.const_mul _),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun ω ↦ ?_
    have h3 : Measurable fun s ↦ ‖X s ω‖ₑ := h1.comp measurable_prodMk_right
    have h4 : Measurable fun s ↦ σn (s, ω) := hσn.comp measurable_prodMk_right
    refine (sq_setLIntegral_timeMeasure_le (h3.add h4)).trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_add_right _ ((h4.pow_const 2).const_mul _)]
    exact lintegral_mono fun s ↦ sq_add_two_le _ _
  have hpath : ∀ᵐ ω ∂μ, ∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure ≤ 2 * K * R ω + n + ‖M ω‖ₑ := by
    filter_upwards [heq, hae, hg, hT, hn] with ω h1 h2 h3 h4 h5
    have hi : IntegrableOn (fun s ↦ g s ω) (Ioc 0 T) timeMeasure :=
      ((hai ω).neg.congr (h2.mono fun s hs ↦ by simp [hs]))
    let p : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ENNReal.ofReal (g s ω) ∂timeMeasure
    let q : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ENNReal.ofReal (-g s ω) ∂timeMeasure
    have hG : ∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure < ∞ := hi.2
    have hp : p ≠ ∞ := ne_top_of_le_ne_top hG.ne (lintegral_mono fun s ↦ Real.ofReal_le_eNorm _)
    have hq : q ≠ ∞ := ne_top_of_le_ne_top hG.ne (lintegral_mono fun s ↦
      (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _))
    have hpq : ∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure = p + q := by
      have hm : AEMeasurable (fun s ↦ ENNReal.ofReal (-g s ω)) (timeMeasure.restrict (Ioc 0 T)) :=
        hi.aestronglyMeasurable.aemeasurable.neg.ennreal_ofReal
      rw [← lintegral_add_right' _ hm]
      refine lintegral_congr fun s ↦ ?_
      rcases le_total 0 (g s ω) with h | h
      · simp [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), Real.eNorm_of_nonneg h]
      · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← Real.eNorm_of_nonneg (neg_nonneg.2 h),
          eNorm_neg]
    have hpR : p ≤ K * R ω := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [h3] with s hs
      refine (ENNReal.ofReal_le_ofReal hs).trans_eq ?_
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _), ← Real.eNorm_eq_ofReal_abs,
        ofReal_norm]
    have hq' : q ≤ p + n + ‖M ω‖ₑ := by
      have h6 : ∫ s in Ioc 0 T, g s ω ∂timeMeasure = p.toReal - q.toReal :=
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
      have h7 : q.toReal ≤ p.toReal + n + |M ω| := by
        rw [h6] at h1
        linarith [abs_le.1 h5, neg_abs_le (M ω)]
      rw [← ENNReal.ofReal_toReal hq]
      refine (ENNReal.ofReal_le_ofReal h7).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
        ENNReal.ofReal_add ENNReal.toReal_nonneg n.coe_nonneg, ENNReal.ofReal_toReal hp,
        ENNReal.ofReal_coe_nnreal, Real.eNorm_eq_ofReal_abs]
    calc ∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure ≤ p + (p + n + ‖M ω‖ₑ) := by
          rw [hpq]
          gcongr
      _ ≤ K * R ω + (K * R ω + n + ‖M ω‖ₑ) := by gcongr
      _ = _ := by ring
  have hcomb {G F : Ω → ℝ≥0∞} (hG : ∫⁻ ω, G ω ^ 2 ∂μ ≠ ∞)
      (hF : ∀ᵐ ω ∂μ, F ω ≤ G ω + n + ‖M ω‖ₑ) : ∫⁻ ω, F ω ^ 2 ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := 3 * ∫⁻ ω, G ω ^ 2 ∂μ + 3 * (n : ℝ≥0∞) ^ 2
      + 3 * ∫⁻ ω, ‖M ω‖ₑ ^ 2 ∂μ) (by finiteness) ?_
    calc ∫⁻ ω, F ω ^ 2 ∂μ
      _ ≤ ∫⁻ ω, (3 * G ω ^ 2 + 3 * (n : ℝ≥0∞) ^ 2 + 3 * ‖M ω‖ₑ ^ 2) ∂μ :=
        lintegral_mono_ae (hF.mono fun ω h ↦
          (pow_le_pow_left₀ zero_le h 2).trans (sq_add_three_le _ _ _))
      _ = _ := by
        rw [lintegral_add_right' _ (hMm.const_mul _), lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have hg2 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞ := by
    refine hcomb (G := fun ω ↦ 2 * K * R ω) ?_ hpath
    simp only [mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    finiteness
  refine ⟨hg2, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨?_, by simpa only [eNorm_neg] using hg2⟩,
      ENNReal.sum_ne_top.2 fun j _ ↦ hσj j⟩)) hsup⟩
  refine hcomb hg2 ?_
  filter_upwards [heq, hn] with ω h1 h2
  rw [h1]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine eNorm_sub_le.trans ((add_comm _ _).trans_le (add_le_add ?_ ?_))
  · exact eNorm_integral_le_lintegral_eNorm _
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h2

/-- **The comparison principle for Itô differentials.** Let `dX = -g dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`
with `X` and `σ` square integrable in time and outcome, and `g ≤ K (|X| + ‖σ‖)`. If `X_T ≤ 0` almost
surely, then almost surely `X_t ≤ 0` for all `t ≤ T`. -/
theorem HasItoDifferential.ae_forall_nonpos_of_terminal (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X g : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ -g s ω) σ)
    (hX2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hσ2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖fun j ↦ σ j t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hg : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, g t ω ≤ K * (|X t ω| + ‖fun j ↦ σ j t ω‖))
    (hT : ∀ᵐ ω ∂μ, X T ω ≤ 0) : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ 0 := by
  have h0 : nullsAlg mΩ μ ≤ ItoLocalMartingale.nullAugmentation ℱ μ 0 := le_sup_right
  have hX' := hX.nullAugmentation hBc
  -- a continuous adapted version, and predictable versions of the coefficients of the noise
  obtain ⟨Z, hZa, hZc, hZe⟩ := hX'.exists_version hBc h0
  choose τ hτ hτe using fun j ↦ (hX'.noise j).exists_pathwiseSquareIntegrable
  have hτe' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, (fun j ↦ τ j t ω) = fun j ↦ σ j t ω := by
    filter_upwards [ae_all_iff.2 hτe] with ω h1
    filter_upwards [ae_all_iff.2 h1] with t h2 using funext h2
  have hZ : HasItoDifferential hB.nullAugmentation T Z (fun s ω ↦ -g s ω) τ :=
    hX'.congr (hZe.mono fun ω h t ht ↦ (h t ht).symm) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl)
      fun j ↦ (hτe j).mono fun ω h ↦ h.mono fun s hs ↦ hs.symm
  have hZm : Measurable (Function.uncurry Z) :=
    ((hZa.isStronglyPredictable_of_leftContinuous
      fun ω _ ↦ (hZc ω).continuousWithinAt).mono
        (ItoLocalMartingale.nullAugmentation ℱ μ).predictable_le_prod).measurable
  -- the process on the event that its initial value is at most `n`
  have hZ2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Z t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hX2 (lintegral_mono_ae ?_)
    filter_upwards [hZe] with ω h1
    exact setLIntegral_mono' measurableSet_Ioc fun t ht ↦ by rw [h1 t ht.2]
  have hτ2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖fun j ↦ τ j t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hσ2 (lintegral_mono_ae ?_)
    filter_upwards [hτe'] with ω h1
    exact lintegral_mono_ae (h1.mono fun t ht ↦ by rw [ht])
  have key (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, {ω | ‖Z 0 ω‖ ≤ n}.indicator (fun _ ↦ 1) ω * Z t ω ≤ 0 := by
    let u : Ω → ℝ := {ω | ‖Z 0 ω‖ ≤ n}.indicator fun _ ↦ 1
    have hA : MeasurableSet[ItoLocalMartingale.nullAugmentation ℱ μ 0] {ω | ‖Z 0 ω‖ ≤ n} :=
      (hZa 0).norm.measurableSet_le stronglyMeasurable_const
    have hu : Measurable[ItoLocalMartingale.nullAugmentation ℱ μ 0] u :=
      (stronglyMeasurable_const.indicator hA).measurable
    have hu01 (ω : Ω) : u ω = 0 ∨ u ω = 1 := by
      by_cases h : ω ∈ {ω | ‖Z 0 ω‖ ≤ n}
      · exact .inr (indicator_of_mem h _)
      · exact .inl (indicator_of_notMem h _)
    have hU : HasItoDifferential hB.nullAugmentation T (fun _ ↦ u) (fun _ _ ↦ 0) fun _ _ _ ↦ 0 :=
      HasItoDifferential.of_driftPath _ hBc hu (.const 0)
        (ae_of_all _ fun ω t _ ↦ by simp [driftPath])
    have hUZ : HasItoDifferential hB.nullAugmentation T (fun t ω ↦ u ω * Z t ω)
        (fun s ω ↦ -(u ω * g s ω)) fun j s ω ↦ u ω * τ j s ω :=
      (HasItoDifferential.mul hBc h0 hU hZ).congr (ae_of_all _ fun ω t _ ↦ rfl)
        (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
        fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp
    have hle1 (ω : Ω) (y : ℝ) : ‖u ω * y‖ ≤ ‖y‖ := by
      rcases hu01 ω with h | h <;> simp [h]
    have hun (ω : Ω) (t : ℝ≥0) : ‖fun j ↦ u ω * τ j t ω‖ = u ω * ‖fun j ↦ τ j t ω‖ := by
      rcases hu01 ω with h | h
      · simp only [h, zero_mul]
        exact norm_zero
      · simp only [h, one_mul]
    have hgu : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
        u ω * g t ω ≤ K * (|u ω * Z t ω| + ‖fun j ↦ u ω * τ j t ω‖) := by
      filter_upwards [hg, hτe', hZe] with ω h1 h2 h3
      filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with t h4 h5 ht
      rw [hun, h5, h3 t ht.2]
      rcases hu01 ω with h | h
      · simp [h]
      · simpa [h] using h4
    have hTu : ∀ᵐ ω ∂μ, u ω * Z T ω ≤ 0 := by
      filter_upwards [hT, hZe] with ω h1 h2
      rw [h2 T le_rfl]
      rcases hu01 ω with h | h
      · simp [h]
      · simpa [h] using h1
    have hum : Measurable u := hu.mono ((ItoLocalMartingale.nullAugmentation ℱ μ).le 0) le_rfl
    have hτm (j : J) : Measurable (Function.uncurry (τ j)) :=
      ((hτ j).predictable.mono
        (ItoLocalMartingale.nullAugmentation ℱ μ).predictable_le_prod).measurable
    have hbd := lintegral_sq_ne_top_of_bounded (K := K) (n := n) hBc hUZ
      ((hum.comp measurable_snd).mul hZm) (fun j ↦ (hum.comp measurable_snd).mul (hτm j)) ?_ ?_ hgu
      hTu ?_
    · refine ae_forall_nonpos_of_moments (K := K) h0 hBc hUZ (fun t ↦ ?_)
        (fun ω ↦ continuous_const.mul (hZc ω)) hbd.2 hbd.1 (fun j ↦ ?_) hgu hTu
      · exact ((hu.mono ((ItoLocalMartingale.nullAugmentation ℱ μ).mono zero_le)
          le_rfl).stronglyMeasurable).mul (hZa t)
      · refine ne_top_of_le_ne_top hτ2 (lintegral_mono fun ω ↦ lintegral_mono fun t ↦
          pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 ?_) 2)
        exact (hle1 ω _).trans (norm_le_pi_norm (fun j ↦ τ j t ω) j)
    · exact ne_top_of_le_ne_top hZ2 (lintegral_mono fun ω ↦ lintegral_mono fun t ↦
        pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 (hle1 ω _)) 2)
    · refine ne_top_of_le_ne_top hτ2 (lintegral_mono fun ω ↦ lintegral_mono fun t ↦
        pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 ?_) 2)
      rw [hun]
      rcases hu01 ω with h | h <;> simp [h]
    · refine ae_of_all _ fun ω ↦ ?_
      change |u ω * Z 0 ω| ≤ n
      by_cases h : ω ∈ {ω | ‖Z 0 ω‖ ≤ n}
      · rw [show u ω = 1 from indicator_of_mem h _, one_mul]
        exact h
      · rw [show u ω = 0 from indicator_of_notMem h _, zero_mul, abs_zero]
        exact n.cast_nonneg
  filter_upwards [ae_all_iff.2 key, hZe] with ω h1 h2 t ht
  obtain ⟨n, hn⟩ := exists_nat_ge ‖Z 0 ω‖
  have h3 := h1 n t ht
  rw [indicator_of_mem (by exact hn), one_mul, h2 t ht] at h3
  exact h3

/-! ### When the bound is attained -/

section Attained

variable {X g : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}

/-- One step of the strong maximum principle: the mean of `√(ε - X_s)` on the event `X_t = 0`. -/
private lemma setLIntegral_sqrt_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X (fun s ω ↦ -g s ω) σ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (hg2 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hX0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ 0)
    (hg : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, g t ω ≤ K * (|X t ω| + ‖fun j ↦ σ j t ω‖))
    {ε : ℝ} (hε : 0 < ε) {t s : ℝ≥0} (hts : t ≤ s) (hs : s ≤ T) :
    ∫⁻ ω in {ω | X t ω = 0}, ENNReal.ofReal √(ε - X s ω) ∂μ
      ≤ ENNReal.ofReal √ε * ENNReal.ofReal (Real.exp (((K + K ^ 2) / 2 : ℝ≥0) * T)) := by
  let A : Set Ω := {ω | X t ω = 0}
  have hA : MeasurableSet[ℱ t] A := (hXa t).measurable (measurableSet_singleton 0)
  let L : ℝ≥0 := (K + K ^ 2) / 2
  let ψ (x : ℝ) : ℝ := √(ε - x)
  let U (s : ℝ≥0) (ω : Ω) : ℝ := ψ (X s ω)
  let a (s : ℝ≥0) (ω : Ω) : ℝ := deriv ψ (X s ω) * -g s ω
    + (1 / 2) * (deriv (deriv ψ) (X s ω) * ∑ j, σ j s ω * σ j s ω)
  have hψ : ContDiffOn ℝ 2 ψ (Iio ε) :=
    (contDiffOn_const.sub contDiffOn_id).sqrt fun x hx ↦ (sub_pos.2 hx).ne'
  -- the two derivatives
  have hψ1 {x : ℝ} (hx : x < ε) : HasDerivAt ψ (-(1 / (2 * √(ε - x)))) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub ε).sqrt (sub_pos.2 hx).ne'
  have hψ2 {x : ℝ} (hx : x < ε) : deriv (deriv ψ) x = -(1 / (4 * √(ε - x) ^ 3)) := by
    have hq : 0 < √(ε - x) := Real.sqrt_pos.2 (sub_pos.2 hx)
    have h1 : deriv ψ =ᶠ[𝓝 x] fun y ↦ -(2 * √(ε - y))⁻¹ := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [(hψ1 hy).deriv, one_div]
    have h2 : HasDerivAt (fun y ↦ -(2 * √(ε - y))⁻¹) _ x :=
      (((hψ1 hx).const_mul 2).inv (by positivity)).neg
    rw [h1.deriv_eq, h2.deriv]
    simp only [ψ]
    field_simp
    ring
  have hU : HasItoDifferential hB.nullAugmentation T U a fun j s ω ↦
      deriv ψ (X s ω) * σ j s ω :=
    (hX.nullAugmentation hBc).comp_scalar hBc le_sup_right isOpen_Iio hψ
      (hX0.mono fun ω h t ht ↦ (h t ht).trans_lt hε)
  have hUm (s : ℝ≥0) : Measurable (U s) :=
    (measurable_const.sub ((hXa s).measurable.mono (ℱ.le s) le_rfl)).sqrt
  have hXm : Measurable (Function.uncurry X) :=
    ((hXa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hXc ω).continuousWithinAt).mono
      ℱ.predictable_le_prod).measurable
  have hUj : Measurable fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (U p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hXm).sqrt
  -- the maximum of `U`
  let R (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ X s ω) T
  have hUR (r : ℝ≥0) (hr : r ≤ T) (ω : Ω) : ‖U r ω‖ₑ ≤ ENNReal.ofReal (2 + ε) + R ω ^ 2 := by
    have h1 : U r ω ≤ 2 + ε + X r ω ^ 2 := by
      refine (Real.sqrt_le_sqrt (sub_le_sub_left (neg_abs_le (X r ω)) ε)).trans ?_
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 := abs_nonneg (X r ω)
      rw [← sq_abs (X r ω)]
      nlinarith [sq_nonneg (|X r ω| - 1), sq_nonneg (|X r ω| ^ 2), mul_nonneg hε.le h2]
    rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (sq_nonneg _), ← sq_abs,
      ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    gcongr
    exact enorm_le_runningSup (fun s ↦ X s ω) hr
  have hcfin : ∫⁻ ω, (ENNReal.ofReal (2 + ε) + R ω ^ 2) ∂μ ≠ ∞ := by
    rw [lintegral_add_left measurable_const]
    exact ENNReal.add_ne_top.2 ⟨by simp, hXs⟩
  have hUs : ∫⁻ ω, runningSup (fun s ↦ U s ω) T ∂μ ≠ ∞ := ne_top_of_le_ne_top hcfin
    (lintegral_mono fun ω ↦ runningSup_le fun r hr ↦ hUR r hr ω)
  -- the drift of `U` is integrable
  have ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞ := by
    let D : ℝ≥0 := (1 / (2 * √ε) + 1 / (4 * √ε ^ 3)).toNNReal
    have hεq := Real.sqrt_pos.2 hε
    have hD : (D : ℝ) = 1 / (2 * √ε) + 1 / (4 * √ε ^ 3) := Real.coe_toNNReal _ (by positivity)
    have hle {x : ℝ} (hx : x ≤ 0) : √ε ≤ √(ε - x) := Real.sqrt_le_sqrt (by linarith)
    have h1 := lintegral_chain_drift_ne_top (C := D) (ψ₁ := fun x ↦ if x ≤ 0 then deriv ψ x else 0)
      (ψ₂ := fun x ↦ if x ≤ 0 then deriv (deriv ψ) x else 0) hXa hXc hX.drift hX.noise
      (fun x ↦ ?_) (fun x ↦ ?_) hXs (by simpa only [eNorm_neg] using hg2) hσ
    · refine ne_top_of_le_ne_top h1 (lintegral_mono_ae ?_)
      filter_upwards [hX0] with ω h2
      refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
      simp only [ite_eq_left (h2 r hr.2)]
      exact le_rfl
    · split_ifs with hx
      · rw [(hψ1 (hx.trans_lt hε)).deriv, abs_neg, abs_of_nonneg (by positivity), hD]
        have h2 : 1 / (2 * √(ε - x)) ≤ 1 / (2 * √ε) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (hle hx) zero_le_two)
        have h3 : 0 ≤ 1 / (4 * √ε ^ 3) := by positivity
        have h4 : 0 ≤ 1 / (2 * √ε) := by positivity
        nlinarith [abs_nonneg x]
      · rw [abs_zero]
        positivity
    · split_ifs with hx
      · rw [hψ2 (hx.trans_lt hε), abs_neg, abs_of_nonneg (by positivity), hD]
        have h2 : 1 / (4 * √(ε - x) ^ 3) ≤ 1 / (4 * √ε ^ 3) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hεq.le (hle hx) 3) zero_le_four)
        exact h2.trans (le_add_of_nonneg_left (by positivity))
      · rw [abs_zero]
        exact D.coe_nonneg
  have haU : ∀ᵐ ω ∂μ, ∀ᵐ r ∂timeMeasureT T, a r ω ≤ L * U r ω := by
    filter_upwards [hX0, hg] with ω h1 h2
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with r h3 hr
    have h4 := (h1 r hr.2).trans_lt hε
    have h5 : 0 < √(ε - X r ω) := Real.sqrt_pos.2 (sub_pos.2 h4)
    have h6 : |X r ω| ≤ √(ε - X r ω) ^ 2 := by
      rw [Real.sq_sqrt (sub_pos.2 h4).le, abs_of_nonpos (h1 r hr.2)]
      linarith
    change deriv ψ (X r ω) * -g r ω + (1 / 2) * (deriv (deriv ψ) (X r ω)
      * ∑ j, σ j r ω * σ j r ω) ≤ _
    rw [(hψ1 h4).deriv, hψ2 h4]
    have h7 := pi_norm_sq_le_sum fun j ↦ σ j r ω
    simp only [sq] at h7
    change _ ≤ ((K : ℝ) + K ^ 2) / 2 * √(ε - X r ω)
    generalize ∑ j, σ j r ω * σ j r ω = S at *
    generalize ‖fun j ↦ σ j r ω‖ = n at *
    generalize √(ε - X r ω) = q at *
    have h8 : g r ω ≤ K * (q ^ 2 + n) := h3.trans (by gcongr)
    have h9 : ((K : ℝ) + K ^ 2) / 2 * q
        - (-(1 / (2 * q)) * -g r ω + 1 / 2 * (-(1 / (4 * q ^ 3)) * S))
        = (4 * q ^ 2 * (K * (q ^ 2 + n) - g r ω) + (S - n * n) + (2 * K * q ^ 2 - n) ^ 2)
          / (8 * q ^ 3) := by
      field_simp
      ring
    rw [← sub_nonneg, h9]
    have h10 := sub_nonneg.2 h8
    have h11 := sub_nonneg.2 h7
    positivity
  -- the mean of `U` on the event, after `t`
  let F (r : ℝ≥0) : ℝ≥0∞ := if t ≤ r then ∫⁻ ω in A, ENNReal.ofReal (U r ω) ∂μ else 0
  have hFc (r : ℝ≥0) (hr : r ≤ T) : F r ≤ ∫⁻ ω, (ENNReal.ofReal (2 + ε) + R ω ^ 2) ∂μ := by
    simp only [F]
    split_ifs
    · refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun ω ↦ ?_)
      exact (Real.ofReal_le_eNorm _).trans (hUR r hr ω)
    · exact zero_le
  have hF (r : ℝ≥0) (hr : r ≤ T) :
      F r ≤ ENNReal.ofReal √ε + L * ∫⁻ u in Ioc 0 r, F u ∂timeMeasure := by
    by_cases htr : t ≤ r
    swap
    · simp only [F, ite_eq_right htr]
      exact zero_le
    have hUi : Integrable (U r) μ := ⟨(hUm r).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      exact (lintegral_mono fun ω ↦ hUR r hr ω).trans_lt hcfin.lt_top⟩
    have h1 := (HasItoDifferential.setIntegral_eq (hB := hB) hBc hU
      (fun s ↦ (hUm s).aestronglyMeasurable) hUs ha htr hr hA).2
    have h2 : ∫ ω in A, U t ω ∂μ ≤ √ε := by
      rw [setIntegral_congr_fun ((ℱ.le t) A hA) fun ω (hω : X t ω = 0) ↦
        (by simp [U, ψ, hω] : U t ω = √ε), setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) measureReal_le_one
    simp only [F, ite_eq_left htr]
    rw [← ofReal_integral_eq_lintegral_ofReal hUi.integrableOn
      (ae_of_all _ fun ω ↦ Real.sqrt_nonneg _), h1]
    refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal h2) ?_)
    have hsub : Ioc t r ⊆ Ioc 0 T := Ioc_subset_Ioc zero_le hr
    calc ENNReal.ofReal (∫ ω in A, ∫ u in Ioc t r, a u ω ∂timeMeasure ∂μ)
      _ ≤ ∫⁻ ω in A, ∫⁻ u in Ioc t r, ENNReal.ofReal (a u ω) ∂timeMeasure ∂μ :=
        (ofReal_integral_le_lintegral_ofReal _).trans
          (lintegral_mono fun ω ↦ ofReal_integral_le_lintegral_ofReal _)
      _ ≤ ∫⁻ ω in A, ∫⁻ u in Ioc t r, L * ENNReal.ofReal (U u ω) ∂timeMeasure ∂μ := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [haU] with ω h3
        refine lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset hsub ?_)
        filter_upwards [h3] with u h4
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal h4
      _ = L * ∫⁻ u in Ioc t r, ∫⁻ ω in A, ENNReal.ofReal (U u ω) ∂μ ∂timeMeasure := by
        rw [lintegral_lintegral_swap
          (by exact ((hUj.const_mul _).comp measurable_swap).aemeasurable)]
        simp only [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      _ ≤ L * ∫⁻ u in Ioc 0 r, F u ∂timeMeasure := by
        refine mul_le_mul_right ((setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_).trans
          (lintegral_mono_set (Ioc_subset_Ioc_left zero_le))) _
        simp only [F, ite_eq_left hu.1.le]
        exact le_rfl
  -- Gronwall's inequality, backwards in time
  have hrev := Volterra.le_mul_exp_of_le_add_lintegral_Ioc (T := T) (e := fun x ↦ F (T - x))
    (A := ENNReal.ofReal √ε) (L := L) ?_ (fun x hx ↦ ?_) (tsub_le_self (a := T) (b := s))
  · simp only [tsub_tsub_cancel_of_le hs, F, ite_eq_left hts] at hrev
    exact hrev
  · refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc 0 T, (∫⁻ ω, (ENNReal.ofReal (2 + ε) + R ω ^ 2) ∂μ)
      ∂timeMeasure) ?_ (setLIntegral_mono' measurableSet_Ioc fun x _ ↦ hFc _ tsub_le_self)
    rw [setLIntegral_const, timeMeasure_Ioc]
    exact ENNReal.mul_ne_top hcfin ENNReal.ofReal_ne_top
  · have h1 := hF (T - x) tsub_le_self
    rwa [← Volterra.setLIntegral_timeMeasure_sub_left F tsub_le_self,
      tsub_tsub_cancel_of_le hx] at h1

/-- **The strong maximum principle for Itô differentials.** Let `dX = -g dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`
with `X ≤ 0` and `g ≤ K (|X| + ‖σ‖)`, where the maximum of `|X|`, the integral of `|g|` over time
and `σ` are square integrable. For almost every outcome with `X_t = 0` the process stays zero up to
`T`, and `g` and `σ` vanish almost everywhere on `(t, T]`. -/
theorem HasItoDifferential.ae_forall_eq_zero_of_eq_zero
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X (fun s ω ↦ -g s ω) σ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (hg2 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖g s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hX0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ 0)
    (hg : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, g t ω ≤ K * (|X t ω| + ‖fun j ↦ σ j t ω‖))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, X t ω = 0 → (∀ s ∈ Icc t T, X s ω = 0) ∧
      ∀ᵐ s ∂timeMeasure.restrict (Ioc t T), g s ω = 0 ∧ ∀ j, σ j s ω = 0 := by
  let A : Set Ω := {ω | X t ω = 0}
  have hA : MeasurableSet[ℱ t] A := (hXa t).measurable (measurableSet_singleton 0)
  have hAm : MeasurableSet A := (ℱ.le t) A hA
  have hone (s : ℝ≥0) (hs : s ∈ Icc t T) : ∀ᵐ ω ∂μ, ω ∈ A → X s ω = 0 := by
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (((K + K ^ 2) / 2 : ℝ≥0) * T))
    have h1 (n : ℕ) : ∫⁻ ω in A, ENNReal.ofReal √(-X s ω) ∂μ
        ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * c := by
      have h2 := setLIntegral_sqrt_le hBc hX hXa hXc hXs hg2 hσ hX0 hg
        (ε := (1 / ((n : ℝ) + 1)) ^ 2) (by positivity) hs.1 hs.2
      rw [Real.sqrt_sq (by positivity)] at h2
      refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)).trans h2
      rw [sub_eq_add_neg]
      exact le_add_of_nonneg_left (by positivity)
    have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * c) atTop
        (𝓝 (ENNReal.ofReal 0 * c)) := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (Or.inr ENNReal.ofReal_ne_top)
    have h4 : ∫⁻ ω in A, ENNReal.ofReal √(-X s ω) ∂μ = 0 := by
      have h5 := ge_of_tendsto' h3 h1
      simpa using h5
    have hm : Measurable fun ω ↦ ENNReal.ofReal √(-X s ω) := ENNReal.measurable_ofReal.comp
      ((hXa s).measurable.mono (ℱ.le s) le_rfl).neg.sqrt
    filter_upwards [(ae_restrict_iff' hAm).1 ((lintegral_eq_zero_iff hm).1 h4), hX0]
      with ω h5 h6 hω
    have h7 := ENNReal.ofReal_eq_zero.1 (h5 hω)
    have h8 := Real.sqrt_eq_zero'.1 (le_antisymm h7 (Real.sqrt_nonneg _))
    exact le_antisymm (h6 s hs.2) (neg_nonpos.1 h8)
  have hall : ∀ᵐ ω ∂μ, ω ∈ A → ∀ s ∈ Icc t T, X s ω = 0 := by
    have h1 := LocalisationInMeasure.ae_forall_eq_of_continuousOn_of_antitone (μ := μ) (T := T)
      (Y := fun s ω ↦ X (max s t) ω) (Y' := fun _ _ ↦ 0) (A := fun _ ↦ A)
      (ae_of_all _ fun ω ↦ ((hXc ω).comp (continuous_id.max continuous_const)).continuousOn)
      (ae_of_all _ fun _ ↦ continuousOn_const) antitone_const
      fun s hs ↦ hone _ ⟨le_max_right _ _, max_le hs.2 ht⟩
    filter_upwards [h1] with ω h2 hω s hs
    simpa [max_eq_left hs.1] using h2 s ⟨zero_le, hs.2⟩ hω
  have hsub : Ioc t T ⊆ Ioc 0 T := Ioc_subset_Ioc_left zero_le
  have hXm (s : ℝ≥0) : AEStronglyMeasurable (X s) μ := ((hXa s).mono (ℱ.le s)).aestronglyMeasurable
  have hle_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
    rcases le_total x 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have hfin {G : Ω → ℝ≥0∞} (hG : ∫⁻ ω, G ω ^ 2 ∂μ ≠ ∞) : ∫⁻ ω, G ω ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + G ω ^ 2) ∂μ) ?_ (lintegral_mono fun ω ↦ hle_sq _)
    rw [lintegral_add_left measurable_const]
    simpa using hG
  -- a nonnegative integral over time that has the mean zero on the event
  have hzero {v : ℝ≥0 → Ω → ℝ} (hi : Integrable (fun ω ↦ ∫ s in Ioc t T, v s ω ∂timeMeasure) μ)
      (h0 : ∫ ω in A, ∫ s in Ioc t T, v s ω ∂timeMeasure ∂μ = 0)
      (hv : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᵐ s ∂timeMeasure.restrict (Ioc t T), 0 ≤ v s ω)
      (hvi : ∀ᵐ ω ∂μ, ω ∈ A → IntegrableOn (fun s ↦ v s ω) (Ioc t T) timeMeasure) :
      ∀ᵐ ω ∂μ, ω ∈ A → ∀ᵐ s ∂timeMeasure.restrict (Ioc t T), v s ω = 0 := by
    have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hAm).2
      (hv.mono fun ω h hω ↦ integral_nonneg_of_ae (h hω))) hi.integrableOn).1 h0
    filter_upwards [(ae_restrict_iff' hAm).1 h1, hv, hvi] with ω h2 h3 h4 hω
    exact (setIntegral_eq_zero_iff_of_nonneg_ae (h3 hω) (h4 hω)).1 (h2 hω)
  have hpath {v : ℝ≥0 → Ω → ℝ}
      (hv : PredictableMemLp (ItoLocalMartingale.nullAugmentation ℱ μ) μ T 1 v) :
      ∀ᵐ ω ∂μ, ω ∈ A → IntegrableOn (fun s ↦ v s ω) (Ioc t T) timeMeasure := by
    obtain ⟨w, -, hwi, hwe⟩ := hv
    filter_upwards [hwe] with ω h1 _
    exact IntegrableOn.mono_set ((memLp_one_iff_integrable.1 (hwi ω)).congr h1) hsub
  have hX' := hX.nullAugmentation hBc
  -- the noise, from the square of `X`
  have hσ0 : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᵐ s ∂timeMeasure.restrict (Ioc t T), ∀ j, σ j s ω = 0 := by
    have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
      funext x
      simp
    have hd2 : deriv (deriv fun x : ℝ ↦ x ^ 2) = fun _ ↦ 2 := by
      rw [hd1]
      funext x
      simp
    have hsq := hX'.comp_scalar (g := fun x ↦ x ^ 2) hBc le_sup_right isOpen_univ
      (contDiff_id.pow 2).contDiffOn
      (ae_of_all _ fun _ _ _ ↦ mem_univ _)
    rw [hd2, hd1] at hsq
    have h1 := HasItoDifferential.setIntegral_eq (hB := hB) hBc hsq (fun s ↦ (hXm s).pow 2)
      (ne_top_of_le_ne_top hXs (lintegral_mono fun ω ↦ runningSup_le fun s hs ↦ by
        rw [eNorm_pow]
        exact pow_le_pow_left₀ zero_le (enorm_le_runningSup (fun s ↦ X s ω) hs) 2))
      (lintegral_chain_drift_ne_top (C := 2) (ψ₁ := fun x ↦ 2 * x) (ψ₂ := fun _ ↦ 2) hXa hXc
        hX.drift hX.noise (fun x ↦ by
          rw [abs_mul, abs_two, NNReal.coe_ofNat]
          linarith [abs_nonneg x])
        (fun _ ↦ by simp) hXs (by simpa only [eNorm_neg] using hg2) hσ) ht le_rfl hA
    have hends (s : ℝ≥0) (hs : s ∈ Icc t T) : ∫ ω in A, X s ω ^ 2 ∂μ = 0 := by
      rw [setIntegral_congr_ae hAm (hall.mono fun ω h hω ↦ (by simp [h hω s hs] :
        X s ω ^ 2 = 0)), integral_zero]
    rw [hends T ⟨ht, le_rfl⟩, hends t ⟨le_rfl, ht⟩, zero_add] at h1
    have hdr : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᵐ s ∂timeMeasure.restrict (Ioc t T), 2 * X s ω * -g s ω
        + 1 / 2 * (2 * ∑ j, σ j s ω * σ j s ω) = ∑ j, σ j s ω * σ j s ω := by
      filter_upwards [hall] with ω h2 hω
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [h2 hω s ⟨hs.1.le, hs.2⟩]
      ring
    have h2 := hzero h1.1 h1.2.symm (hdr.mono fun ω h hω ↦ (h hω).mono fun s hs ↦
      (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _).trans_eq hs.symm) (hpath hsq.drift)
    filter_upwards [h2, hdr] with ω h3 h4 hω
    filter_upwards [h3 hω, h4 hω] with s h5 h6 j
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).1
      (h6.symm.trans h5) j (Finset.mem_univ j))
  -- the drift, from `X` itself
  have h1 := HasItoDifferential.setIntegral_eq (hB := hB) hBc hX' hXm (hfin hXs)
    (by simpa only [eNorm_neg] using hfin hg2) ht le_rfl hA
  have hends (s : ℝ≥0) (hs : s ∈ Icc t T) : ∫ ω in A, X s ω ∂μ = 0 := by
    rw [setIntegral_congr_ae hAm (hall.mono fun ω h hω ↦ h hω s hs), integral_zero]
  rw [hends T ⟨ht, le_rfl⟩, hends t ⟨le_rfl, ht⟩, zero_add] at h1
  have h2 := hzero h1.1 h1.2.symm (by
    filter_upwards [hg, hσ0, hall] with ω h3 h4 h5 hω
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h3, h4 hω,
      ae_restrict_mem measurableSet_Ioc] with s h6 h7 hs
    rw [h5 hω s ⟨hs.1.le, hs.2⟩, funext h7] at h6
    refine neg_nonneg.2 (h6.trans_eq ?_)
    rw [abs_zero, zero_add, show (fun _ : J ↦ (0 : ℝ)) = 0 from rfl, norm_zero, mul_zero])
    (hpath hX'.drift)
  filter_upwards [hall, hσ0, h2] with ω h3 h4 h5 hω
  refine ⟨h3 hω, ?_⟩
  filter_upwards [h4 hω, h5 hω] with s h6 h7
  exact ⟨neg_eq_zero.1 h7, h6⟩

end Attained

namespace FilteredIto

variable {f f' : ℝ≥0 → Ω → ℝ → (J → ℝ) → ℝ} {ξ ξ' : Ω → ℝ} {Y Y' : ℝ≥0 → Ω → ℝ}
  {Z Z' : ℝ≥0 → Ω → J → ℝ}

/-- **The scalar backward equation** `Y_t = ξ + ∫_t^T f(s, Y_s, Z_s) ds - ∫_t^T Z_s dB_s`: the
equation of `IsBSDESolution` with one component, for a real process `Y` and a real driver. -/
def IsScalarBSDESolution (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (f : ℝ≥0 → Ω → ℝ → (J → ℝ) → ℝ)
    (ξ : Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → J → ℝ) : Prop :=
  IsBSDESolution (ι := Unit) hB T (fun t ω y z _ ↦ f t ω (y ()) (z ())) (fun ω _ ↦ ξ ω)
    (fun t ω _ ↦ Y t ω) fun t ω _ ↦ Z t ω

/-- The norm of a vector with one component. -/
lemma enorm_const_unit {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖fun _ : Unit ↦ x‖ₑ = ‖x‖ₑ :=
  le_antisymm (eNorm_le_iff_norm_le.2 (pi_norm_const_le x))
    (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (fun _ : Unit ↦ x) ()))

/-- The scalar equation in terms of real processes. -/
theorem isScalarBSDESolution_iff : IsScalarBSDESolution hB T f ξ Y Z ↔
    StronglyAdapted ℱ Y ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
    ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Y t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ ∧
    ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Z t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ ∧
    PredictableMemLp ℱ μ T 1 (fun t ω ↦ f t ω (Y t ω) (Z t ω)) ∧
    ∃ hZ : ∀ j, PathwiseSquareIntegrable ℱ T fun t ω ↦ Z t ω j,
      ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = ξ ω + ∫ s in Ioc t T, f s ω (Y s ω) (Z s ω) ∂timeMeasure
        - ∑ j, (localItoMod (hB.filtered j) (hZ j) T ω
          - localItoMod (hB.filtered j) (hZ j) t ω) := by
  constructor
  · intro h
    refine ⟨fun t ↦ (measurable_pi_apply ()).stronglyMeasurable.comp_measurable
      (h.adapted t).measurable, fun ω ↦ (continuous_apply ()).comp (h.continuous ω),
      by simpa only [enorm_const_unit] using h.lintegral_sq_ne_top,
      by simpa only [enorm_const_unit] using h.lintegral_integrand_sq_ne_top, h.driver (),
      h.integrand (), h.equation.mono fun ω h1 t ht ↦ h1 t ht ()⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact
      { adapted := fun t ↦ ((@measurable_pi_iff _ _ _ (ℱ t) _ _).2
          fun _ ↦ (h1 t).measurable).stronglyMeasurable
        continuous := fun ω ↦ continuous_pi fun _ ↦ h2 ω
        lintegral_sq_ne_top := by simpa only [enorm_const_unit] using h3
        integrand := fun _ ↦ h6
        lintegral_integrand_sq_ne_top := by simpa only [enorm_const_unit] using h4
        driver := fun _ ↦ h5
        equation := h7.mono fun ω h8 t ht _ ↦ h8 t ht }

omit [IsProbabilityMeasure μ] in
private lemma IsLipschitzDriver.unit (hf : IsLipschitzDriver ℱ μ T K f) : IsLipschitzDriver ℱ μ T K
    fun t ω (y : Unit → ℝ) (z : Unit → J → ℝ) (_ : Unit) ↦ f t ω (y ()) (z ()) where
  predictable := fun y z ↦ ((@measurable_pi_iff _ _ _ ℱ.predictable _ _).2
      fun _ ↦ (hf.predictable (y ()) (z ())).measurable).stronglyMeasurable
  lipschitz := fun t ht ω p q ↦ by
      rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
      refine (enorm_const_unit (f t ω (p.1 ()) (p.2 ()) - f t ω (q.1 ()) (q.2 ()))).trans_le ?_
      refine (enorm_sub_le_of_lipschitzWith (hf.lipschitz t ht ω) (p.1 (), p.2 ())
        (q.1 (), q.2 ())).trans ?_
      gcongr
      refine eNorm_le_iff_norm_le.2 (max_le ?_ ?_)
      · exact (norm_le_pi_norm (p.1 - q.1) ()).trans (le_max_left _ _)
      · exact (norm_le_pi_norm (p.2 - q.2) ()).trans (le_max_right _ _)
  lintegral_zero_ne_top := by
      simpa only [Pi.zero_apply, enorm_const_unit] using hf.lintegral_zero_ne_top

/-- **The size of a solution of a scalar equation**:
`E sup_{t ≤ T} Y² + E ∫₀ᵀ |Z|² dt ≤ C (E ξ² + E (∫₀ᵀ |f(t, 0, 0)| dt)²)` for a Lipschitz driver. -/
theorem IsScalarBSDESolution.lintegral_sq_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsLipschitzDriver ℱ μ T K f) (h : IsScalarBSDESolution hB T f ξ Y Z) :
    ∫⁻ ω, (⨆ t ≤ T, ‖Y t ω‖ₑ) ^ 2 ∂μ + ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Z t ω‖ₑ ^ 2 ∂timeMeasure ∂μ
      ≤ bsdeConst Unit J T K * (∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, (∫⁻ t in Ioc 0 T, ‖f t ω 0 0‖ₑ ∂timeMeasure) ^ 2 ∂μ) := by
  simpa only [Pi.zero_apply, enorm_const_unit]
    using IsBSDESolution.lintegral_sq_le hBc hf.unit.lipschitz h

/-- The maximum of a solution has a second moment, for a Lipschitz driver and a square-integrable
terminal value. -/
theorem IsScalarBSDESolution.lintegral_iSup_sq_ne_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsLipschitzDriver ℱ μ T K f) (h : IsScalarBSDESolution hB T f ξ Y Z)
    (hξ : MemLp ξ 2 μ) : ∫⁻ ω, (⨆ t ≤ T, ‖Y t ω‖ₑ) ^ 2 ∂μ ≠ ∞ := by
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨(memLp_two_iff_lintegral hξ.aestronglyMeasurable).1 hξ,
      hf.lintegral_zero_ne_top⟩)) (le_self_add.trans (h.lintegral_sq_le hBc hf))

/-- A linear combination of two solutions solves the equation with the linear combination of the
terminal values, and with that of the drivers along the two solutions. -/
theorem IsScalarBSDESolution.linearCombination (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z') (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (a b : ℝ) :
    IsScalarBSDESolution hB T
      (fun t ω _ _ ↦ a * f t ω (Y t ω) (Z t ω) + b * f' t ω (Y' t ω) (Z' t ω))
      (fun ω ↦ a * ξ ω + b * ξ' ω) (fun t ω ↦ a * Y t ω + b * Y' t ω)
      fun t ω ↦ a • Z t ω + b • Z' t ω :=
  IsBSDESolution.linearCombination h h' hBc a b

/-- **The conditional expectation in a scalar equation**: if `Y_t` is integrable at a time `t ≤ T`,
then `Y_t = E[ξ + ∫_t^T f(s, Y_s, Z_s) ds | ℱ_t]`. -/
theorem IsScalarBSDESolution.ae_eq_condExp (h : IsScalarBSDESolution hB T f ξ Y Z)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {t : ℝ≥0} (ht : t ≤ T) (hY : Integrable (Y t) μ) :
    Y t =ᵐ[μ] μ[fun ω ↦ ξ ω + ∫ s in Ioc t T, f s ω (Y s ω) (Z s ω) ∂timeMeasure | ℱ t] :=
  IsBSDESolution.ae_eq_condExp h hBc () ht hY

/-- **Existence and uniqueness for a scalar Lipschitz driver.** -/
theorem IsLipschitzDriver.exists_unique_isScalarBSDESolution (hf : IsLipschitzDriver ℱ μ T K f)
    (hrep : HasPredictableRepresentation hB T) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hξ : AEStronglyMeasurable[ℱ T] ξ μ)
    (hξ2 : MemLp ξ 2 μ) :
    ∃ Y Z, IsScalarBSDESolution hB T f ξ Y Z ∧ ∀ Y' Z', IsScalarBSDESolution hB T f ξ Y' Z' →
      (∀ᵐ ω ∂μ, ∀ t ≤ T, Y' t ω = Y t ω) ∧
        ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, Z' t ω = Z t ω := by
  obtain ⟨Y, Z, h, hu⟩ := hf.unit.exists_unique_isBSDESolution hrep h0 hBc (ξ := fun ω _ ↦ ξ ω)
    (by
      obtain ⟨F, hF, hFe⟩ := hξ
      exact ⟨fun ω _ ↦ F ω, ((@measurable_pi_iff _ _ _ (ℱ T) _ _).2
        fun _ ↦ hF.measurable).stronglyMeasurable, hFe.mono fun ω h ↦ funext fun _ ↦ h⟩)
    (MemLp.of_eval fun _ ↦ hξ2)
  refine ⟨fun t ω ↦ Y t ω (), fun t ω ↦ Z t ω (), h, fun Y' Z' h' ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hu _ _ h'
  exact ⟨h1.mono fun ω h3 t ht ↦ congrFun (h3 t ht) (),
    h2.mono fun ω h3 ↦ h3.mono fun t ht ↦ congrFun ht ()⟩

omit [IsProbabilityMeasure μ] in
/-- The bound for the difference of two drivers along two processes, if a Lipschitz driver `F` lies
between them: `f ≤ F` along the first process and `F ≤ f'` along the second. -/
private lemma ae_sub_le_of_lipschitzWith {F : ℝ≥0 → Ω → ℝ → (J → ℝ) → ℝ}
    (hF : ∀ t ≤ T, ∀ ω, LipschitzWith K fun p : ℝ × (J → ℝ) ↦ F t ω p.1 p.2)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, f t ω (Y t ω) (Z t ω) ≤ F t ω (Y t ω) (Z t ω))
    (h' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, F t ω (Y' t ω) (Z' t ω) ≤ f' t ω (Y' t ω) (Z' t ω)) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, f t ω (Y t ω) (Z t ω) - f' t ω (Y' t ω) (Z' t ω)
      ≤ K * (|Y t ω - Y' t ω| + ‖Z t ω - Z' t ω‖) := by
  filter_upwards [h, h'] with ω h1 h2
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with t h3 h4 ht
  have h5 := (hF t ht.2 ω).dist_le_mul (Y t ω, Z t ω) (Y' t ω, Z' t ω)
  rw [Real.dist_eq, dist_eq_norm, Prod.norm_def] at h5
  refine (sub_le_sub h3 h4).trans ((le_abs_self _).trans (h5.trans ?_))
  gcongr
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private lemma IsScalarBSDESolution.hasItoDifferential_sub (h : IsScalarBSDESolution hB T f ξ Y Z)
    (h' : IsScalarBSDESolution hB T f' ξ' Y' Z') (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    HasItoDifferential hB T (fun t ω ↦ Y t ω - Y' t ω)
      (fun t ω ↦ -(f t ω (Y t ω) (Z t ω) - f' t ω (Y' t ω) (Z' t ω)))
      fun j t ω ↦ Z t ω j - Z' t ω j :=
  ((IsBSDESolution.hasItoDifferential h hBc ()).sub
    (IsBSDESolution.hasItoDifferential h' hBc ()) hBc).congr
    (ae_of_all _ fun ω t _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by ring)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ rfl

private lemma IsScalarBSDESolution.lintegral_integrand_sub_sq_ne_top
    (h : IsScalarBSDESolution hB T f ξ Y Z) (h' : IsScalarBSDESolution hB T f' ξ' Y' Z') :
    ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Z t ω - Z' t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  obtain ⟨-, -, -, h2, -⟩ := isScalarBSDESolution_iff.1 h
  obtain ⟨-, -, -, h2', -⟩ := isScalarBSDESolution_iff.1 h'
  exact lintegral_setLIntegral_sub_sq_ne_top
    ((measurable_pi_apply ()).comp (IsBSDESolution.measurable_uncurry_integrand h')) h2 h2'

/-- The driver along a solution, by a predictable process. -/
private lemma IsScalarBSDESolution.exists_isStronglyPredictable
    (hf : IsLipschitzDriver ℱ μ T K f) (h : IsScalarBSDESolution hB T f ξ Y Z) :
    ∃ φ : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ φ ∧
      (∀ t ≤ T, ∀ ω, φ t ω = f t ω (Y t ω) (Z t ω)) ∧
      ∫⁻ ω, (∫⁻ t in Ioc 0 T, ‖φ t ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞ := by
  obtain ⟨h1, h2, h3, h4, -, h5, -⟩ := isScalarBSDESolution_iff.1 h
  exact hf.exists_isStronglyPredictable_comp
    (h1.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (h2 ω).continuousWithinAt)
    ((@measurable_pi_iff _ _ _ ℱ.predictable _ _).2
      fun j ↦ (h5 j).predictable.measurable).stronglyMeasurable h3 h4

/-- The comparison theorem from a bound for the difference of the drivers along the two
solutions. -/
private lemma IsScalarBSDESolution.ae_le_of_sub_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsScalarBSDESolution hB T f ξ Y Z) (h' : IsScalarBSDESolution hB T f' ξ' Y' Z')
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω)
    (hg : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, f t ω (Y t ω) (Z t ω) - f' t ω (Y' t ω) (Z' t ω)
      ≤ K * (|Y t ω - Y' t ω| + ‖Z t ω - Z' t ω‖)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ Y' t ω := by
  obtain ⟨-, -, h1, -⟩ := isScalarBSDESolution_iff.1 h
  obtain ⟨-, -, h1', -⟩ := isScalarBSDESolution_iff.1 h'
  have hYm : Measurable (Function.uncurry Y') :=
    (measurable_pi_apply ()).comp (IsBSDESolution.measurable_uncurry h')
  refine ((h.hasItoDifferential_sub h' hBc).ae_forall_nonpos_of_terminal (K := K) hBc
    (lintegral_setLIntegral_sub_sq_ne_top hYm h1 h1') (h.lintegral_integrand_sub_sq_ne_top h') hg
    ?_).mono fun ω h3 t ht ↦ sub_nonpos.1 (h3 t ht)
  filter_upwards [IsBSDESolution.terminal_ae h, IsBSDESolution.terminal_ae h', hξ] with ω h3 h4 h5
  rw [congrFun h3 (), congrFun h4 ()]
  exact sub_nonpos.2 h5

/-- **The comparison theorem** (Peng). Let `f` be `K`-Lipschitz in `(y, z)`, and let `(Y, Z)` and
`(Y', Z')` be square-integrable solutions for `(f, ξ)` and `(f', ξ')`. If `ξ ≤ ξ'` almost surely and
`f ≤ f'` along `(Y', Z')`, then `Y ≤ Y'` at all times, almost surely. Of `f'` nothing else is
asked. -/
theorem IsScalarBSDESolution.ae_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : ∀ t ≤ T, ∀ ω, LipschitzWith K fun p : ℝ × (J → ℝ) ↦ f t ω p.1 p.2)
    (h : IsScalarBSDESolution hB T f ξ Y Z) (h' : IsScalarBSDESolution hB T f' ξ' Y' Z')
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      f t ω (Y' t ω) (Z' t ω) ≤ f' t ω (Y' t ω) (Z' t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ Y' t ω :=
  h.ae_le_of_sub_le hBc h' hξ
    (ae_sub_le_of_lipschitzWith hf (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl) hff')

/-- The comparison theorem with the Lipschitz condition on the larger driver, and `f ≤ f'` along
the smaller solution. -/
theorem IsScalarBSDESolution.ae_le' (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf' : ∀ t ≤ T, ∀ ω, LipschitzWith K fun p : ℝ × (J → ℝ) ↦ f' t ω p.1 p.2)
    (h : IsScalarBSDESolution hB T f ξ Y Z) (h' : IsScalarBSDESolution hB T f' ξ' Y' Z')
    (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      f t ω (Y t ω) (Z t ω) ≤ f' t ω (Y t ω) (Z t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ Y' t ω :=
  h.ae_le_of_sub_le hBc h' hξ
    (ae_sub_le_of_lipschitzWith hf' hff' (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl))

/-- **Strict comparison** (Peng). In the comparison theorem let both drivers satisfy
`IsLipschitzDriver`, which adds predictability at fixed `(y, z)` and a second moment of the integral
of `|f(·, 0, 0)|`, and let both terminal values be square integrable. For almost every outcome with
`Y_t = Y'_t` at a time `t ≤ T`, `Y = Y'` on `[t, T]`, `ξ = ξ'`, and `Z = Z'` and `f = f'` along
`(Y', Z')` almost everywhere on `(t, T]`. So a claim that pays more on an event costs strictly more
on that event at each earlier time. -/
theorem IsScalarBSDESolution.ae_eq_of_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {K' : ℝ≥0}
    (hf : IsLipschitzDriver ℱ μ T K f) (hf' : IsLipschitzDriver ℱ μ T K' f')
    (h : IsScalarBSDESolution hB T f ξ Y Z) (h' : IsScalarBSDESolution hB T f' ξ' Y' Z')
    (hξ2 : MemLp ξ 2 μ) (hξ2' : MemLp ξ' 2 μ) (hξ : ∀ᵐ ω ∂μ, ξ ω ≤ ξ' ω)
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      f t ω (Y' t ω) (Z' t ω) ≤ f' t ω (Y' t ω) (Z' t ω)) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, Y t ω = Y' t ω → (∀ s ∈ Icc t T, Y s ω = Y' s ω) ∧ ξ ω = ξ' ω ∧
      ∀ᵐ s ∂timeMeasure.restrict (Ioc t T),
        Z s ω = Z' s ω ∧ f s ω (Y' s ω) (Z' s ω) = f' s ω (Y' s ω) (Z' s ω) := by
  obtain ⟨hYa, hYc, -⟩ := isScalarBSDESolution_iff.1 h
  obtain ⟨hYa', hYc', -⟩ := isScalarBSDESolution_iff.1 h'
  have hYs := h.lintegral_iSup_sq_ne_top hBc hf hξ2
  have hYs' := h'.lintegral_iSup_sq_ne_top hBc hf' hξ2'
  have hR' : AEMeasurable (fun ω ↦ runningSup (fun s ↦ Y' s ω) T) μ := aemeasurable_runningSup
    (fun s ↦ ((hYa' s).mono (ℱ.le s)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (hYc' ω).continuousOn)
  -- the second moment of a sum of two variables
  have hadd {F G H : Ω → ℝ≥0∞} (hF : ∫⁻ ω, F ω ^ 2 ∂μ ≠ ∞) (hG : ∫⁻ ω, G ω ^ 2 ∂μ ≠ ∞)
      (hGm : AEMeasurable G μ) (hle : ∀ ω, H ω ≤ F ω + G ω) : ∫⁻ ω, H ω ^ 2 ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := 2 * ∫⁻ ω, F ω ^ 2 ∂μ + 2 * ∫⁻ ω, G ω ^ 2 ∂μ) (by finiteness) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_add_right' _ ((hGm.pow_const 2).const_mul 2)]
    exact lintegral_mono fun ω ↦ (pow_le_pow_left₀ zero_le (hle ω) 2).trans (sq_add_two_le _ _)
  have hXs : ∫⁻ ω, runningSup (fun s ↦ Y s ω - Y' s ω) T ^ 2 ∂μ ≠ ∞ :=
    hadd hYs hYs' hR' fun ω ↦ runningSup_le fun s hs ↦ eNorm_sub_le.trans (add_le_add
      (enorm_le_runningSup (fun s ↦ Y s ω) hs) (enorm_le_runningSup (fun s ↦ Y' s ω) hs))
  obtain ⟨φ, -, hφe, hφ2⟩ := h.exists_isStronglyPredictable hf
  obtain ⟨φ', hφ', hφe', hφ2'⟩ := h'.exists_isStronglyPredictable hf'
  have hφm : Measurable fun p : ℝ≥0 × Ω ↦ ‖φ' p.1 p.2‖ₑ :=
    (hφ'.mono ℱ.predictable_le_prod).measurable.eNorm
  have hg2 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖f s ω (Y s ω) (Z s ω) - f' s ω (Y' s ω) (Z' s ω)‖ₑ
      ∂timeMeasure) ^ 2 ∂μ ≠ ∞ := by
    refine hadd hφ2 hφ2' (Measurable.lintegral_prod_left' hφm).aemeasurable fun ω ↦ ?_
    have h1 : Measurable fun s ↦ ‖φ' s ω‖ₑ := hφm.comp measurable_prodMk_right
    rw [← lintegral_add_right _ h1]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    rw [← hφe s hs.2, ← hφe' s hs.2]
    exact eNorm_sub_le
  have hg : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, f t ω (Y t ω) (Z t ω) - f' t ω (Y' t ω) (Z' t ω)
      ≤ K * (|Y t ω - Y' t ω| + ‖Z t ω - Z' t ω‖) :=
    ae_sub_le_of_lipschitzWith hf.lipschitz
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl) hff'
  have key := (h.hasItoDifferential_sub h' hBc).ae_forall_eq_zero_of_eq_zero (K := K) hBc
    (fun s ↦ (hYa s).sub (hYa' s)) (fun ω ↦ (hYc ω).sub (hYc' ω)) hXs hg2
    (fun j ↦ ne_top_of_le_ne_top (h.lintegral_integrand_sub_sq_ne_top h')
      (lintegral_mono fun ω ↦ lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le
        (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (Z s ω - Z' s ω) j)) 2))
    ((h.ae_le hBc hf.lipschitz h' hξ hff').mono fun ω h1 s hs ↦ sub_nonpos.2 (h1 s hs)) hg ht
  filter_upwards [key, IsBSDESolution.terminal_ae h, IsBSDESolution.terminal_ae h']
    with ω h1 h2 h3 hω
  obtain ⟨h4, h5⟩ := h1 (sub_eq_zero.2 hω)
  have h6 (s : ℝ≥0) (hs : s ∈ Icc t T) : Y s ω = Y' s ω := sub_eq_zero.1 (h4 s hs)
  refine ⟨h6, ?_, ?_⟩
  · have h7 := h6 T ⟨ht, le_rfl⟩
    rwa [congrFun h2 (), congrFun h3 ()] at h7
  · filter_upwards [h5, ae_restrict_mem measurableSet_Ioc] with s h7 hs
    have h8 : Z s ω = Z' s ω := funext fun j ↦ sub_eq_zero.1 (h7.2 j)
    exact ⟨h8, by rw [← sub_eq_zero, ← h7.1, h6 s ⟨hs.1.le, hs.2⟩, h8]⟩

/-! ### Linear equations -/

/-- **The solution of a linear equation is a conditional expectation.** Let `(Y, Z)` solve the
equation with driver `β y + ∑ⱼ γⱼ zⱼ + φ`, Lipschitz in `(y, z)`, and a square-integrable terminal
value `ξ`. Let `Γ` be adapted with `dΓ = Γ (β dt + ∑ⱼ γⱼ dBʲ)` on `[0, T]` and
`E sup_{t ≤ T} Γ_t² < ∞`. Then `Γ_t Y_t = E[Γ_T ξ + ∫_t^T Γ_s φ_s ds | ℱ_t]` for `t ≤ T`. In finance
`Γ` is a state-price density. Its sign plays no role here. -/
theorem IsScalarBSDESolution.mul_ae_eq_condExp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {β φ Γ : ℝ≥0 → Ω → ℝ} {γ : ℝ≥0 → Ω → J → ℝ}
    (hf : IsLipschitzDriver ℱ μ T K fun t ω y (z : J → ℝ) ↦
      β t ω * y + ∑ j, γ t ω j * z j + φ t ω)
    (h : IsScalarBSDESolution hB T (fun t ω y z ↦ β t ω * y + ∑ j, γ t ω j * z j + φ t ω) ξ Y Z)
    (hξ : MemLp ξ 2 μ)
    (hΓ : HasItoDifferential hB T Γ (fun t ω ↦ β t ω * Γ t ω) fun j t ω ↦ γ t ω j * Γ t ω)
    (hΓa : StronglyAdapted ℱ Γ) (hΓ2 : ∫⁻ ω, (⨆ t ≤ T, ‖Γ t ω‖ₑ) ^ 2 ∂μ ≠ ∞) {t : ℝ≥0}
    (ht : t ≤ T) :
    (fun ω ↦ Γ t ω * Y t ω) =ᵐ[μ]
      μ[fun ω ↦ Γ T ω * ξ ω + ∫ s in Ioc t T, Γ s ω * φ s ω ∂timeMeasure | ℱ t] := by
  obtain ⟨hYa, -, -, -, -, _, heq⟩ := isScalarBSDESolution_iff.1 h
  have hφ2 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖φ s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞ := by
    simpa using hf.lintegral_zero_ne_top
  have hφm (ω : Ω) : Measurable fun s ↦ ‖φ s ω‖ₑ := by
    have h1 := ((hf.predictable 0 0).mono ℱ.predictable_le_prod).measurable.eNorm.comp
      (measurable_prodMk_right (y := ω))
    simpa [Function.comp_def] using h1
  have hY2 : ∫⁻ ω, runningSup (fun s ↦ Y s ω) T ^ 2 ∂μ ≠ ∞ :=
    h.lintegral_iSup_sq_ne_top hBc hf hξ
  -- products of two square-integrable variables
  have hprod {F G : Ω → ℝ≥0∞} (hF : AEMeasurable F μ) (hF2 : ∫⁻ ω, F ω ^ 2 ∂μ ≠ ∞)
      (hG2 : ∫⁻ ω, G ω ^ 2 ∂μ ≠ ∞) : ∫⁻ ω, F ω * G ω ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, F ω ^ 2 ∂μ + ∫⁻ ω, G ω ^ 2 ∂μ)
      (ENNReal.add_ne_top.2 ⟨hF2, hG2⟩) ?_
    rw [← lintegral_add_left' (hF.pow_const 2)]
    refine lintegral_mono fun ω ↦ ?_
    rcases le_total (F ω) (G ω) with h1 | h1
    · exact (mul_le_mul_left h1 _).trans ((sq (G ω)).ge.trans le_add_self)
    · exact (mul_le_mul_right h1 _).trans ((sq (F ω)).ge.trans le_self_add)
  have hΓs : AEMeasurable (fun ω ↦ runningSup (fun s ↦ Γ s ω) T) μ := aemeasurable_runningSup
    (fun s ↦ ((hΓa s).mono (ℱ.le s)).aestronglyMeasurable) (hΓ.ae_continuousOn hBc)
  -- the product has no term in `Y` and `Z` in its drift
  have hX : HasItoDifferential hB.nullAugmentation T (fun t ω ↦ Γ t ω * Y t ω)
      (fun t ω ↦ -(Γ t ω * φ t ω)) fun j t ω ↦ Γ t ω * Z t ω j + Y t ω * (γ t ω j * Γ t ω) := by
    refine ((hΓ.nullAugmentation hBc).mul hBc le_sup_right
      ((IsBSDESolution.hasItoDifferential h hBc ()).nullAugmentation hBc)).congr
      (ae_of_all _ fun ω t _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl
    have h1 : ∑ j, γ s ω j * Γ s ω * Z s ω j = Γ s ω * ∑ j, γ s ω j * Z s ω j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h1]
    ring
  have key := HasItoDifferential.ae_eq_condExp_of_nullAugmentation (hB := hB) hBc hX
    (fun s ↦ (hΓa s).mul (hYa s))
    (ne_top_of_le_ne_top (hprod hΓs hΓ2 hY2) (lintegral_mono fun ω ↦ runningSup_le fun s hs ↦ ?_))
    (ne_top_of_le_ne_top (hprod hΓs hΓ2 hφ2) (lintegral_mono fun ω ↦ ?_)) ht
  · refine key.trans (condExp_congr_ae ?_)
    filter_upwards [heq] with ω h1
    rw [h1 T le_rfl, integral_neg]
    simp
  · exact (eNorm_mul _ _).le.trans (mul_le_mul' (enorm_le_runningSup (fun s ↦ Γ s ω) hs)
      (enorm_le_runningSup (fun s ↦ Y s ω) hs))
  · rw [← lintegral_const_mul _ (hφm ω)]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    rw [eNorm_neg]
    exact (eNorm_mul _ _).le.trans
      (mul_le_mul' (enorm_le_runningSup (fun s ↦ Γ s ω) hs.2) le_rfl)

end FilteredIto

end MathFinLib
