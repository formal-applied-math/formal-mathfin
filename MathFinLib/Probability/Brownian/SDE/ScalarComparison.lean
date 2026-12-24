/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.YamadaFunction
public import MathFinLib.Probability.Brownian.SDE.ItoSubmartingale
public import MathFinLib.Probability.Brownian.SDE.LipschitzEstimate

/-!
# The comparison theorem for scalar Itô processes

Let `dX = a dt + ∑ⱼ σⱼ dBʲ` and `dY = b dt + ∑ⱼ τⱼ dBʲ` on `[0, T]`, for one finite family of
Brownian motions, with `X₀ ≤ Y₀`. If at the times at which `X > Y`

* the drifts satisfy `a - b ≤ K (X - Y)`, and
* the noise coefficients satisfy `∑ⱼ (σⱼ - τⱼ)² ≤ A (X - Y)`,

then `X ≤ Y` on `[0, T]`, almost surely. The coefficients are only predictable and integrable along
the paths, no moment is assumed, and nothing is asked at the times at which `X ≤ Y`.

For two equations with one diffusion coefficient `σ` the second condition says that `σ` is Hölder
continuous with the exponent `1/2` in the state, as `σ(x) = ξ √x⁺`. So the theorem compares the
solutions of two equations with ordered drifts. With equal drifts it is Yamada and Watanabe's
theorem that the solution is unique, and with the constant solution `0` on one side it keeps the
other nonnegative.

The proof applies a Yamada function `φ` to `D = X - Y`. It is a `C²` function close to `x ↦ x⁺` with
`φ''(x) |x| ≤ ε`. The noise part of the drift of `φ(D)` is then of order `ε`, and `φ(D)` is at most
its own integral, a small constant and a local martingale. A Gronwall lemma for such processes
bounds the mean of `D⁺`.

## Main results

* `lintegral_ofReal_le_mul_exp_of_isLocalMartingale`: if `0 ≤ Y_t ≤ a + K ∫₀ᵗ Y ds + M_t` for a
  continuous local martingale `M` from `0`, then `E Y_t ≤ a e^{K t}`.
* `HasItoDifferential.lintegral_ofReal_le_of_isYamadaFunction`: the mean of `D⁺` when
  `∑ⱼ γⱼ² ≤ A D + c` for the noise coefficients `γⱼ` of `D`. The constant `c` lets the coefficients
  of two equations differ, which is what the construction of a solution needs.
* `HasItoDifferential.exists_forall_lintegral_ofReal_le`: that mean is small when `c` is, whatever
  the process.
* `HasItoDifferential.ae_forall_nonpos`: with `c = 0` the process `D` stays at or below zero.
* `HasItoDifferential.ae_forall_le`: the comparison theorem.

## References

* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §5.2, Propositions 2.13 and 2.18

## Tags

comparison theorem, pathwise uniqueness, Yamada–Watanabe theorem, Hölder coefficients, Gronwall
lemma, local martingale, Itô process, MSC 60H10
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### A Gronwall lemma with a local martingale -/

/-- **A Gronwall lemma with a local martingale.** Let `Y ≥ 0` be continuous and adapted and let `M`
be a continuous local martingale from `0`. If `Y_t ≤ a + K ∫₀ᵗ Y ds + M_t` for all `t ≤ T`, almost
surely, then `E Y_t ≤ a e^{K t}` for `t ≤ T`. That the means are finite is a conclusion. -/
theorem lintegral_ofReal_le_mul_exp_of_isLocalMartingale {Y M : ℝ≥0 → Ω → ℝ}
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (hY0 : ∀ t ω, 0 ≤ Y t ω)
    (hM : IsLocalMartingale M ℱ μ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hM0 : ∀ ω, M 0 ω = 0) {a K : ℝ≥0}
    (h : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ a + K * ∫ s in Ioc 0 t, Y s ω ∂timeMeasure + M t ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (Y t ω) ∂μ ≤ a * ENNReal.ofReal (Real.exp (K * t)) := by
  -- both processes, stopped when `|M|` reaches `n + 1`
  let Z (n : ℕ) : ℝ≥0 → Ω → ℝ := stoppedProcess Y (exitTime M (n + 1))
  let N (n : ℕ) : ℝ≥0 → Ω → ℝ := stoppedProcess M (exitTime M (n + 1))
  have hN (n : ℕ) : Martingale (N n) ℱ μ := martingale_stoppedProcess_exitTime hM hMa hMc hM0 n
  have hNb (n : ℕ) (t : ℝ≥0) (ω : Ω) : N n t ω ≤ ((n + 1 : ℕ) : ℝ) :=
    (le_abs_self _).trans (abs_stoppedProcess_exitTime_le hMc hM0 n t ω)
  have hN0 (n : ℕ) (t : ℝ≥0) : ∫ ω, N n t ω ∂μ = 0 := by
    have h1 := (hN n).setIntegral_eq (zero_le : 0 ≤ t) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h1
    rw [← h1]
    exact integral_eq_zero_of_ae (ae_of_all _ fun ω ↦
      (stoppedProcess_eq_of_le (u := M) (τ := exitTime M (n + 1)) (by simp)).trans (hM0 ω))
  have hZc (n : ℕ) (ω : Ω) : Continuous fun t ↦ Z n t ω := (hYc ω).comp (continuous_untopA_min _)
  have hZm (n : ℕ) : Measurable (Function.uncurry (Z n)) :=
    measurable_uncurry_of_continuous_of_measurable (hZc n) fun t ↦
      ((stronglyAdapted_stoppedProcess hYa (fun ω ↦ (hYc ω).isCadlag.isRightContinuous)
        (isStoppingTime_exitTime_of_measurable (fun t ↦ (hMa t).measurable) hMc (n + 1)) t).mono
          (ℱ.le t)).measurable
  have hZ0 (n : ℕ) (t : ℝ≥0) (ω : Ω) : 0 ≤ Z n t ω := hY0 _ _
  have hZi (n : ℕ) (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s ↦ Z n s ω) (Ioc 0 t) timeMeasure :=
    (hZc n ω).integrableOn_Ioc
  have hstep (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Z n t ω ≤ a + K * ∫ s in Ioc 0 t, Z n s ω ∂timeMeasure + N n t ω := by
    filter_upwards [h] with ω h1 t ht
    let v : ℝ≥0 := (min (t : WithTop ℝ≥0) (exitTime M (n + 1) ω)).untopA
    have hv : (v : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (exitTime M (n + 1) ω) :=
      coe_untopA_min _ _
    have hvt : v ≤ t := WithTop.coe_le_coe.1 (hv.le.trans (min_le_left _ _))
    have h2 : EqOn (fun s ↦ Y s ω) (fun s ↦ Z n s ω) (Ioc 0 v) := fun s hs ↦
      (stoppedProcess_eq_of_le (u := Y) (τ := exitTime M (n + 1))
        ((WithTop.coe_le_coe.2 hs.2).trans (hv.le.trans (min_le_right _ _)))).symm
    have h3 : ∫ s in Ioc 0 v, Y s ω ∂timeMeasure ≤ ∫ s in Ioc 0 t, Z n s ω ∂timeMeasure :=
      (setIntegral_congr_fun measurableSet_Ioc h2).trans_le
        (setIntegral_mono_set (hZi n ω t) (ae_of_all _ fun s ↦ hZ0 n s ω)
          (ae_of_all _ fun _ hs ↦ Ioc_subset_Ioc_right hvt hs))
    have h4 : Y v ω ≤ a + K * ∫ s in Ioc 0 v, Y s ω ∂timeMeasure + M v ω := h1 v (hvt.trans ht)
    have h5 := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
    change Y v ω ≤ a + K * ∫ s in Ioc 0 t, Z n s ω ∂timeMeasure + M v ω
    linarith
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Z n t ω ≤ (a + ((n + 1 : ℕ) : ℝ)) * Real.exp (K * T) := by
    filter_upwards [hstep n] with ω h1 t ht
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hZc n ω).continuousOn
    have h0 : (0 : ℝ) ≤ a + ((n + 1 : ℕ) : ℝ) := by positivity
    refine (Volterra.gronwall_timeMeasure (u := fun t ↦ Z n t ω) (C := K) (M := C) (T := T) h0
      K.coe_nonneg (hZi n ω T) (fun t ht ↦ (Real.le_norm_self _).trans (hC t ⟨zero_le, ht⟩))
      (fun t ht ↦ by linarith [h1 t ht, hNb n t ω]) t ht).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) K.coe_nonneg)) h0
  -- Gronwall's inequality for the means of the stopped process
  have hmean (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Z n t ω) ∂μ ≤ a * ENNReal.ofReal (Real.exp (K * t)) := by
    have hm : Measurable (Function.uncurry fun (r : ℝ≥0) (ω : Ω) ↦ ENNReal.ofReal (Z n r ω)) :=
      ENNReal.measurable_ofReal.comp (hZm n)
    refine le_mul_exp_of_le_add_lintegral (T := T)
      (M := ENNReal.ofReal ((a + ((n + 1 : ℕ) : ℝ)) * Real.exp (K * T)))
      (u := fun r ↦ ∫⁻ ω, ENNReal.ofReal (Z n r ω) ∂μ) hm.lintegral_prod_right'
      ENNReal.ofReal_ne_top (fun r hr ↦ ?_) (fun r hr ↦ ?_) ht
    · refine (lintegral_mono_ae ((hbound n).mono fun ω h1 ↦
        ENNReal.ofReal_le_ofReal (h1 r hr))).trans_eq ?_
      rw [lintegral_const, measure_univ, mul_one]
    · refine (lintegral_ofReal_le_of_sub_le (f := Z n r) (M := N n r)
        (r := fun ω ↦ a + K * ∫⁻ s in Ioc 0 r, ENNReal.ofReal (Z n s ω) ∂timeMeasure)
        ((hZm n).comp measurable_prodMk_left).aestronglyMeasurable (hZ0 n r)
        ((hN n).integrable r) (hN0 n r)
        (measurable_const.add (measurable_const.mul hm.lintegral_prod_left')).aemeasurable
        ?_).trans_eq ?_
      · filter_upwards [hstep n] with ω h1
        change ENNReal.ofReal (Z n r ω - N n r ω)
          ≤ a + K * ∫⁻ s in Ioc 0 r, ENNReal.ofReal (Z n s ω) ∂timeMeasure
        rw [← ofReal_integral_eq_lintegral_ofReal (hZi n ω r) (ae_of_all _ fun s ↦ hZ0 n s ω)]
        refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.2 (h1 r hr))).trans_eq ?_
        rw [ENNReal.ofReal_add a.coe_nonneg
            (mul_nonneg K.coe_nonneg (integral_nonneg fun s ↦ hZ0 n s ω)),
          ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
      · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact congrArg (fun x ↦ (a : ℝ≥0∞) + K * x)
          (lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable)
  refine lintegral_le_of_ae_eventually_le (F := fun n ω ↦ ENNReal.ofReal (Z n t ω))
    (fun n ↦ ((hZm n).comp measurable_prodMk_left).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun ω ↦ ?_) hmean
  have h1 := (exitTime_tendsto_top hMc ω).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h1.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
  exact (congrArg ENNReal.ofReal (stoppedProcess_eq_of_le (u := Y) (τ := exitTime M (n + 1))
    (LT.lt.le hn)).symm).le

/-! ### Yamada's estimate -/

section Estimate

variable {hB : IsBrownianFamily B ℱ μ} {D β : ℝ≥0 → Ω → ℝ} {γ : J → ℝ≥0 → Ω → ℝ} {K A c : ℝ≥0}

/-- **Yamada's estimate.** Let `dD = β dt + ∑ⱼ γⱼ dBʲ` on `[0, T]` with `D₀ ≤ 0`. At the times at
which `D > 0` let `β ≤ K D` and `∑ⱼ γⱼ² ≤ A D + c`. For a Yamada function with the parameters `b`
and `ε`, whose second derivative is at most `L`,
`E D_t⁺ ≤ b + (K b + (A ε + c L) / 2) T e^{K t}` for `t ≤ T`. -/
theorem HasItoDifferential.lintegral_ofReal_le_of_isYamadaFunction (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hD : HasItoDifferential hB T D β γ)
    (hD0 : ∀ᵐ ω ∂μ, D 0 ω ≤ 0)
    (hβ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → β s ω ≤ K * D s ω)
    (hγ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → ∑ j, γ j s ω ^ 2 ≤ A * D s ω + c)
    {φ : ℝ → ℝ} {b ε L : ℝ≥0} (hφ : IsYamadaFunction φ b ε)
    (hL : ∀ x, |deriv (deriv φ) x| ≤ L) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (D t ω) ∂μ ≤ b + ((K * b + (A * ε + c * L) / 2) * T : ℝ≥0)
      * ENNReal.ofReal (Real.exp (K * t)) := by
  obtain ⟨Z, hZa, hZc, hZe⟩ := hD.exists_version hBc h0
  have hφc : Continuous φ := hφ.contDiff.continuous
  have hY := hD.comp_scalar hBc h0 isOpen_univ hφ.contDiff.contDiffOn
    (ae_of_all _ fun _ _ _ ↦ mem_univ _)
  have hwi : ∀ᵐ ω ∂μ, Integrable (fun s ↦ deriv φ (D s ω) * β s ω
      + (1 / 2) * (deriv (deriv φ) (D s ω) * ∑ j, γ j s ω * γ j s ω)) (timeMeasureT T) := by
    obtain ⟨v, -, hv, he⟩ := hY.drift
    filter_upwards [he] with ω h1
    exact (memLp_one_iff_integrable.1 (hv ω)).congr h1
  obtain ⟨M, hM, hMa, hMc, hM0, -, hMe⟩ := hY.exists_isLocalMartingale h0 hBc
  let C : ℝ≥0 := K * b + (A * ε + c * L) / 2
  have hC : (C : ℝ) = K * b + (A * ε + c * L) / 2 := by simp [C]
  -- the drift of `φ(D)`
  have hdrift : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, deriv φ (D s ω) * β s ω
      + (1 / 2) * (deriv (deriv φ) (D s ω) * ∑ j, γ j s ω * γ j s ω) ≤ K * φ (D s ω) + C := by
    filter_upwards [hβ, hγ] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4
    rcases le_or_gt (D s ω) 0 with h5 | h5
    · rw [hφ.deriv_eq_zero _ h5, hφ.deriv2_eq_zero_of_nonpos h5, zero_mul, zero_mul, mul_zero,
        add_zero]
      exact add_nonneg (mul_nonneg K.coe_nonneg (hφ.nonneg _)) C.coe_nonneg
    obtain ⟨h6, h7⟩ := hφ.deriv_mem (D s ω)
    have h8 := hφ.sub_le (D s ω)
    have h9 := hφ.deriv2_mul_le (D s ω)
    rw [abs_of_pos h5] at h9
    have h10 : deriv φ (D s ω) * β s ω ≤ K * (φ (D s ω) + b) :=
      (mul_le_mul_of_nonneg_left (h3 h5) h6).trans
        ((mul_le_of_le_one_left (mul_nonneg K.coe_nonneg h5.le) h7).trans
          (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg))
    have h11 : deriv (deriv φ) (D s ω) * ∑ j, γ j s ω * γ j s ω ≤ A * ε + c * L := by
      simp only [← sq]
      calc deriv (deriv φ) (D s ω) * ∑ j, γ j s ω ^ 2
          ≤ |deriv (deriv φ) (D s ω)| * (A * D s ω + c) :=
            (mul_le_mul_of_nonneg_right (le_abs_self _)
              (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).trans
                (mul_le_mul_of_nonneg_left (h4 h5) (abs_nonneg _))
        _ = A * (|deriv (deriv φ) (D s ω)| * D s ω) + c * |deriv (deriv φ) (D s ω)| := by ring
        _ ≤ A * ε + c * L := add_le_add (mul_le_mul_of_nonneg_left h9 A.coe_nonneg)
            (mul_le_mul_of_nonneg_left (hL _) c.coe_nonneg)
    rw [hC]
    linarith
  have hφZ : ∀ᵐ ω ∂μ, ∀ t ≤ T, φ (Z t ω)
      ≤ ((C * T : ℝ≥0) : ℝ) + K * ∫ s in Ioc 0 t, φ (Z s ω) ∂timeMeasure + M t ω := by
    filter_upwards [hMe, hdrift, hwi, hZe, hD0] with ω h1 h2 h3 h4 h5 t ht
    have h6 : φ (D t ω) = ∫ s in Ioc 0 t, (deriv φ (D s ω) * β s ω
        + (1 / 2) * (deriv (deriv φ) (D s ω) * ∑ j, γ j s ω * γ j s ω)) ∂timeMeasure + M t ω := by
      have h7 := h1 t
      rwa [min_eq_left ht, hφ.eq_zero _ h5, zero_add] at h7
    have hs : Ioc (0 : ℝ≥0) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
    have hφi : IntegrableOn (fun s ↦ φ (Z s ω)) (Ioc 0 t) timeMeasure :=
      (hφc.comp (hZc ω)).integrableOn_Ioc
    have h7 : ∫ s in Ioc 0 t, (deriv φ (D s ω) * β s ω
        + (1 / 2) * (deriv (deriv φ) (D s ω) * ∑ j, γ j s ω * γ j s ω)) ∂timeMeasure
        ≤ ∫ s in Ioc 0 t, (K * φ (Z s ω) + C) ∂timeMeasure := by
      refine integral_mono_ae (IntegrableOn.mono_set h3 hs)
        ((hφi.const_mul _).add (integrableOn_const (by simp [timeMeasure_Ioc]))) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h2,
        ae_restrict_mem measurableSet_Ioc] with s h8 h9
      rw [h4 s (h9.2.trans ht)]
      exact h8
    have h8 : ∫ s in Ioc 0 t, (K * φ (Z s ω) + C) ∂timeMeasure
        = K * ∫ s in Ioc 0 t, φ (Z s ω) ∂timeMeasure + C * t := by
      rw [integral_add (hφi.const_mul _) (integrableOn_const (by simp [timeMeasure_Ioc])),
        integral_const_mul, setIntegral_const, measureReal_def, timeMeasure_Ioc, NNReal.coe_zero,
        sub_zero, ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul, mul_comm (t : ℝ)]
    have h9 : (C : ℝ) * t ≤ C * T :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) C.coe_nonneg
    rw [h4 t ht, h6, NNReal.coe_mul]
    linarith
  have hg := lintegral_ofReal_le_mul_exp_of_isLocalMartingale (Y := fun t ω ↦ φ (Z t ω))
    (fun t ↦ hφc.comp_stronglyMeasurable (hZa t)) (fun ω ↦ hφc.comp (hZc ω))
    (fun _ _ ↦ hφ.nonneg _) hM hMa hMc hM0 hφZ ht
  calc ∫⁻ ω, ENNReal.ofReal (D t ω) ∂μ
      ≤ ∫⁻ ω, ((b : ℝ≥0∞) + ENNReal.ofReal (φ (Z t ω))) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hZe] with ω h1
        rw [← h1 t ht, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add b.coe_nonneg (hφ.nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hφ.sub_le (Z t ω)])
    _ = b + ∫⁻ ω, ENNReal.ofReal (φ (Z t ω)) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add le_rfl hg

/-- **The estimate survives a small error in the noise.** On a fixed horizon and for fixed constants
`K` and `A` there is, for each `δ > 0`, a `c > 0` with this property. If `dD = β dt + ∑ⱼ γⱼ dBʲ`
with `D₀ ≤ 0`, and `β ≤ K D` and `∑ⱼ γⱼ² ≤ A D + c` at the times at which `D > 0`, then
`E D_t⁺ ≤ δ` for all `t ≤ T`. The number `c` does not depend on the process. -/
theorem HasItoDifferential.exists_forall_lintegral_ofReal_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T K A : ℝ≥0)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ {D β : ℝ≥0 → Ω → ℝ} {γ : J → ℝ≥0 → Ω → ℝ},
      HasItoDifferential hB T D β γ → (∀ᵐ ω ∂μ, D 0 ω ≤ 0) →
      (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → β s ω ≤ K * D s ω) →
      (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → ∑ j, γ j s ω ^ 2 ≤ A * D s ω + c) →
      ∀ t ≤ T, ∫⁻ ω, ENNReal.ofReal (D t ω) ∂μ ≤ δ := by
  let R : ℝ≥0∞ := 1 + ((K + A / 2 + 1 / 2) * T : ℝ≥0) * ENNReal.ofReal (Real.exp (K * T))
  have hR : R ≠ ∞ := by
    simp only [R]
    finiteness
  obtain ⟨η, hη, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hR hδ
  obtain ⟨φ, hφ⟩ := exists_isYamadaFunction (NNReal.coe_pos.2 hη) (NNReal.coe_pos.2 hη)
  obtain ⟨L, hL⟩ := hφ.exists_abs_deriv2_le
  let l : ℝ≥0 := L.toNNReal + 1
  have hl : 0 < l := zero_lt_one.trans_le le_add_self
  have hLl (x : ℝ) : |deriv (deriv φ) x| ≤ l :=
    (hL x).trans ((Real.le_coe_toNNReal L).trans (NNReal.coe_le_coe.2 le_self_add))
  refine ⟨η / l, div_pos hη hl, fun hD hD0 hβ hγ t ht ↦ ?_⟩
  refine (hD.lintegral_ofReal_le_of_isYamadaFunction h0 hBc hD0 hβ hγ hφ hLl ht).trans
    (le_trans ?_ hlt.le)
  have h2 : (K * η + (A * η + η / l * l) / 2) * T = η * ((K + A / 2 + 1 / 2) * T) := by
    rw [div_mul_cancel₀ _ hl.ne']
    ring
  have h3 : ENNReal.ofReal (Real.exp (K * t)) ≤ ENNReal.ofReal (Real.exp (K * T)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) K.coe_nonneg))
  rw [h2]
  refine (add_le_add le_rfl (mul_le_mul_right h3 _)).trans_eq ?_
  simp only [R]
  rw [ENNReal.coe_mul]
  ring

/-- **A process that is pushed back at zero stays at or below zero.** Let `dD = β dt + ∑ⱼ γⱼ dBʲ`
on `[0, T]` with `D₀ ≤ 0`, and at the times at which `D > 0` let `β ≤ K D` and `∑ⱼ γⱼ² ≤ A D`. Then
`D ≤ 0` on `[0, T]`, almost surely. -/
theorem HasItoDifferential.ae_forall_nonpos (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hD : HasItoDifferential hB T D β γ) (hD0 : ∀ᵐ ω ∂μ, D 0 ω ≤ 0)
    (hβ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → β s ω ≤ K * D s ω)
    (hγ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → ∑ j, γ j s ω ^ 2 ≤ A * D s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω ≤ 0 := by
  have h0 : nullsAlg mΩ μ ≤ ItoLocalMartingale.nullAugmentation ℱ μ 0 := le_sup_right
  have hD' := hD.nullAugmentation hBc
  have hmean (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ ω, ENNReal.ofReal (D t ω) ∂μ = 0 := by
    by_contra h1
    obtain ⟨δ, h2, h3⟩ := exists_between (pos_iff_ne_zero.2 h1)
    obtain ⟨c, -, hc⟩ := HasItoDifferential.exists_forall_lintegral_ofReal_le h0
      hB.nullAugmentation hBc T K A h2.ne'
    refine h3.not_ge (hc hD' hD0 hβ (hγ.mono fun ω h ↦ h.mono fun s h4 h5 ↦ ?_) t ht)
    exact (h4 h5).trans (le_add_of_nonneg_right c.coe_nonneg)
  obtain ⟨Z, hZa, hZc, hZe⟩ := hD'.exists_version hBc h0
  have hdense : ∀ᵐ ω ∂μ, ∀ n : ℕ, Z (min (TopologicalSpace.denseSeq ℝ≥0 n) T) ω ≤ 0 := by
    refine ae_all_iff.2 fun n ↦ ?_
    set r := min (TopologicalSpace.denseSeq ℝ≥0 n) T
    have hr : r ≤ T := min_le_right _ _
    have h1 : ∫⁻ ω, ENNReal.ofReal (Z r ω) ∂μ = 0 := (lintegral_congr_ae
      (hZe.mono fun ω h2 ↦ congrArg ENNReal.ofReal (h2 r hr))).trans (hmean r hr)
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z r ω)) μ :=
      ((hZa r).mono (Filtration.le _ r)).measurable.ennreal_ofReal.aemeasurable
    exact ((lintegral_eq_zero_iff' hm).1 h1).mono fun ω h2 ↦ ENNReal.ofReal_eq_zero.1 h2
  filter_upwards [hdense, hZe] with ω h1 h2 t ht
  have h3 : IsClosed {r : ℝ≥0 | Z (min r T) ω ≤ 0} :=
    isClosed_le ((hZc ω).comp (continuous_id.min continuous_const)) continuous_const
  have h4 : t ∈ {r : ℝ≥0 | Z (min r T) ω ≤ 0} := by
    refine h3.closure_subset_iff.2 ?_ (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
    rintro _ ⟨n, rfl⟩
    exact h1 n
  rw [← h2 t ht]
  simpa only [mem_ofPred_eq, min_eq_left ht] using h4

end Estimate

/-! ### Comparison -/

section Comparison

variable {hB : IsBrownianFamily B ℱ μ} {X Y a b : ℝ≥0 → Ω → ℝ} {σ τ : J → ℝ≥0 → Ω → ℝ}
  {K A : ℝ≥0}

/-- **The comparison theorem.** Let `dX = a dt + ∑ⱼ σⱼ dBʲ` and `dY = b dt + ∑ⱼ τⱼ dBʲ` on `[0, T]`
with `X₀ ≤ Y₀`. If at the times at which `Y < X` the drifts satisfy `a - b ≤ K (X - Y)` and the
noise coefficients `∑ⱼ (σⱼ - τⱼ)² ≤ A (X - Y)`, then `X ≤ Y` on `[0, T]`, almost surely. -/
theorem HasItoDifferential.ae_forall_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ)
    (hXY : ∀ᵐ ω ∂μ, X 0 ω ≤ Y 0 ω)
    (hab : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      Y s ω < X s ω → a s ω - b s ω ≤ K * (X s ω - Y s ω))
    (hστ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      Y s ω < X s ω → ∑ j, (σ j s ω - τ j s ω) ^ 2 ≤ A * (X s ω - Y s ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ Y t ω := by
  simpa only [sub_nonpos] using (hX.sub hY hBc).ae_forall_nonpos (K := K) (A := A) hBc
    (by simpa only [sub_nonpos] using hXY) (by simpa only [sub_pos] using hab)
    (by simpa only [sub_pos] using hστ)

/-- **Uniqueness by comparison.** Two Itô processes from one start are equal if at all times their
drifts satisfy `(a - b) (X - Y) ≤ K (X - Y)²` and their noise coefficients
`∑ⱼ (σⱼ - τⱼ)² ≤ A |X - Y|`. -/
theorem HasItoDifferential.ae_forall_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X a σ) (hY : HasItoDifferential hB T Y b τ)
    (hXY : ∀ᵐ ω ∂μ, X 0 ω = Y 0 ω)
    (hab : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      (a s ω - b s ω) * (X s ω - Y s ω) ≤ K * (X s ω - Y s ω) ^ 2)
    (hστ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      ∑ j, (σ j s ω - τ j s ω) ^ 2 ≤ A * |X s ω - Y s ω|) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  have h1 := hX.ae_forall_le (K := K) (A := A) hBc hY (hXY.mono fun _ h ↦ h.le)
    (by
      filter_upwards [hab] with ω h
      filter_upwards [h] with s h2 h3
      exact le_of_mul_le_mul_right (h2.trans_eq (by ring)) (sub_pos.2 h3))
    (by
      filter_upwards [hστ] with ω h
      filter_upwards [h] with s h2 h3
      rwa [abs_of_pos (sub_pos.2 h3)] at h2)
  have h2 := hY.ae_forall_le (K := K) (A := A) hBc hX (hXY.mono fun _ h ↦ h.ge)
    (by
      filter_upwards [hab] with ω h
      filter_upwards [h] with s h2 h3
      have h4 : (b s ω - a s ω) * (Y s ω - X s ω) ≤ K * (Y s ω - X s ω) * (Y s ω - X s ω) := by
        linarith
      exact le_of_mul_le_mul_right h4 (sub_pos.2 h3))
    (by
      filter_upwards [hστ] with ω h
      filter_upwards [h] with s h2 h3
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h3)] at h2
      exact (Finset.sum_congr rfl fun j _ ↦ sub_sq_comm _ _).trans_le h2)
  filter_upwards [h1, h2] with ω h3 h4 t ht using (h3 t ht).antisymm (h4 t ht)

end Comparison

end MathFinLib
