/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.ItoExpectation
public import MathFinLib.Probability.Brownian.SDE.LipschitzMarkov
public import MathFinLib.Probability.Brownian.SDE.LpEstimate

/-!
# Means of functions of a solution, without a bound on the path

Let `X` solve `dX = b(t, X) dt + σ(t, X) dB` from a point, for a finite Brownian family and
coefficients that are Lipschitz in the state on `[0, T]`. The path is not bounded, but it is at most
one random variable with moments of every order. So a function of the solution has a mean if it is
continuous and of polynomial growth, and Itô's formula can be taken in the mean if the function has
bounded continuous derivatives of the orders one and two:

`E f(X_t) = f(x) + E ∫₀ᵗ (½ tr(σσᵀ f'') + b · f')(s, X_s) ds`.

`MathFinLib.Probability.Brownian.Ito.Filtered.BoundedDynkin` has this formula for coefficients that
may depend on the whole past, are bounded, and give a path in a compact set; there `f` needs no
bound. `MathFinLib.Probability.Brownian.SDE.ItoExpectation` has the general form, in which the two
bounds are hypotheses (`FilteredIto.HasItoDifferential.setIntegral_eq`), and the case of bounded
coefficients (`FilteredIto.HasItoDifferential.integral_comp_eq`). Here the coefficients grow at most
linearly, and the times are not random.

## Main results

* `FilteredIto.IsSDESolution.exists_norm_le_integral_pow_le`: one random variable that bounds the
  path of a solution from a point, with its moments.
* `FilteredIto.IsSDESolution.integral_comp_eq`: Itô's formula in the mean.
* `integrable_transitionKernel`: continuous functions of polynomial growth are integrable for the
  transition law.
* `integral_integral_transitionKernel`: the Chapman–Kolmogorov equation for their means.
* `abs_itoDriftND_zero_le`: the generator grows at most quadratically, at a function with bounded
  derivatives.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Problem 5.3.15

## Tags

stochastic differential equation, moments, polynomial growth, Itô formula, Dynkin formula,
transition kernel, Chapman–Kolmogorov equation, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The generator of a diffusion at a function whose partial derivatives of the orders one and two
are at most `C`, at a point where the coefficients are at most `K m`, `m ≥ 1`: at most a constant
times `C m²`. -/
theorem abs_itoDriftND_zero_le {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    {p : ℝ × (ι → ℝ)} {a : ι → ℝ} {s : ι → J → ℝ} {C K m : ℝ} (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hx : ∀ i, |f_x i p| ≤ C) (hxx : ∀ i k, |f_xx i k p| ≤ C) (ha : ‖a‖ ≤ K * m)
    (hs : ‖s‖ ≤ K * m) :
    |itoDriftND 0 f_x f_xx p a s| ≤ C * (Fintype.card ι * K
      + Fintype.card ι * (Fintype.card ι * (Fintype.card J * K ^ 2))) * m ^ 2 := by
  have hm0 : 0 < m := one_pos.trans_le hm
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg a).trans ha) hm0
  have h0 (f : ι → ℝ) (c : ℝ) (hf : ∀ i, |f i| ≤ c) :
      |∑ i, f i| ≤ Fintype.card ι * c :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hf i).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul]))
  have hs' (i : ι) (j : J) : |s i j| ≤ K * m :=
    ((norm_le_pi_norm (s i) j).trans (norm_le_pi_norm s i)).trans hs
  have h1 : |∑ i, f_x i p * a i| ≤ Fintype.card ι * (C * (K * m)) := by
    refine h0 _ _ fun i ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hx i) ((norm_le_pi_norm a i).trans ha) (abs_nonneg _) hC
  have h2 : |∑ i, ∑ k, f_xx i k p * ∑ j, s i j * s k j|
      ≤ Fintype.card ι * (Fintype.card ι * (C * (Fintype.card J * (K * m * (K * m))))) := by
    refine h0 _ _ fun i ↦ h0 _ _ fun k ↦ ?_
    rw [abs_mul]
    refine mul_le_mul (hxx i k) ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K * m * (K * m)) fun j _ ↦ ?_).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul]))) (abs_nonneg _) hC
    rw [abs_mul]
    exact mul_le_mul (hs' i j) (hs' k j) (abs_nonneg _) (by positivity)
  have h3 : Fintype.card ι * (C * (K * m)) ≤ Fintype.card ι * (C * (K * m ^ 2)) := by
    gcongr
    exact le_self_pow₀ hm two_ne_zero
  have h4 : 0 ≤ Fintype.card ι * (Fintype.card ι * (C * (Fintype.card J * (K * m * (K * m))))) := by
    positivity
  rw [itoDriftND, Pi.zero_apply, zero_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

variable {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T K : ℝ≥0}

section Path

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {X : ℝ≥0 → Ω → ι → ℝ}

/-- **A random bound for the path of a solution** on `[0, T]`, with moments of every order. The
moments of the orders `m ≥ 2` have a bound that depends only on the start, the horizon and the
constant `K` of the coefficients. The paths of the Brownian motions are continuous (`hBc`). -/
theorem FilteredIto.IsSDESolution.exists_norm_le_integral_pow_le
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hK : LipschitzCoeff b σ T K) {x : ι → ℝ}
    (hX : IsSDESolution hB b σ T (fun _ ↦ x) X) :
    ∃ R : Ω → ℝ, (∀ ω, 0 ≤ R ω) ∧ (∀ᵐ ω ∂μ, ∀ t ≤ T, ‖X t ω‖ ≤ R ω) ∧
      (∀ m : ℕ, Integrable (fun ω ↦ (R ω + 1) ^ m) μ) ∧ ∀ m : ℕ, 2 ≤ m → ∫ ω, (R ω + 1) ^ m ∂μ
        ≤ 2 ^ (m - 1) * (lpConst ι J T K m * (‖x‖ ^ m + K ^ m * T) + 1) := by
  set S : Ω → ℝ≥0∞ := fun ω ↦ runningSup (fun t ↦ X t ω) T
  have hS : Measurable S := measurable_runningSup (fun s ↦ (hX.adapted s).mono (ℱ.le s))
    hX.continuous measurable_const measurable_id
  let M (m : ℕ) : ℝ≥0 := lpConst ι J T K m * (‖x‖₊ ^ m + K ^ m * T)
  have hM {m : ℕ} (hm : 2 ≤ m) : ∫⁻ ω, S ω ^ m ∂μ ≤ M m := by
    have h1 := hX.lintegral_runningSup_rpow_le hBc (p := m) (by exact_mod_cast hm) hK
    simp only [ENNReal.rpow_natCast, lintegral_const, measure_univ, mul_one] at h1
    exact h1.trans_eq (by simp only [M, eNorm_eq_nnNorm]; push_cast; rfl)
  have hfin : ∀ᵐ ω ∂μ, S ω ≠ ∞ := (ae_lt_top (hS.pow_const 2)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (hM le_rfl))).mono fun ω hω h ↦ by simp [h] at hω
  have h2 {m : ℕ} (hm : 2 ≤ m) :
      ∫⁻ ω, (S ω + 1) ^ m ∂μ ≤ ((2 ^ (m - 1) * (M m + 1) : ℝ≥0) : ℝ≥0∞) := by
    calc ∫⁻ ω, (S ω + 1) ^ m ∂μ ≤ ∫⁻ ω, 2 ^ (m - 1) * (S ω ^ m + 1) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (S ω) 1 (p := m)
            (by exact_mod_cast one_le_two.trans hm)
          rw [← Nat.cast_pred (by lia : 0 < m)] at h
          simpa only [ENNReal.rpow_natCast, one_pow] using h
      _ = 2 ^ (m - 1) * (∫⁻ ω, S ω ^ m ∂μ + 1) := by
          rw [lintegral_const_mul _ ((hS.pow_const m).add_const 1),
            lintegral_add_right _ measurable_const]
          simp
      _ ≤ 2 ^ (m - 1) * (M m + 1) := by gcongr; exact hM hm
      _ = _ := by push_cast; rfl
  have h3 (m : ℕ) : ∀ᵐ ω ∂μ, ENNReal.ofReal (((S ω).toReal + 1) ^ m) = (S ω + 1) ^ m :=
    hfin.mono fun ω hω ↦ by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
        ENNReal.ofReal_toReal hω, ENNReal.ofReal_one]
  have hm (m : ℕ) : Measurable fun ω ↦ ((S ω).toReal + 1) ^ m :=
    (hS.ennreal_toReal.add_const 1).pow_const m
  have h4 {m : ℕ} (h : 2 ≤ m) : Integrable (fun ω ↦ ((S ω).toReal + 1) ^ m) μ := by
    refine ⟨(hm m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ by positivity), lintegral_congr_ae (h3 m)]
    exact (h2 h).trans_lt ENNReal.coe_lt_top
  refine ⟨fun ω ↦ (S ω).toReal, fun _ ↦ ENNReal.toReal_nonneg, hfin.mono fun ω hω t ht ↦ ?_,
    fun m ↦ ?_, fun m h ↦ ?_⟩
  · rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hω (enorm_le_runningSup (fun t ↦ X t ω) ht)
  · refine (h4 (m := m + 2) (by lia)).mono' (hm m).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by linarith [ENNReal.toReal_nonneg (a := S ω)]) (by lia)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by positivity)
      (hm m).aestronglyMeasurable, lintegral_congr_ae (h3 m)]
    refine (ENNReal.toReal_mono ENNReal.coe_ne_top (h2 h)).trans_eq ?_
    rw [ENNReal.coe_toReal]
    simp [M]

/-- **Itô's formula in the mean.** Let `X` solve the equation with Lipschitz coefficients from the
point `x`, for Brownian motions with continuous paths (`hBc`), and let `f` have continuous partial
derivatives of the orders one and two that are bounded. Then the integral in time of the generator
along the path is integrable, and `E f(X t) = f x + E ∫₀ᵗ (½ tr(σσᵀ f'') + b · f')(s, X s) ds`. -/
theorem FilteredIto.IsSDESolution.integral_comp_eq [DecidableEq ι]
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hK : LipschitzCoeff b σ T K) {x : ι → ℝ}
    (hX : IsSDESolution hB b σ T (fun _ ↦ x) X) {f : (ι → ℝ) → ℝ} {f_x : ι → (ι → ℝ) → ℝ}
    {f_xx : ι → ι → (ι → ℝ) → ℝ} (hx : ∀ i z, HasLineDerivAt ℝ f (f_x i z) z (Pi.single i 1))
    (hxx : ∀ i k z, HasLineDerivAt ℝ (f_x i) (f_xx i k z) z (Pi.single k 1))
    (hxc : ∀ i, Continuous (f_x i)) (hxxc : ∀ i k, Continuous (f_xx i k)) {C : ℝ≥0}
    (hxC : ∀ i z, |f_x i z| ≤ C) (hxxC : ∀ i k z, |f_xx i k z| ≤ C) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ ∫ s in Ioc 0 t, itoDriftND 0 (fun i p ↦ f_x i p.2)
        (fun i k p ↦ f_xx i k p.2) ((s : ℝ), X s ω) (b s (X s ω)) (σ s (X s ω)) ∂timeMeasure) μ ∧
      ∫ ω, f (X t ω) ∂μ = f x + ∫ ω, ∫ s in Ioc 0 t, itoDriftND 0 (fun i p ↦ f_x i p.2)
        (fun i k p ↦ f_xx i k p.2) ((s : ℝ), X s ω) (b s (X s ω)) (σ s (X s ω))
          ∂timeMeasure ∂μ := by
  have hfL := lipschitzWith_of_hasLineDerivAt hx hxc hxC
  have hf : HasC12On (fun p : ℝ × (ι → ℝ) ↦ f p.2) 0 (fun i p ↦ f_x i p.2)
      (fun i k p ↦ f_xx i k p.2) univ :=
    { time := fun p _ ↦ by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (f p.2)
      space := fun i p _ ↦ hx i p.2
      space_space := fun i k p _ ↦ hxx i k p.2
      continuousOn := (hfL.continuous.comp continuous_snd).continuousOn
      continuousOn_time := continuousOn_const
      continuousOn_space := fun i ↦ ((hxc i).comp continuous_snd).continuousOn
      continuousOn_space_space := fun i k ↦ ((hxxc i k).comp continuous_snd).continuousOn }
  have hI := HasItoDifferential.comp_time_of_isOpen hBc
    (le_sup_right : nullsAlg mΩ μ ≤ ItoLocalMartingale.nullAugmentation ℱ μ 0)
    (fun i ↦ (hX.hasItoDifferential hBc hK.measurable_drift i).nullAugmentation hBc)
    isOpen_univ hf (ae_of_all _ fun _ _ _ ↦ mem_univ _)
  obtain ⟨R, hR0, hR, hRi, -⟩ := hX.exists_norm_le_integral_pow_le hBc hK
  have hfin (c : ℝ) : ∫⁻ ω, ENNReal.ofReal (c * (R ω + 1) ^ 2) ∂μ ≠ ∞ :=
    ((hRi 2).const_mul c).lintegral_lt_top.ne
  let M : ℝ := Fintype.card ι * K
    + Fintype.card ι * (Fintype.card ι * (Fintype.card J * (K : ℝ) ^ 2))
  have h1 := hI.setIntegral_eq (hB := hB) hBc
    (fun s ↦ (hfL.continuous.measurable.comp ((hX.adapted s).mono (ℱ.le s)).measurable
      ).aestronglyMeasurable)
    (ne_top_of_le_ne_top (hfin (|f 0| + Fintype.card ι * C)) (lintegral_mono_ae ?_))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (hfin (C * M)) (ENNReal.coe_ne_top (r := T)))
      ((lintegral_mono_ae ?_).trans_eq (lintegral_mul_const' _ _ ENNReal.coe_ne_top)))
    (zero_le : 0 ≤ t) ht MeasurableSet.univ
  · refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    simp only [setIntegral_univ] at h2
    refine h2.trans (congrArg (· + _) ?_)
    rw [integral_congr_ae ((hX.zero_ae hBc).mono fun ω hω ↦ ?_), integral_const, probReal_univ,
      one_smul]
    exact congrArg f hω
  · filter_upwards [hR] with ω hω
    refine runningSup_le fun s hs ↦ ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_le_mul_norm_add_one_of_lipschitzWith hfL _).trans ?_)
    rw [Real.norm_eq_abs (f 0)]
    push_cast
    have h3 := hR0 ω
    gcongr
    exact (add_le_add_left (hω s hs) 1).trans (le_self_pow₀ (by linarith) two_ne_zero)
  · filter_upwards [hR] with ω hω
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans_eq (by rw [setLIntegral_const,
      timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal])
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : ‖X s ω‖ + 1 ≤ R ω + 1 := by linarith [hω s hs.2]
    exact abs_itoDriftND_zero_le C.2 (by linarith [hR0 ω]) (fun i ↦ hxC i _)
      (fun i k ↦ hxxC i k _) ((hK.norm_drift_le hs.2 _).trans (by gcongr))
        ((hK.norm_diffusion_le hs.2 _).trans (by gcongr))

end Path

/-- A continuous function of polynomial growth is integrable for the transition law of an equation
with Lipschitz coefficients. -/
theorem integrable_transitionKernel (hc : IsLipschitzCoeff b σ) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) {A : ℝ} {m : ℕ} (hA : ∀ z, |f z| ≤ A * (‖z‖ + 1) ^ m) (s t : ℝ≥0)
    (x : ι → ℝ) : Integrable f (transitionKernel hc s t x) := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, Y, hBc, hY⟩ := (hc.shift s).exists_solvesSDE_from
  obtain ⟨hX, hx⟩ := hY x
  obtain ⟨K, hK⟩ := hc.shift s (t - s)
  obtain ⟨R, -, hR, hRi, -⟩ := ((hX (t - s)).congr_start hx).exists_norm_le_integral_pow_le hBc hK
  have hm : Measurable fun ω ↦ Y x ω (t - s) :=
    (ContinuousMap.measurable_eval _).comp hX.measurable
  rw [← hX.map_eq_transitionKernel hc hBc hx,
    integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable]
  refine ((hRi m).const_mul A).mono' (hf.measurable.comp hm).aestronglyMeasurable ?_
  filter_upwards [hR] with ω hω
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  refine (hA _).trans ?_
  gcongr
  exact hω _ le_rfl

/-- **The Chapman–Kolmogorov equation for means.** For `s ≤ t ≤ T` and a continuous `g` of
polynomial growth, the mean of `g` at the time `T` from `(s, x)` is the mean, over the state `y` at
the time `t`, of the mean of `g` at the time `T` from `(t, y)`. -/
theorem integral_integral_transitionKernel (hc : IsLipschitzCoeff b σ) {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) {A : ℝ} {m : ℕ} (hA : ∀ z, |g z| ≤ A * (‖z‖ + 1) ^ m) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) (x : ι → ℝ) :
    ∫ y, ∫ z, g z ∂transitionKernel hc t T y ∂transitionKernel hc s t x
      = ∫ z, g z ∂transitionKernel hc s T x := by
  rw [← transitionKernel_comp hc hst ht, Kernel.integral_comp]
  rw [transitionKernel_comp hc hst ht]
  exact integrable_transitionKernel hc hg hA s T x

end MathFinLib
