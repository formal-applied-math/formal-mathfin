/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.RunningSup
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.SDE.HJBVerificationDiscounted
public import MathFinLib.Probability.Brownian.SDE.LinearEquation
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormula

/-!
# The perpetual stream that pays a power of a geometric Brownian motion

The stream pays `X_t ^ p` per unit of time for ever, where
`X_t = x exp((m - σ²/2) t + σ B_t)` is a geometric Brownian motion, and is discounted at the rate
`δ`. The mean of `X_t ^ p` grows at the rate `κ = p m + p (p - 1) σ² / 2`, and for `δ > κ` the
expected discounted value of the stream is `x ^ p / (δ - κ)`. For `p = 1` this is the Gordon growth
formula `x / (δ - m)`. The exponent `p` and the rate `δ` may have any sign.

The value `v x = x ^ p / (δ - κ)` solves the stationary equation of the problem without a choice to
make, and the verification theorem on the infinite horizon gives the result. `v` is not bounded, so
its transversality comes from the moment bounds: `E[X_T ^ p] = x ^ p exp(κ T)`, and Doob's
inequality for the exponential martingale bounds the path up to `T`.

## Main results

* `integral_discounted_rpow_geometricBrownian`: the value of the stream.

## References

* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapter 3

## Tags

perpetuity, Gordon growth model, geometric Brownian motion, verification theorem, transversality
condition, MSC 91G80, MSC 49L20, JEL G12
-/

@[expose] public section

noncomputable section
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.StochasticControl
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The problem without a choice whose state is a geometric Brownian motion with drift `m` and
volatility `σ` on the positive half line and whose reward per unit of time is its `p`-th power. -/
private def powerProblem (m σ p : ℝ) : ControlProblem Unit Unit Unit where
  drift _ _ y _ := m * y ()
  noise _ _ _ y _ := σ * y ()
  running _ y _ := |y ()| ^ p
  payoff _ _ := 0
  domain := {y | 0 < y ()}
  states := {y | 0 < y ()}
  horizon := 0
  isOpen_domain := isOpen_lt continuous_const (continuous_apply ())
  domain_subset := subset_rfl
  measurable_drift _ := by fun_prop
  measurable_noise _ _ := by fun_prop
  measurable_running := (measurable_norm.comp
    ((measurable_pi_apply ()).comp (measurable_fst.comp measurable_snd))).pow_const p
  measurable_payoff := measurable_const

/-- The geometric Brownian motion from `x`. -/
private def powerPath (m σ x : ℝ) (B : ℝ≥0 → Ω → ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x * Real.exp ((m - σ ^ 2 / 2) * t + σ * (B t ω - B 0 ω))

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {m σ p x δ : ℝ}

omit mΩ in
private theorem powerPath_pos (hx : 0 < x) (i : Unit) (t : ℝ≥0) (ω : Ω) :
    0 < powerPath m σ x B i t ω :=
  mul_pos hx (Real.exp_pos _)

omit [IsProbabilityMeasure μ] in
private theorem stronglyAdapted_powerPath (hB : IsFilteredPreBrownian B ℱ μ) (i : Unit) :
    StronglyAdapted ℱ (powerPath m σ x B i) := fun t ↦
  (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.add
    (((hB.stronglyAdapted t).sub
      ((hB.stronglyAdapted 0).mono (ℱ.mono zero_le))).const_mul σ))).const_mul x

omit mΩ in
private theorem continuous_powerPath (hBc : ∀ ω, Continuous fun t ↦ B t ω) (i : Unit) (ω : Ω) :
    Continuous fun t ↦ powerPath m σ x B i t ω := by
  have := hBc ω
  unfold powerPath
  fun_prop

/-- The geometric Brownian motion is the state of the problem. -/
private theorem isPerpetualControl_powerPath (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x) :
    (powerProblem m σ p).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) (fun _ _ ↦ ())
      (powerPath m σ x B) := by
  refine .of_hasItoDifferential measurable_const (stronglyAdapted_powerPath hB)
    (continuous_powerPath hBc) (fun _ ω ↦ by simp [powerPath])
    (ae_of_all _ fun ω T ↦ powerPath_pos hx _ _ ω) (ae_of_all _ fun ω T ↦ ?_) fun T _ ↦ ?_
  · have hc : Continuous fun s ↦ |powerPath m σ x B () s ω| ^ p :=
      (continuous_powerPath hBc () ω).abs.rpow_const fun s ↦
        Or.inl (abs_pos.2 (powerPath_pos hx () s ω).ne').ne'
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · have hξ : Measurable[ℱ 0] fun ω ↦ x * Real.exp (-(σ * B 0 ω)) :=
      (((hB.stronglyAdapted 0).measurable.const_mul σ).neg.exp).const_mul x
    have h := isScalarSDESolution_geometric (.singleton hB) (fun _ ↦ hBc) hξ m
      (fun _ : Unit ↦ σ) T
    have hX : powerPath m σ x B () = fun t ω ↦ x * Real.exp (-(σ * B 0 ω))
        * Real.exp ((m - 1 / 2 * ∑ _j : Unit, σ ^ 2) * t + ∑ _j : Unit, σ * B t ω) := by
      funext t ω
      simp only [powerPath, Finset.univ_unique, Finset.sum_singleton]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have h' : IsScalarSDESolution (.singleton hB) (fun _ z ↦ m * z) (fun _ z (_ : Unit) ↦ σ * z) T
        (fun ω ↦ x * Real.exp (-(σ * B 0 ω))) (powerPath m σ x B ()) := by
      rw [hX]
      exact h
    have hc : IsPathIntegrableCoeff (fun _ (z : Unit → ℝ) (_ : Unit) ↦ m * z ())
        fun _ z _ (_ : Unit) ↦ σ * z () :=
      .of_continuous (by simp only [Function.uncurry_def]; fun_prop)
        (by simp only [Function.uncurry_def]; fun_prop)
    exact ((isScalarSDESolution_iff_hasItoDifferential (b := fun _ z ↦ m * z)
      (σ := fun _ z (_ : Unit) ↦ σ * z) (fun _ ↦ hBc) (hc T)).1 h').2.2.2

/-- `x ^ p / (δ - κ)` solves the stationary equation. -/
private theorem isStationarySupersolution_power (hκ : p * m + p * (p - 1) * σ ^ 2 / 2 < δ) :
    (powerProblem m σ p).IsStationarySupersolution δ
        (fun y ↦ y () ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2))) ∧
      ∀ t : ℝ≥0, ∀ y : Unit → ℝ, 0 < y () → ∀ a,
        (powerProblem m σ p).hamiltonian
          (fun i q ↦ pd (fun y ↦ y () ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2))) i q.2)
          (fun i k q ↦ pd2 (fun y ↦ y () ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2))) k i q.2)
          t y a
          = δ * (y () ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = δ - (p * m + p * (p - 1) * σ ^ 2 / 2) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (sub_pos.2 hκ).ne'
  rw [← hc]
  have hham : ∀ t : ℝ≥0, ∀ y : Unit → ℝ, 0 < y () → ∀ a,
      (powerProblem m σ p).hamiltonian (fun i q ↦ pd (fun y ↦ y () ^ p / c) i q.2)
        (fun i k q ↦ pd2 (fun y ↦ y () ^ p / c) k i q.2) t y a = δ * (y () ^ p / c) := by
    intro t y hy a
    have h1 (z : ℝ) (hz : 0 < z) : HasDerivAt (fun z ↦ z ^ p / c) (p * z ^ (p - 1) / c) z :=
      (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).div_const c
    have h2 : deriv (fun z ↦ z ^ p / c) =ᶠ[𝓝 (y ())] fun z ↦ p * z ^ (p - 1) / c :=
      (eventually_gt_nhds hy).mono fun z hz ↦ (h1 z hz).deriv
    have h3 : deriv (deriv fun z ↦ z ^ p / c) (y ())
        = p * ((p - 1) * y () ^ (p - 1 - 1)) / c := by
      rw [h2.deriv_eq]
      exact (((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul p).div_const c).deriv
    have e0 : y () ^ p = y () ^ (p - 1) * y () := by
      rw [Real.rpow_sub_one hy.ne', div_mul_cancel₀ _ hy.ne']
    have e1 : y () ^ (p - 1) = y () ^ (p - 1 - 1) * y () := by
      rw [Real.rpow_sub_one hy.ne' (p - 1), div_mul_cancel₀ _ hy.ne']
    simp only [ControlProblem.hamiltonian, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    rw [pd_unit (fun z ↦ z ^ p / c) y, pd2_unit (fun z ↦ z ^ p / c) y, (h1 _ hy).deriv, h3]
    simp only [powerProblem, abs_of_pos hy]
    rw [e0, e1]
    field_simp
    rw [hc]
    ring
  have hreg : ContDiffOn ℝ 2 (fun y : Unit → ℝ ↦ y () ^ p / c) {y | 0 < y ()} :=
    ((by fun_prop : ContDiffOn ℝ 2 (fun y : Unit → ℝ ↦ y ()) {y | 0 < y ()}).rpow_const_of_ne
      fun y hy ↦ ne_of_gt hy).div_const c
  exact ⟨⟨hreg, hreg.continuousOn, fun t y hy a ↦ (hham t y hy a).le,
    fun _ y hy hy' ↦ absurd hy hy'⟩, hham⟩

/-- The moment bounds of the value along the geometric Brownian motion: it is below an integrable
variable up to each time, and its mean grows at the rate `κ`. -/
private theorem moment_bounds (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x)
    (hκ : p * m + p * (p - 1) * σ ^ 2 / 2 < δ) :
    (∀ T : ℝ≥0, ∃ M : Ω → ℝ, Integrable M μ ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T,
      powerPath m σ x B () t ω ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2)) ≤ M ω) ∧
    ∀ T : ℝ≥0, ∫⁻ ω, ENNReal.ofReal
        (powerPath m σ x B () T ω ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2))) ∂μ
      ≤ ENNReal.ofReal (x ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2))
        * Real.exp ((p * m + p * (p - 1) * σ ^ 2 / 2) * T)) := by
  obtain ⟨κ, hκ'⟩ : ∃ κ, κ = p * m + p * (p - 1) * σ ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = p * σ := ⟨_, rfl⟩
  rw [← hκ'] at hκ ⊢
  have hc : 0 < δ - κ := sub_pos.2 hκ
  have h0 : ∀ᵐ ω ∂μ, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hXp (ω : Ω) (h0 : B 0 ω = 0) (t : ℝ≥0) : powerPath m σ x B () t ω ^ p
      = x ^ p * Real.exp (κ * t) * Real.exp (a * B t ω - a ^ 2 * (t : ℝ) / 2) := by
    simp only [powerPath, h0, sub_zero]
    rw [Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hκ', ha]
    ring
  have := hB
  have hM : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (a * B t ω - a ^ 2 * (t : ℝ) / 2)) ℱ μ :=
    IsFilteredPreBrownian.waldExponential_isMartingale (X := B) (𝓕 := ℱ) (P := μ) a
  have hEc (ω : Ω) : Continuous fun t : ℝ≥0 ↦ Real.exp (a * B t ω - a ^ 2 * (t : ℝ) / 2) := by
    have := hBc ω
    fun_prop
  refine ⟨fun T ↦ ?_, fun T ↦ ?_⟩
  · have h2 : Integrable (fun ω ↦ Real.exp (a * B T ω - a ^ 2 * (T : ℝ) / 2) ^ 2) μ := by
      refine (((hB.hasLaw_eval T).integrable_fun_comp
        (integrable_exp_mul_gaussianReal (2 * a))).mul_const
          (Real.exp (-(a ^ 2 * (T : ℝ))))).congr (ae_of_all _ fun ω ↦ ?_)
      simp only []
      rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hmem : MemLp (fun ω ↦ Real.exp (a * B T ω - a ^ 2 * (T : ℝ) / 2)) 2 μ :=
      (memLp_two_iff_integrable_sq (hM.integrable T).aestronglyMeasurable).2 h2
    have hfin : ∫⁻ ω, runningSup
        (fun s : ℝ≥0 ↦ Real.exp (a * B s ω - a ^ 2 * (s : ℝ) / 2)) T ^ 2 ∂μ ≠ ∞ := by
      have h3 := hM.lintegral_iSup_le_enorm_rpow_le T (fun ω ↦ (hEc ω).isRightContinuous)
        one_lt_two
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
        (le_trans (le_of_eq ?_) h3)
      · have h4 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
          hmem.eLpNorm_lt_top
        rw [ENNReal.toReal_ofNat] at h4
        exact h4.ne
      · refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.rpow_two]
        rfl
    obtain ⟨hS, hSb⟩ := memLp_two_toReal_runningSup
      (X := fun (s : ℝ≥0) ω ↦ Real.exp (a * B s ω - a ^ 2 * (s : ℝ) / 2))
      (fun s ↦ (hM.integrable s).aestronglyMeasurable) hEc hfin
    refine ⟨fun ω ↦ x ^ p * Real.exp (|κ| * T) / (δ - κ) * (runningSup
      (fun s : ℝ≥0 ↦ Real.exp (a * B s ω - a ^ 2 * (s : ℝ) / 2)) T).toReal,
      (hS.integrable one_le_two).const_mul _, ?_⟩
    filter_upwards [hSb, h0] with ω h1 h0 t ht
    have h2 := (le_abs_self _).trans (h1 t ht)
    have h3 : Real.exp (κ * t) ≤ Real.exp (|κ| * T) :=
      Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self κ) t.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg κ)))
    have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
    rw [hXp ω h0 t, div_mul_eq_mul_div]
    gcongr
  · have h1 : ∀ᵐ ω ∂μ, ENNReal.ofReal (powerPath m σ x B () T ω ^ p / (δ - κ))
        = ENNReal.ofReal (x ^ p / (δ - κ) * Real.exp (κ * T)
          * Real.exp (a * B T ω - a ^ 2 * (T : ℝ) / 2)) := by
      filter_upwards [h0] with ω h0
      rw [hXp ω h0 T]
      congr 1
      ring
    have hE1 : ∫ ω, Real.exp (a * B T ω - a ^ 2 * (T : ℝ) / 2) ∂μ = 1 := by
      have h3 : ∫ ω, Real.exp (a * B T ω) ∂μ = Real.exp (a ^ 2 * (T : ℝ) / 2) :=
        ((hB.hasLaw_eval T).integral_comp (f := fun z ↦ Real.exp (a * z)) (by fun_prop)).trans
          (integral_exp_mul_gaussianReal_zero a T)
      simp only [sub_eq_add_neg, Real.exp_add]
      rw [integral_mul_const, h3, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
    rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal
      ((hM.integrable T).const_mul _) (ae_of_all _ fun ω ↦ by positivity), integral_const_mul, hE1,
      mul_one]

/-- **The perpetual stream of a power of a geometric Brownian motion.** Let
`X_t = x exp((m - σ²/2) t + σ (B_t - B_0))` with `x > 0`, and let the discount rate `δ` exceed
`κ = p m + p (p - 1) σ² / 2`, the growth rate of `E[X_t ^ p]`. Then `e^{-δt} X_t ^ p` is integrable
in time and outcome, and its expected integral over all times is `x ^ p / (δ - κ)`. -/
theorem integral_discounted_rpow_geometricBrownian (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x)
    (hκ : p * m + p * (p - 1) * σ ^ 2 / 2 < δ) :
    Integrable (fun q : ℝ≥0 × Ω ↦ Real.exp (-(δ * q.1))
        * (x * Real.exp ((m - σ ^ 2 / 2) * q.1 + σ * (B q.1 q.2 - B 0 q.2))) ^ p)
        ((timeMeasure.restrict (Ioi 0)).prod μ) ∧
      ∫ ω, (∫ t in Ioi 0, Real.exp (-(δ * t))
          * (x * Real.exp ((m - σ ^ 2 / 2) * t + σ * (B t ω - B 0 ω))) ^ p ∂timeMeasure) ∂μ
        = x ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2)) := by
  have h := isPerpetualControl_powerPath (m := m) (σ := σ) (p := p) hB hBc hx
  obtain ⟨hv, hham⟩ := isStationarySupersolution_power hκ
  obtain ⟨hsup, hmom⟩ := moment_bounds hB hBc hx hκ
  have hc : 0 < δ - (p * m + p * (p - 1) * σ ^ 2 / 2) := sub_pos.2 hκ
  have hpos (t : ℝ≥0) (ω : Ω) : 0 < powerPath m σ x B () t ω := powerPath_pos hx () t ω
  have htop (ω : Ω) : ((powerProblem m σ p).discount δ).lifetime (powerPath m σ x B) ω = ⊤ :=
    hittingAfter_eq_top_iff.2 fun t _ h ↦ h (hpos t ω)
  have hv0 (y : Unit → ℝ) (hy : 0 < y ()) :
      0 ≤ y () ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2)) :=
    div_nonneg (Real.rpow_nonneg hy.le p) hc.le
  have hT := h.isTransversal_discount_of_moment (δ := δ) hx hv.continuousOn
    (φ := fun y ↦ y () ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2)))
    (fun y hy ↦ (abs_of_nonneg (hv0 y hy)).le)
    (fun T ↦ (hsup T).imp fun M hM ↦ ⟨hM.1, hM.2.mono fun ω hω t ht _ ↦ hω t ht⟩) hmom hκ
  have hJ : ((powerProblem m σ p).discount δ).expectedReward μ 0 (fun _ _ ↦ ())
      (powerPath m σ x B) ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (ControlProblem.expectedReward_nonneg
      (fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
      fun _ _ ↦ by simp [ControlProblem.discount, powerProblem])
  have val := h.expectedReward_discount_eq (δ := δ) (fun _ ↦ hBc) hx hv.contDiffOn hv.continuousOn
    (ae_of_all _ fun q ↦ hham q.1 _ (hpos q.1 q.2) ())
    (ae_of_all _ fun ω τ hτ ↦ absurd ((htop ω).symm.trans hτ) WithTop.top_ne_coe) hT.1 hT.2 hJ
  set g : ℝ≥0 × Ω → ℝ := (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)).indicator
    (fun q ↦ Real.exp (-(δ * q.1)) * powerPath m σ x B () q.1 q.2 ^ p) with hg
  have hR : ((powerProblem m σ p).discount δ).runningReward 0 (fun _ _ ↦ ()) (powerPath m σ x B)
      = g := by
    have ha : ((powerProblem m σ p).discount δ).activeSet 0 (powerPath m σ x B)
        = Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω) := by
      ext q
      simp only [ControlProblem.activeSet, htop, mem_ofPred_eq, mem_prod, mem_Ioi, mem_univ,
        and_true, and_iff_left_iff_imp]
      exact fun _ ↦ WithTop.coe_lt_top _
    rw [ControlProblem.runningReward, ha, hg]
    congr 1
    funext q
    simp [ControlProblem.discount, powerProblem, abs_of_pos (hpos q.1 q.2)]
  have he : ((powerProblem m σ p).discount δ).exitReward (powerPath m σ x B) = fun _ ↦ 0 := by
    funext ω
    rw [ControlProblem.exitReward, htop]
    rfl
  have hXm : StronglyMeasurable (Function.uncurry (powerPath m σ x B ())) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (continuous_powerPath hBc ()) fun t ↦ (stronglyAdapted_powerPath hB () t).mono (ℱ.le t)
  have hgm : Measurable g :=
    ((by fun_prop : Measurable fun q : ℝ≥0 × Ω ↦ Real.exp (-(δ * q.1))).mul
      (hXm.measurable.pow_const p)).indicator (measurableSet_Ioi.prod .univ)
  have hg0 (q : ℝ≥0 × Ω) : 0 ≤ g q :=
    indicator_nonneg (fun q _ ↦ mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (hpos q.1 q.2).le _)) q
  have hgi : Integrable g (timeMeasure.prod μ) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hgm.aestronglyMeasurable
      (ae_of_all _ hg0)).1 fun htopg ↦ ?_
    have h1 : erealIntegral (timeMeasure.prod μ) (fun q ↦ (g q : EReal))
        = ((∫⁻ q, ENNReal.ofReal (g q) ∂(timeMeasure.prod μ) : ℝ≥0∞) : EReal) := by
      have hneg (q : ℝ≥0 × Ω) : ENNReal.ofReal (-g q) = 0 :=
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hg0 q))
      simp only [erealIntegral, ← EReal.coe_neg, EReal.real_coe_toENNReal, hneg, lintegral_zero,
        EReal.coe_ennreal_zero, sub_zero]
    have h2 : erealIntegral μ (fun _ ↦ ((0 : ℝ) : EReal)) = 0 := by
      rw [erealIntegral_coe (f := fun _ : Ω ↦ (0 : ℝ)) (integrable_zero _ _ _), integral_zero,
        EReal.coe_zero]
    rw [ControlProblem.expectedReward, hR, he, h1, h2, add_zero, htopg,
      EReal.coe_ennreal_top] at val
    exact EReal.coe_ne_top _ val.symm
  have h4 := ((powerProblem m σ p).discount δ).expectedReward_eq_integral (μ := μ) (t₀ := 0)
    (u := fun _ _ ↦ ()) (X := powerPath m σ x B) (by rw [hR]; exact hgi)
    (by rw [he]; exact integrable_zero _ _ _)
  rw [val, EReal.coe_eq_coe_iff, hR, he] at h4
  simp only [add_zero] at h4
  refine ⟨?_, ?_⟩
  · have h5 := (integrable_indicator_iff (measurableSet_Ioi.prod .univ)).1 hgi
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h5
    exact h5
  · rw [h4]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only []
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Ioi (0 : ℝ≥0)
    · simp only [hg]
      rw [indicator_of_mem hs,
        indicator_of_mem (show (s, ω) ∈ Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω) from ⟨hs, trivial⟩)]
      rfl
    · simp only [hg]
      rw [indicator_of_notMem hs,
        indicator_of_notMem (show (s, ω) ∉ Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω) from fun h ↦ hs h.1)]

end MathFinLib
