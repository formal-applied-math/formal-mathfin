/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.CarrMadan
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Carr–Madan replication of the log contract against a law on `(0, ∞)`

`carrMadan_log_spanning` writes `log S` as cash, a forward and a strip of out-of-the-money options,
for `S` in a compact strike range `[L, U]`. A terminal price with a law on `(0, ∞)` is not in any
compact range, and the strip runs over all strikes. For every `S > 0` and `κ > 0` the two legs
extend to `(0, κ]` and `(κ, ∞)`, since the put payoff `(K − S)⁺` vanishes for `K ≤ S` and the call
payoff `(S − K)⁺` for `K ≥ S` (`log_eq_strip`):

  `log S = log κ + κ⁻¹ (S − κ) − ∫_0^κ (K − S)⁺/K² dK − ∫_κ^∞ (S − K)⁺/K² dK`.

For a probability measure `μ` on `(0, ∞)` with `id` integrable the legs are integrable against `μ`
exactly when the strips of the option prices `P(K) = ∫ (K − y)⁺ dμ` and `C(K) = ∫ (y − K)⁺ dμ` are
integrable, and then so is `log` (`integrable_log_iff_integrableOn_strip`): the log contract has a
finite price exactly when the `K⁻²`-weighted strip is finite. The expectation of the pathwise
identity is the Carr–Madan decomposition of the log contract (`integral_log_eq_strip`):

  `∫ log dμ = log κ + κ⁻¹ (∫ y dμ − κ) − ∫_0^κ P(K)/K² dK − ∫_κ^∞ C(K)/K² dK`.

The step from the identity to the prices is Fubini. Both legs are nonnegative, so each is
integrable against the law exactly when its strip is: integrability of the product kernel is
tested in either order (`integrable_integral_iff_of_nonneg`), and the sum of the legs is the
integrable difference `log κ + κ⁻¹ (S − κ) − log S` exactly when `log` is.

The law is the terminal law of any model: `Market.IsPricingMeasure.integral_log_eq_strip`
(`ModelFreeVariance.lean`) is its instance for the law of a positive asset under a pricing measure,
and `integral_log_eq_strip_jumpDiffusion` (`JumpDiffusionCarrMadan.lean`) for the jump-diffusion
law.

## Main results

* `log_eq_strip`: the pointwise identity above, for `S > 0` and `κ > 0`.
* `integrable_log_iff_integrableOn_strip`: for a law on `(0, ∞)` with integrable `id`, `log` is
  integrable iff the put strip over `(0, κ]` and the call strip over `(κ, ∞)`, weighted by `K⁻²`,
  are.
* `integral_log_eq_strip`: if the strips are integrable, `log` is integrable and its mean is
  `log κ + κ⁻¹ (∫ y dμ − κ)` minus the put strip and the call strip.

## References

* [Carr and Madan (2001)][CarrMadan2001]
* [Demeterfi, Derman, Kamal and Zou, *More than you ever wanted to know about volatility
  swaps*][DemeterfiDermanKamalZou1999]

## Tags

static replication, Carr–Madan formula, log contract, variance swap, strip of options, Fubini,
JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set Function

/-- **The log payoff as cash, a forward and a strip of options over all strikes.** For `S > 0` and
`κ > 0`, `log S = log κ + κ⁻¹ (S − κ) − ∫_{(0, κ]} (K − S)⁺/K² dK − ∫_{(κ, ∞)} (S − K)⁺/K² dK`: the
compact-range identity `carrMadan_log_spanning` on `[min κ S, max κ S]`, whose legs extend to the
whole strike range because the put payoff vanishes below `S` and the call payoff above it. -/
theorem log_eq_strip {κ S : ℝ} (hκ : 0 < κ) (hS : 0 < S) :
    Real.log S = Real.log κ + κ⁻¹ * (S - κ)
      - (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - S) 0)
      - ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (S - K) 0 := by
  have hL : 0 < min κ S := lt_min hκ hS
  have h := carrMadan_log_spanning hL (min_le_left κ S) (le_max_left κ S)
    ⟨min_le_right κ S, le_max_right κ S⟩
  simp only [neg_mul, intervalIntegral.integral_neg] at h
  have e1 : ∫ K in (min κ S)..κ, (K ^ 2)⁻¹ * max (K - S) 0
      = ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - S) 0 := by
    rw [intervalIntegral.integral_of_le (min_le_left κ S)]
    refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left hL.le) fun K hK ↦ ?_).symm
    have hKL : K ≤ min κ S := not_lt.1 fun h' ↦ hK.2 ⟨h', hK.1.2⟩
    rw [max_eq_right (by linarith [hKL.trans (min_le_right κ S)]), mul_zero]
  have e2 : ∫ K in κ..(max κ S), (K ^ 2)⁻¹ * max (S - K) 0
      = ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (S - K) 0 := by
    rw [intervalIntegral.integral_of_le (le_max_left κ S)]
    refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun K hK ↦ ?_).symm
    have hKU : max κ S < K := not_le.1 fun h' ↦ hK.2 ⟨hK.1, h'⟩
    rw [max_eq_right (by linarith [(le_max_right κ S).trans_lt hKU]), mul_zero]
  rw [e1, e2] at h
  linarith

/-- **Tonelli for a nonnegative strip.** If `g y K ≥ 0` is jointly measurable, each section
`K ↦ g y K` is integrable and `y ↦ ∫ g y K dν` is integrable, then the integrals in `y` and `K`
commute. -/
lemma integral_integral_swap_of_nonneg {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {g : ℝ → ℝ → ℝ} (hg : Measurable (uncurry g)) (hnn : ∀ y K, 0 ≤ g y K)
    (hfib : ∀ᵐ y ∂μ, Integrable (g y) ν) (hA : Integrable (fun y ↦ ∫ K, g y K ∂ν) μ) :
    ∫ y, ∫ K, g y K ∂ν ∂μ = ∫ K, ∫ y, g y K ∂μ ∂ν := by
  refine integral_integral_swap ((integrable_prod_iff hg.aestronglyMeasurable).2 ⟨hfib, ?_⟩)
  exact hA.congr (Filter.Eventually.of_forall fun y ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun K ↦ (Real.norm_of_nonneg (hnn y K)).symm))

/-- **The two iterated integrals of a nonnegative kernel are integrable together.** For a jointly
measurable `g ≥ 0` with integrable sections in both variables, `y ↦ ∫ g y K dν` is `μ`-integrable
exactly when `K ↦ ∫ g y K dμ` is `ν`-integrable: both say that `g` is integrable for `μ.prod ν`
(`integrable_prod_iff`, `integrable_prod_iff'`). -/
lemma integrable_integral_iff_of_nonneg {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {g : ℝ → ℝ → ℝ} (hg : Measurable (uncurry g)) (hnn : ∀ y K, 0 ≤ g y K)
    (hy : ∀ᵐ y ∂μ, Integrable (g y) ν) (hK : ∀ᵐ K ∂ν, Integrable (fun y ↦ g y K) μ) :
    Integrable (fun y ↦ ∫ K, g y K ∂ν) μ ↔ Integrable (fun K ↦ ∫ y, g y K ∂μ) ν := by
  have e1 (y : ℝ) : ∫ K, ‖uncurry g (y, K)‖ ∂ν = ∫ K, g y K ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun K ↦ Real.norm_of_nonneg (hnn y K))
  have e2 (K : ℝ) : ∫ y, ‖uncurry g (y, K)‖ ∂μ = ∫ y, g y K ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hnn y K))
  have h1 := integrable_prod_iff (μ := μ) (ν := ν) hg.aestronglyMeasurable
  have h2 := integrable_prod_iff' (μ := μ) (ν := ν) hg.aestronglyMeasurable
  exact ⟨fun h ↦ ((h2.1 (h1.2 ⟨hy, h.congr (Filter.Eventually.of_forall fun y ↦ (e1 y).symm)⟩)).2
      ).congr (Filter.Eventually.of_forall e2),
    fun h ↦ ((h1.1 (h2.2 ⟨hK, h.congr (Filter.Eventually.of_forall fun K ↦ (e2 K).symm)⟩)).2
      ).congr (Filter.Eventually.of_forall e1)⟩

/-- For `y > 0` the put payoffs weighted by `K⁻²` are integrable on `(0, κ]`: they vanish below
`y` and are at most `κ y⁻²` above it. -/
lemma integrableOn_putKernel {κ y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun K : ℝ ↦ (K ^ 2)⁻¹ * max (K - y) 0) (Ioc 0 κ) := by
  refine Measure.integrableOn_of_bounded (M := κ * (y ^ 2)⁻¹) measure_Ioc_lt_top.ne
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun K hK ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _))]
  have hκ : 0 < κ := hK.1.trans_le hK.2
  rcases le_or_gt K y with h | h
  · rw [max_eq_right (by linarith), mul_zero]
    positivity
  · rw [max_eq_left (by linarith), mul_comm]
    exact mul_le_mul (by linarith [hK.2])
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hy.le h.le 2)) (by positivity)
      (by positivity)

/-- For `y ≥ 0` the call payoffs weighted by `K⁻²` are integrable on `(κ, ∞)` for `κ > 0`: they
are at most `y K⁻²`. -/
lemma integrableOn_callKernel {κ y : ℝ} (hκ : 0 < κ) (hy : 0 ≤ y) :
    IntegrableOn (fun K : ℝ ↦ (K ^ 2)⁻¹ * max (y - K) 0) (Ioi κ) := by
  have hI : IntegrableOn (fun K : ℝ ↦ K ^ (-2 : ℝ)) (Ioi κ) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hκ
  refine Integrable.mono' (hI.const_mul y)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun K hK ↦ ?_)
  have hK0 : 0 < K := hκ.trans hK
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)),
    Real.rpow_neg hK0.le, Real.rpow_two, mul_comm y]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) hy) (inv_nonneg.2 (sq_nonneg K))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : ℝ}

/-- **The put leg is integrable exactly when the strip of expected put payoffs is.** For a law `μ`
carried by `(0, ∞)` with integrable `y`, `y ↦ ∫_{(0, κ]} K⁻² (K − y)⁺ dK` is `μ`-integrable if and
only if `K ↦ K⁻² ∫ (K − y)⁺ dμ` is integrable on `(0, κ]`. -/
theorem integrable_putLeg_iff (hpos : ∀ᵐ y ∂μ, 0 < y) (hid : Integrable (fun y : ℝ ↦ y) μ) :
    Integrable (fun y ↦ ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) μ ↔
      IntegrableOn (fun K ↦ (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂μ) (Ioc 0 κ) := by
  have key := integrable_integral_iff_of_nonneg (μ := μ) (ν := volume.restrict (Ioc 0 κ))
    (g := fun y K ↦ (K ^ 2)⁻¹ * max (K - y) 0)
    (show Measurable fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.2 - p.1) 0 by fun_prop)
    (fun y K ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _))
    (hpos.mono fun y hy ↦ integrableOn_putKernel hy)
    (Filter.Eventually.of_forall fun K ↦ (((integrable_const K).sub hid).pos_part).const_mul _)
  simp_rw [integral_const_mul] at key
  exact key

/-- **The put leg's mean is the strip of expected put payoffs** (Fubini), when the leg is
integrable. -/
theorem integral_putLeg (hpos : ∀ᵐ y ∂μ, 0 < y)
    (h : Integrable (fun y ↦ ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) μ) :
    ∫ y, (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) ∂μ =
      ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂μ := by
  have key := integral_integral_swap_of_nonneg (μ := μ) (ν := volume.restrict (Ioc 0 κ))
    (g := fun y K ↦ (K ^ 2)⁻¹ * max (K - y) 0)
    (show Measurable fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.2 - p.1) 0 by fun_prop)
    (fun y K ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _))
    (hpos.mono fun y hy ↦ integrableOn_putKernel hy) h
  simp_rw [integral_const_mul] at key
  exact key

/-- **The call leg is integrable exactly when the strip of expected call payoffs is.** For a law
`μ` carried by `(0, ∞)` with integrable `y`, `y ↦ ∫_{(κ, ∞)} K⁻² (y − K)⁺ dK` is `μ`-integrable if
and only if `K ↦ K⁻² ∫ (y − K)⁺ dμ` is integrable on `(κ, ∞)`. -/
theorem integrable_callLeg_iff (hκ : 0 < κ) (hpos : ∀ᵐ y ∂μ, 0 < y)
    (hid : Integrable (fun y : ℝ ↦ y) μ) :
    Integrable (fun y ↦ ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) μ ↔
      IntegrableOn (fun K ↦ (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂μ) (Ioi κ) := by
  have key := integrable_integral_iff_of_nonneg (μ := μ) (ν := volume.restrict (Ioi κ))
    (g := fun y K ↦ (K ^ 2)⁻¹ * max (y - K) 0)
    (show Measurable fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.1 - p.2) 0 by fun_prop)
    (fun y K ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _))
    (hpos.mono fun y hy ↦ integrableOn_callKernel hκ hy.le)
    (Filter.Eventually.of_forall fun K ↦ ((hid.sub (integrable_const K)).pos_part).const_mul _)
  simp_rw [integral_const_mul] at key
  exact key

/-- **The call leg's mean is the strip of expected call payoffs** (Fubini), when the leg is
integrable. -/
theorem integral_callLeg (hκ : 0 < κ) (hpos : ∀ᵐ y ∂μ, 0 < y)
    (h : Integrable (fun y ↦ ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) μ) :
    ∫ y, (∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) ∂μ =
      ∫ K in Ioi κ, (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂μ := by
  have key := integral_integral_swap_of_nonneg (μ := μ) (ν := volume.restrict (Ioi κ))
    (g := fun y K ↦ (K ^ 2)⁻¹ * max (y - K) 0)
    (show Measurable fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.1 - p.2) 0 by fun_prop)
    (fun y K ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _))
    (hpos.mono fun y hy ↦ integrableOn_callKernel hκ hy.le) h
  simp_rw [integral_const_mul] at key
  exact key

/-- **The log payoff is integrable exactly when both legs are.** For a law `μ` carried by
`(0, ∞)` with integrable `y`, `log_eq_strip` writes `log y` as the integrable
`log κ + κ⁻¹ (y − κ)` minus the two nonnegative legs, so `log` is integrable if and only if the put
leg and the call leg are. -/
theorem integrable_log_iff_integrable_legs (hκ : 0 < κ) (hpos : ∀ᵐ y ∂μ, 0 < y)
    (hid : Integrable (fun y : ℝ ↦ y) μ) :
    Integrable Real.log μ ↔
      Integrable (fun y ↦ ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) μ ∧
        Integrable (fun y ↦ ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) μ := by
  have hA0 (y : ℝ) : 0 ≤ ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0 :=
    setIntegral_nonneg measurableSet_Ioc fun K _ ↦
      mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)
  have hB0 (y : ℝ) : 0 ≤ ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0 :=
    setIntegral_nonneg measurableSet_Ioi fun K _ ↦
      mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)
  have hlogae : ∀ᵐ y ∂μ, Real.log y = Real.log κ + κ⁻¹ * (y - κ)
      - (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0)
      - ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0 := hpos.mono fun y hy ↦ log_eq_strip hκ hy
  have hFint : Integrable (fun y : ℝ ↦ Real.log κ + κ⁻¹ * (y - κ)) μ :=
    (integrable_const _).add ((hid.sub (integrable_const κ)).const_mul κ⁻¹)
  have hAmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) μ :=
    (Measurable.stronglyMeasurable (f := fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.2 - p.1) 0)
      (by fun_prop)).integral_prod_right' (ν := volume.restrict (Ioc 0 κ))
      |>.aestronglyMeasurable
  have hBmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) μ :=
    (Measurable.stronglyMeasurable (f := fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.1 - p.2) 0)
      (by fun_prop)).integral_prod_right' (ν := volume.restrict (Ioi κ))
      |>.aestronglyMeasurable
  constructor
  · intro hlog
    have hsum : Integrable (fun y ↦ (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) +
        ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) μ :=
      (hFint.sub hlog).congr (hlogae.mono fun y hy ↦ by
        change (Real.log κ + κ⁻¹ * (y - κ)) - Real.log y = _
        rw [hy]
        ring)
    exact ⟨hsum.mono' hAmeas (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hA0 y)]
        linarith [hB0 y]),
      hsum.mono' hBmeas (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hB0 y)]
        linarith [hA0 y])⟩
  · rintro ⟨hA, hB⟩
    exact (hFint.sub (hA.add hB)).congr (hlogae.mono fun y hy ↦ by
      change (Real.log κ + κ⁻¹ * (y - κ)) - ((∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) +
        ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) = Real.log y
      rw [hy]
      ring)

/-- **The log payoff is integrable exactly when the strips of out-of-the-money options are.** For a
law `μ` carried by `(0, ∞)` with integrable `y` and `κ > 0`: `log` is `μ`-integrable if and only
if `K ↦ K⁻² ∫ (K − y)⁺ dμ` is integrable on `(0, κ]` and `K ↦ K⁻² ∫ (y − K)⁺ dμ` on `(κ, ∞)`.
The log contract has a finite price exactly when the `K⁻²`-weighted strip does. -/
theorem integrable_log_iff_integrableOn_strip (hκ : 0 < κ) (hpos : ∀ᵐ y ∂μ, 0 < y)
    (hid : Integrable (fun y : ℝ ↦ y) μ) :
    Integrable Real.log μ ↔
      IntegrableOn (fun K ↦ (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂μ) (Ioc 0 κ) ∧
        IntegrableOn (fun K ↦ (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂μ) (Ioi κ) :=
  (integrable_log_iff_integrable_legs hκ hpos hid).trans
    (and_congr (integrable_putLeg_iff hpos hid) (integrable_callLeg_iff hκ hpos hid))

/-- **The Carr–Madan decomposition of the expected log payoff of a law on `(0, ∞)`.** For a
probability measure `μ` carried by `(0, ∞)` with `y` integrable, `κ > 0`, and the strips of
out-of-the-money options `K ↦ K⁻² P(K)` on `(0, κ]` and `K ↦ K⁻² C(K)` on `(κ, ∞)` integrable,
with `P(K) = ∫ (K − y)⁺ dμ` and `C(K) = ∫ (y − K)⁺ dμ` the expected put and call payoffs, `log y` is
`μ`-integrable and

`∫ log y dμ = log κ + κ⁻¹ (∫ y dμ − κ) − ∫_{(0, κ]} K⁻² P(K) dK − ∫_{(κ, ∞)} K⁻² C(K) dK`.

It is the expectation of `log_eq_strip`; the legs are nonnegative, so they are integrable against
`μ` exactly when the strips are (`integrable_log_iff_integrableOn_strip`), and Fubini applies. -/
theorem integral_log_eq_strip (hκ : 0 < κ) (hpos : ∀ᵐ y ∂μ, 0 < y)
    (hid : Integrable (fun y : ℝ ↦ y) μ)
    (hP : IntegrableOn (fun K ↦ (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂μ) (Ioc 0 κ))
    (hC : IntegrableOn (fun K ↦ (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂μ) (Ioi κ)) :
    Integrable Real.log μ ∧
      ∫ y, Real.log y ∂μ = Real.log κ + κ⁻¹ * (∫ y, y ∂μ - κ)
        - (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂μ)
        - ∫ K in Ioi κ, (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂μ := by
  have hA := (integrable_putLeg_iff hpos hid).2 hP
  have hB := (integrable_callLeg_iff hκ hpos hid).2 hC
  refine ⟨(integrable_log_iff_integrable_legs hκ hpos hid).2 ⟨hA, hB⟩, ?_⟩
  have hFint : Integrable (fun y : ℝ ↦ Real.log κ + κ⁻¹ * (y - κ)) μ :=
    (integrable_const _).add ((hid.sub (integrable_const κ)).const_mul κ⁻¹)
  have hF : ∫ y, (Real.log κ + κ⁻¹ * (y - κ)) ∂μ = Real.log κ + κ⁻¹ * (∫ y, y ∂μ - κ) := by
    have h2 : Integrable (fun y : ℝ ↦ κ⁻¹ * (y - κ)) μ :=
      (hid.sub (integrable_const κ)).const_mul κ⁻¹
    rw [integral_add (integrable_const _) h2, integral_const, integral_const_mul,
      integral_sub hid (integrable_const κ)]
    simp
  have hsum : Integrable (fun y ↦ (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) +
      ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) μ := hA.add hB
  calc ∫ y, Real.log y ∂μ
      = ∫ y, ((Real.log κ + κ⁻¹ * (y - κ)) - ((∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0)
          + ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0)) ∂μ :=
        integral_congr_ae (hpos.mono fun y hy ↦ by rw [log_eq_strip hκ hy]; ring)
    _ = ∫ y, (Real.log κ + κ⁻¹ * (y - κ)) ∂μ
          - ((∫ y, (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) ∂μ)
          + ∫ y, (∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) ∂μ) := by
        rw [integral_sub hFint hsum, integral_add hA hB]
    _ = _ := by rw [hF, integral_putLeg hpos hA, integral_callLeg hκ hpos hB]; ring

end MathFinLib
