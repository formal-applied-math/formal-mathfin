/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.ModelFree.CarrMadan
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

For a probability measure `μ` on `(0, ∞)` under which `id` and `log` are integrable the expectation
of this identity is the Carr–Madan decomposition of the log contract in the option prices
`P(K) = ∫ (K − y)⁺ dμ` and `C(K) = ∫ (y − K)⁺ dμ` (`integral_log_eq_strip`):

  `∫ log dμ = log κ + κ⁻¹ (∫ y dμ − κ) − ∫_0^κ P(K)/K² dK − ∫_κ^∞ C(K)/K² dK`.

The step from the identity to the prices is Fubini. Both legs are nonnegative, and their sum is the
integrable difference `log κ + κ⁻¹ (S − κ) − log S`, so each leg is integrable against the law and
Tonelli's theorem swaps the integrals without a hypothesis on the strikes' tails.

## Main results

* `log_eq_strip`: the pointwise identity above, for `S > 0` and `κ > 0`.
* `integral_log_eq_strip`: the expected log payoff of a law on `(0, ∞)` with integrable `id` and
  `log` is `log κ + κ⁻¹ (∫ y dμ − κ)` minus the put strip over `(0, κ]` and the call strip over
  `(κ, ∞)`, weighted by `K⁻²`.

## References

* [Carr and Madan (2001)][CarrMadan2001]
* [Demeterfi, Derman, Kamal and Zou, *More than you ever wanted to know about volatility
  swaps*][DemeterfiDermanKamalZou1999]

## Tags

static replication, Carr–Madan formula, log contract, variance swap, strip of options, Fubini,
JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFin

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

/-- **The Carr–Madan decomposition of the expected log payoff of a law on `(0, ∞)`.** For a
probability measure `μ` carried by `(0, ∞)` under which `y` and `log y` are integrable, and
`κ > 0`,

`∫ log y dμ = log κ + κ⁻¹ (∫ y dμ − κ) − ∫_{(0, κ]} K⁻² P(K) dK − ∫_{(κ, ∞)} K⁻² C(K) dK`,

with `P(K) = ∫ (K − y)⁺ dμ` and `C(K) = ∫ (y − K)⁺ dμ` the expected put and call payoffs. It is the
expectation of `log_eq_strip`; both legs are nonnegative, so their integrability against `μ` follows
from that of the identity's other terms and Fubini (`integral_integral_swap_of_nonneg`) applies. -/
theorem integral_log_eq_strip {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ᵐ y ∂μ, 0 < y) (hid : Integrable (fun y : ℝ ↦ y) μ)
    (hlog : Integrable Real.log μ) :
    ∫ y, Real.log y ∂μ = Real.log κ + κ⁻¹ * (∫ y, y ∂μ - κ)
      - (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂μ)
      - ∫ K in Ioi κ, (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂μ := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, ∀ y, A y = ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0 :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ, ∀ y, B y = ∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hA0 : ∀ y, 0 ≤ A y := fun y ↦ by
    rw [hAdef]
    exact setIntegral_nonneg measurableSet_Ioc fun K _ ↦
      mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)
  have hB0 : ∀ y, 0 ≤ B y := fun y ↦ by
    rw [hBdef]
    exact setIntegral_nonneg measurableSet_Ioi fun K _ ↦
      mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)
  have hlogae : ∀ᵐ y ∂μ, Real.log y = Real.log κ + κ⁻¹ * (y - κ) - A y - B y := by
    filter_upwards [hpos] with y hy
    rw [hAdef, hBdef]
    exact log_eq_strip hκ hy
  have hFint : Integrable (fun y : ℝ ↦ Real.log κ + κ⁻¹ * (y - κ)) μ :=
    (integrable_const _).add ((hid.sub (integrable_const κ)).const_mul κ⁻¹)
  have hsum : Integrable (fun y ↦ A y + B y) μ := by
    refine (hFint.sub hlog).congr ?_
    filter_upwards [hlogae] with y hy
    show (Real.log κ + κ⁻¹ * (y - κ)) - Real.log y = A y + B y
    rw [hy]
    ring
  have hg1 : Measurable fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.2 - p.1) 0 := by fun_prop
  have hg2 : Measurable fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * max (p.1 - p.2) 0 := by fun_prop
  have hAmeas : AEStronglyMeasurable A μ := by
    have h := (hg1.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 κ)))
    rw [show A = _ from funext hAdef]
    exact h.aestronglyMeasurable
  have hBmeas : AEStronglyMeasurable B μ := by
    have h := (hg2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi κ)))
    rw [show B = _ from funext hBdef]
    exact h.aestronglyMeasurable
  have hAint : Integrable A μ :=
    hsum.mono' hAmeas (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hA0 y)]
      linarith [hB0 y])
  have hBint : Integrable B μ :=
    hsum.mono' hBmeas (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hB0 y)]
      linarith [hA0 y])
  have hfib1 : ∀ᵐ y ∂μ, Integrable (fun K : ℝ ↦ (K ^ 2)⁻¹ * max (K - y) 0)
      (volume.restrict (Ioc 0 κ)) := by
    filter_upwards [hpos] with y hy
    refine Measure.integrableOn_of_bounded (M := κ * (y ^ 2)⁻¹) measure_Ioc_lt_top.ne
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun K hK ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _))]
    rcases le_or_gt K y with h | h
    · rw [max_eq_right (by linarith), mul_zero]
      positivity
    · rw [max_eq_left (by linarith), mul_comm]
      exact mul_le_mul (by linarith [hK.2])
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ hy.le h.le 2)) (by positivity)
        (by positivity)
  have hI : IntegrableOn (fun K : ℝ ↦ K ^ (-2 : ℝ)) (Ioi κ) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hκ
  have hfib2 : ∀ᵐ y ∂μ, Integrable (fun K : ℝ ↦ (K ^ 2)⁻¹ * max (y - K) 0)
      (volume.restrict (Ioi κ)) := by
    filter_upwards [hpos] with y hy
    refine Integrable.mono' (hI.const_mul y) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun K hK ↦ ?_)
    have hK0 : 0 < K := hκ.trans hK
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)),
      Real.rpow_neg hK0.le, Real.rpow_two, mul_comm y]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) hy.le) (inv_nonneg.2 (sq_nonneg K))
  have sw1 := integral_integral_swap_of_nonneg (μ := μ) (ν := volume.restrict (Ioc 0 κ))
    (g := fun y K ↦ (K ^ 2)⁻¹ * max (K - y) 0) hg1
    (fun y K ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)) hfib1
    (hAint.congr (Filter.Eventually.of_forall hAdef))
  have sw2 := integral_integral_swap_of_nonneg (μ := μ) (ν := volume.restrict (Ioi κ))
    (g := fun y K ↦ (K ^ 2)⁻¹ * max (y - K) 0) hg2
    (fun y K ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg K)) (le_max_right _ _)) hfib2
    (hBint.congr (Filter.Eventually.of_forall hBdef))
  have iA : ∫ y, A y ∂μ = ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂μ :=
    calc ∫ y, A y ∂μ = ∫ y, (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * max (K - y) 0) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hAdef)
      _ = _ := sw1
      _ = _ := setIntegral_congr_fun measurableSet_Ioc fun K _ ↦ integral_const_mul _ _
  have iB : ∫ y, B y ∂μ = ∫ K in Ioi κ, (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂μ :=
    calc ∫ y, B y ∂μ = ∫ y, (∫ K in Ioi κ, (K ^ 2)⁻¹ * max (y - K) 0) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hBdef)
      _ = _ := sw2
      _ = _ := setIntegral_congr_fun measurableSet_Ioi fun K _ ↦ integral_const_mul _ _
  have hF : ∫ y, (Real.log κ + κ⁻¹ * (y - κ)) ∂μ = Real.log κ + κ⁻¹ * (∫ y, y ∂μ - κ) := by
    have h1 : ∫ y, (y - κ) ∂μ = ∫ y, y ∂μ - κ := by
      rw [integral_sub hid (integrable_const κ)]
      simp
    have h2 : Integrable (fun y : ℝ ↦ κ⁻¹ * (y - κ)) μ :=
      (hid.sub (integrable_const κ)).const_mul κ⁻¹
    rw [integral_add (integrable_const _) h2, integral_const, integral_const_mul, h1]
    simp
  calc ∫ y, Real.log y ∂μ = ∫ y, ((Real.log κ + κ⁻¹ * (y - κ)) - (A y + B y)) ∂μ :=
        integral_congr_ae (hlogae.mono fun y hy ↦ by rw [hy]; ring)
    _ = ∫ y, (Real.log κ + κ⁻¹ * (y - κ)) ∂μ - (∫ y, A y ∂μ + ∫ y, B y ∂μ) := by
        rw [integral_sub hFint hsum, integral_add hAint hBint]
    _ = _ := by rw [hF, iA, iB]; ring

end MathFin
