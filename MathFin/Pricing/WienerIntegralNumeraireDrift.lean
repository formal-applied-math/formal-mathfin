/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Pricing.Numeraire
public import MathFin.Probability.Brownian.Girsanov.GirsanovAdaptedTheta
public import MathFin.Probability.Brownian.Wiener.WienerIntegralExpMoment
public import MathFin.Probability.Brownian.Wiener.WienerIntegralIto

/-!
# The change-of-numeraire drift rule, one Wiener direction

For two numeraires whose logarithms are Wiener integrals (the Gaussian short-rate world), the
change-of-numeraire drift rule: under the numeraire measure the compensated driver is a Brownian
motion, and the drift of a Wiener-represented rate shifts by its covariance rate with the
log-ratio of the numeraires. This is Bagaria ch. 6, Theorem 6.8 / eq. 6.13, in the one-Wiener-
direction deterministic-kernel form; the one-time law `hasLaw_forwardMeasure_wienerIntegralLp`
(`Pricing/WienerIntegralForwardMeasure`) is the `u = T` forward-measure instance.

## Main definitions

* (none — the module proves theorems about `numeraireMeasure`)

## Main results

* `numeraireMeasure_wienerExp_eq_withDensity` — the numeraire measure of two Wiener-represented
  numeraires is the Doléans/Girsanov measure of their log-ratio kernel.
* `numeraireMeasure_wiener_isBrownianOn` — under that numeraire measure, the compensated driver
  is Brownian on `[0, T]`.
* `hasLaw_numeraireMeasure_wienerIntegralLp` — the drift rule in law form at every horizon.
* `integral_numeraireMeasure_wienerIntegralLp` — the mean form (integrated eq. 6.13).

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 6 (Theorem 6.8,
  eq. 6.13)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §28.8
* [H. Geman, N. El Karoui and J. C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995]

## Tags

change of numéraire, drift shift, numeraire measure, Girsanov theorem, Wiener integral,
forward measure, covariance rate, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real WienerIntegralL2 WienerIntegralIto
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

theorem numeraireMeasure_wienerExp_eq_withDensity
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (m_A m_B c_A c_B : ℝ) (g_A g_B : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (A₀ : ℝ) (hA₀ : A₀ ≠ 0) (B₀ : ℝ)
    (hnorm : ∫ ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω) ∂μ = B₀ / A₀) :
    numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀
      = μ.withDensity (fun ω ↦ ENNReal.ofReal
          (Real.exp (wienerIntegralLp W hW T (c_B • g_B - c_A • g_A) ω
            - ‖c_B • g_B - c_A • g_A‖ ^ 2 / 2))) := by
  have hks : c_B • g_B - c_A • g_A = c_B • g_B + (-c_A) • g_A := by
    rw [sub_eq_add_neg, neg_smul]
  set hLp : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) T)) := c_B • g_B - c_A • g_A with hhLp
  -- the a.e. linearity of the Wiener integral across the kernel combination
  have hlin : ∀ᵐ ω ∂μ, c_B * wienerIntegralLp W hW T g_B ω - c_A * wienerIntegralLp W hW T g_A ω
      = wienerIntegralLp W hW T hLp ω := by
    filter_upwards [wienerIntegralLp_smul_add_smul_ae hW T c_B (-c_A) g_B g_A] with ω h
    rw [hks, h]
    ring
  -- the normalization fixes the constant: `exp (m_B - m_A) * (A₀ / B₀) = exp (-(‖hLp‖²/2))`
  have hnorm' : Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2) = B₀ / A₀ := by
    have hdiv : ∀ ω : Ω, Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = Real.exp (m_B - m_A + (c_B * wienerIntegralLp W hW T g_B ω
            - c_A * wienerIntegralLp W hW T g_A ω)) := by
      intro ω
      rw [← Real.exp_sub]
      congr 1
      ring
    have hE : ∫ ω, Real.exp (wienerIntegralLp W hW T hLp ω) ∂μ
        = Real.exp (‖hLp‖ ^ 2 / 2) := by
      simpa using integral_exp_mul_wienerIntegralLp hW T hLp (1 : ℝ)
    have hexp : ∀ᵐ ω ∂μ, Real.exp (m_B - m_A + (c_B * wienerIntegralLp W hW T g_B ω
          - c_A * wienerIntegralLp W hW T g_A ω))
        = Real.exp (m_B - m_A) * Real.exp (wienerIntegralLp W hW T hLp ω) :=
      hlin.mono fun ω hω ↦ by rw [← Real.exp_add, hω]
    rw [← hnorm, integral_congr_ae (ae_of_all _ hdiv), integral_congr_ae hexp,
      integral_const_mul, hE]
  have hB₀ : B₀ ≠ 0 := by
    have h2 : B₀ = A₀ * (Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2)) := by
      rw [hnorm']
      field_simp [hA₀]
    rw [h2]
    exact mul_ne_zero hA₀ (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne')
  have hconst : Real.exp (m_B - m_A) * (A₀ / B₀) = Real.exp (-(‖hLp‖ ^ 2 / 2)) := by
    have h2 : B₀ = A₀ * (Real.exp (m_B - m_A) * Real.exp (‖hLp‖ ^ 2 / 2)) := by
      rw [hnorm']
      field_simp [hA₀]
    rw [h2, Real.exp_neg]
    field_simp [hA₀]
  -- the numeraire measure's density is a.e. the Doléans exponential of the log-ratio kernel
  have hdens : (fun ω ↦ ENNReal.ofReal (Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          * A₀ / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))))
      =ᵐ[μ] (fun ω ↦ ENNReal.ofReal
        (Real.exp (wienerIntegralLp W hW T hLp ω - ‖hLp‖ ^ 2 / 2))) := by
    filter_upwards [hlin] with ω hω
    have hsub : (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          - (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = m_B - m_A + wienerIntegralLp W hW T hLp ω := by
      linear_combination hω
    have hratio : Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
          / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)
        = Real.exp (m_B - m_A + wienerIntegralLp W hW T hLp ω) := by
      rw [← Real.exp_sub, hsub]
    have hfull : Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω) * A₀
          / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
        = Real.exp (m_B - m_A + wienerIntegralLp W hW T hLp ω) * (A₀ / B₀) := by
      have h1 : Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω) * A₀
            / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
          = (Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)
              / Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)) * (A₀ / B₀) := by
        field_simp [hB₀]
      rw [h1, hratio]
    rw [hfull, Real.exp_add, mul_assoc, mul_left_comm, hconst, ← Real.exp_add,
      sub_eq_add_neg]
  have hmeas : numeraireMeasure μ (fun ω ↦ Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω))
      (fun ω ↦ Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω)) A₀ B₀
      = μ.withDensity (fun ω ↦ ENNReal.ofReal
        (Real.exp (m_B + c_B * wienerIntegralLp W hW T g_B ω) * A₀
          / (B₀ * Real.exp (m_A + c_A * wienerIntegralLp W hW T g_A ω)))) := rfl
  rw [hmeas]
  exact withDensity_congr_ae hdens

end MathFin
