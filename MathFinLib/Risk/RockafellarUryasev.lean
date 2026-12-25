/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ExpectedShortfall
public import MathFinLib.Risk.GaussianValueAtRisk
public import MathFinLib.Probability.Gaussian.StandardNormal
public import MathFinLib.Probability.Gaussian.GaussianPartialMoments
public import Mathlib.Algebra.Order.Star.Real

/-!
# The Rockafellar–Uryasev variational characterization of Gaussian CVaR

For a Gaussian loss `L = μ + σ·Z`, `Z ~ N(0,1)`, the Rockafellar–Uryasev (2000)
theorem characterizes CVaR as the *minimum* of the one-parameter objective

  `g(c) = c + E[(L − c)⁺] / (1 − α)`,

attained at `c = VaR_α(L)`. This file proves the full variational statement
(`gaussianCVaR_isLeast_ruObjective`) for the quantile-parametrized Gaussian
closed forms of `Risk/Gaussian.lean` (`z` with `Φ(z) = α`).

The statement is the Gaussian case of the theorem for every integrable loss
(`Risk/ExpectedShortfall.lean`): the minimality is `expectedShortfall_le_rockafellarUryasev` for
the loss `σ Z + μ`, and the value attained at `c = VaR_α` is computed from the standard-normal
stop-loss transform `E[(Z − z)⁺] = ϕ(z) − z(1 − Φ(z))` (`integral_max_sub_mul_gaussianPDFReal`,
`Probability/Gaussian/GaussianPartialMoments`).

## Main definitions

* `ruObjective`: the Rockafellar–Uryasev objective `g(c) = c + E[(L − c)⁺] / (1 − α)` of a
  Gaussian loss `L = μ + σ Z`.

## Main results

* `integral_shortfall_gaussian`: for `σ > 0`, the closed form of `E[(μ + σ Z − c)⁺]`.
* `ruObjective_at_gaussianVaR`: `g(VaR_α) = CVaR_α` (the minimum value).
* `gaussianCVaR_le_ruObjective`: `g(c) ≥ CVaR_α` for every `c` (minimality).
* `gaussianCVaR_isLeast_ruObjective`: the packaged R-U theorem —
  `CVaR_α = min_c g(c)`, attained at `VaR_α`.

## References

* [Rockafellar and Uryasev (2000)][RockafellarUryasev2000]

## Tags

Rockafellar-Uryasev, CVaR minimization, variational characterization, Gaussian CVaR,
stop-loss transform, expected shortfall, MSC 91G70, MSC 90C25, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real

/-- The **Rockafellar–Uryasev objective** for a Gaussian loss `L = μ + σ·Z`:
`g(c) = c + E[(L − c)⁺]/(1 − α)`, the expectation written against the
standard-normal density. -/
noncomputable def ruObjective (μ σ α c : ℝ) : ℝ :=
  c + (∫ x, max (μ + σ * x - c) 0 * gaussianPDFReal 0 1 x) / (1 - α)

/-- **Affine-loss expected shortfall closed form**: for `L = μ + σ·Z` with
`σ > 0` and `z_c = (c − μ)/σ`,

  `E[(L − c)⁺] = σ·(ϕ(z_c) − z_c·(1 − Φ(z_c)))`. -/
lemma integral_shortfall_gaussian (μ σ c : ℝ) (hσ : 0 < σ) :
    ∫ x, max (μ + σ * x - c) 0 * gaussianPDFReal 0 1 x
      = σ * (gaussianPDFReal 0 1 ((c - μ) / σ)
          - (c - μ) / σ * (1 - Phi ((c - μ) / σ))) := by
  have h_eq : (fun x ↦ max (μ + σ * x - c) 0 * gaussianPDFReal 0 1 x)
      = fun x ↦ σ * (max (x - (c - μ) / σ) 0 * gaussianPDFReal 0 1 x) := by
    funext x
    have h_arg : μ + σ * x - c = σ * (x - (c - μ) / σ) := by field_simp; ring
    have h_scale : max (σ * (x - (c - μ) / σ)) 0 = σ * max (x - (c - μ) / σ) 0 := by
      rw [mul_max_of_nonneg _ _ hσ.le, mul_zero]
    rw [h_arg, h_scale, mul_assoc]
  rw [h_eq, integral_const_mul, integral_max_sub_mul_gaussianPDFReal]

/-- **The R-U objective attains CVaR at VaR**: `g(VaR_α) = CVaR_α` when
`Φ(z) = α < 1`. At `c = VaR = μ + σz` the shortfall threshold is exactly the
quantile, so the certificate is tight and the `z·(1 − Φ(z))` terms cancel. -/
theorem ruObjective_at_gaussianVaR (μ σ z α : ℝ) (hσ : 0 < σ)
    (hzα : Phi z = α) (hα1 : α < 1) :
    ruObjective μ σ α (gaussianVaR μ σ z) = gaussianCVaR μ σ z α := by
  unfold ruObjective gaussianVaR gaussianCVaR
  rw [integral_shortfall_gaussian _ _ _ hσ,
    show (μ + σ * z - μ) / σ = z from by field_simp; ring, hzα]
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 hα1.ne'
  field_simp
  ring

/-- The Rockafellar–Uryasev objective of the affine loss `σ Z + μ` under the standard normal law
is `ruObjective`. -/
private lemma rockafellarUryasev_affine_gaussianReal (μ σ α c : ℝ) :
    rockafellarUryasev (fun x ↦ σ * x + μ) (gaussianReal 0 1) α c = ruObjective μ σ α c := by
  have h : ∫ x, max (σ * x + μ - c) 0 ∂gaussianReal 0 1 =
      ∫ x, max (μ + σ * x - c) 0 * gaussianPDFReal 0 1 x := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change gaussianPDFReal 0 1 x * max (σ * x + μ - c) 0
      = max (μ + σ * x - c) 0 * gaussianPDFReal 0 1 x
    rw [add_comm (σ * x), mul_comm (gaussianPDFReal 0 1 x)]
  rw [rockafellarUryasev, ruObjective, h, div_eq_inv_mul]

/-- **The R-U inequality** for the Gaussian closed form: for every threshold `c`,
`CVaR_α ≤ g(c)`, whatever the sign of `σ`.

It is the general inequality `expectedShortfall_le_rockafellarUryasev` for the loss `σ Z + μ`.
For `σ ≥ 0` the closed form is the expected shortfall of that loss; for `σ ≤ 0` it lies below the
mean `μ`, hence below the expected shortfall. -/
theorem gaussianCVaR_le_ruObjective (μ σ z α c : ℝ)
    (hzα : Phi z = α) (hα1 : α < 1) :
    gaussianCVaR μ σ z α ≤ ruObjective μ σ α c := by
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by rw [← hzα]; exact Phi_pos z, hα1⟩
  have hi : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hX : Integrable (fun x ↦ σ * id x + μ) (gaussianReal 0 1) :=
    (hi.const_mul σ).add (integrable_const μ)
  rw [← rockafellarUryasev_affine_gaussianReal]
  refine le_trans ?_ (expectedShortfall_le_rockafellarUryasev hX hα c)
  rcases le_total 0 σ with hσ | hσ
  · have hstd : expectedShortfall id (gaussianReal 0 1) α = gaussianCVaR 0 1 z α := by
      have hq : valueAtRisk id (gaussianReal 0 1) α = z := by
        rw [valueAtRisk_of_hasLaw_stdNormal ⟨measurable_id.aemeasurable, Measure.map_id⟩ hα,
          ← hzα, PhiInv_Phi]
      have e : (id : ℝ → ℝ) = fun x ↦ 1 * x + 0 := by
        funext x
        simp
      have hv : gaussianVaR 0 1 z = z := by simp [gaussianVaR]
      rw [← rockafellarUryasev_valueAtRisk hi hα, hq, e, rockafellarUryasev_affine_gaussianReal]
      simpa only [hv] using ruObjective_at_gaussianVaR 0 1 z α one_pos hzα hα1
    rw [expectedShortfall_add_const (hi.const_mul σ) hα,
      expectedShortfall_const_mul hi hα hσ, hstd]
    simp only [gaussianCVaR]
    exact le_of_eq (by ring)
  · have hmean : ∫ x, (σ * id x + μ) ∂gaussianReal 0 1 = μ := by
      rw [integral_add (hi.const_mul σ) (integrable_const μ), integral_const_mul]
      simp [integral_id_gaussianReal]
    refine le_trans ?_ (hmean.symm.le.trans (integral_le_expectedShortfall hX hα))
    have h : σ * (gaussianPDFReal 0 1 z / (1 - α)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hσ
        (div_nonneg (gaussianPDFReal_nonneg _ _ _) (sub_nonneg.2 hα1.le))
    rw [gaussianCVaR]
    linarith

/-- **The Rockafellar–Uryasev theorem for the Gaussian loss** (packaged):
`CVaR_α` is the *least value* of the objective `g(c) = c + E[(L − c)⁺]/(1−α)`
over all thresholds `c`, and the minimum is attained at `c = VaR_α`. -/
theorem gaussianCVaR_isLeast_ruObjective (μ σ z α : ℝ) (hσ : 0 < σ)
    (hzα : Phi z = α) (hα1 : α < 1) :
    IsLeast (Set.range (ruObjective μ σ α)) (gaussianCVaR μ σ z α) :=
  ⟨⟨gaussianVaR μ σ z, ruObjective_at_gaussianVaR μ σ z α hσ hzα hα1⟩,
    by rintro y ⟨c, rfl⟩; exact gaussianCVaR_le_ruObjective μ σ z α c hzα hα1⟩

end MathFinLib
