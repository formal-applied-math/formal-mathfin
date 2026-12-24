/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.TwoSidedLaplace

public import MathFinLib.Probability.Fourier.CauchyWindow.Projection

/-!
# Angular Fourier convention and exponentially exponentialTilt Cauchy integrals

The results of `CauchyWindowProjection` restated with angular frequency `Y`. For an integrable
source the tested lower Cauchy transform has a boundary value at every `Y`, and after adding
the principal term the remainder decays faster than any power of `Y`. The same holds for the
Cauchy transform of an exponentially exponentialTilt density, tested against a smooth compactly
supported function.

## Main definitions

* `CauchyWindow.osc`: the character `exp (i Y x)`.
* `CauchyWindow.boundary`: the lower boundary value at angular frequency `Y`.
* `exponentialTilt`: the exponentialTilt density `exp (-T a) w a`.
* `CauchyWindow.cauchy`: the Cauchy transform of the exponentialTilt density, untilted at `x - i e`.

## Main results

* `CauchyWindow.angular_phase`: the change from ordinary to angular frequency.
* `CauchyWindow.lower_angular`: boundary values and rapid decay of the remainder.
* `CauchyWindow.tilted_localization`: the same for the exponentialTilt Cauchy term.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Cauchy transform, Fourier transform, boundary value, rapid decay, MSC 44A10, MSC 35R35
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.CauchyWindow
open Filter Set MeasureTheory Complex
open scoped Topology ContDiff
noncomputable section

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ}

/-- The angular-frequency character `exp (i Y x)`. -/
def osc (Y x : ℝ) : ℂ := Real.probChar (Y * x)

theorem osc_eq_exp (Y x : ℝ) : osc Y x = Complex.exp (I * Y * x) := by
  rw [osc, Real.probChar_apply]
  congr 1
  push_cast
  ring

theorem osc_cont (Y : ℝ) : Continuous (osc Y) := by
  unfold osc
  fun_prop

theorem angular_phase (Y x : ℝ) : phase (Y/(2*Real.pi)) x = osc Y x := by
  rw [phase_eq_exp, osc_eq_exp, K]
  congr 1
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The lower boundary value of the tested Cauchy transform at angular frequency `Y`. -/
def boundary (μ : Measure ℝ) (g : ℝ → ℂ) (χ : SchwartzMap ℝ ℂ) (Y : ℝ) :=
  projection μ g χ (Y/(2*Real.pi))

/-- The sign is for an approach from the lower half-plane and the Fourier
test with positive angular frequency. -/
theorem lower_angular (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ) :
    (∀ Y : ℝ, Tendsto (fun e : ℝ => ∫ x : ℝ, osc Y x * χ x *
      (∫ a, g a / denom e a x ∂μ)) (𝓝[>] 0) (𝓝 (boundary μ g χ Y))) ∧
    ∀ n : ℕ, Tendsto (fun Y : ℝ => (Y:ℂ)^n *
      (boundary μ g χ Y + (2 * Real.pi * I) * ∫ a, osc Y a * χ a * g a ∂μ))
      atTop (𝓝 0) := by
  constructor
  · intro Y
    have hl := lower_limit χ hm hg (Y/(2*Real.pi))
    unfold tested at hl
    simpa only [angular_phase,boundary] using hl
  · intro n
    have hY : Tendsto (fun Y : ℝ => Y/(2*Real.pi)) atTop atTop :=
      (tendsto_div_const_atTop_of_pos (by positivity : (0:ℝ) < 2*Real.pi)).mpr tendsto_id
    have ht := ((error_rapid χ hm hg n).comp hY).const_mul ((2*(Real.pi:ℂ))^n)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards with Y
    simp only [Function.comp_apply,principal,boundary,angular_phase,K,neg_mul,sub_neg_eq_add]
    rw [← mul_assoc, ← mul_pow]
    have hs : 2 * (Real.pi:ℂ) * ((Y/(2*Real.pi) : ℝ) : ℂ) = Y := by
      have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
    rw [hs]

/-- The Cauchy transform of the exponentialTilt density at `x - i e`, multiplied back by
`exp (T (x - i e))`. -/
def cauchy (μ : Measure ℝ) (T : ℝ) (w : ℝ → ℂ) (x e : ℝ) :=
  Complex.exp ((T:ℂ)*(x-e*I)) * ∫ a, exponentialTilt T w a / denom e a x ∂μ

/-- Lower boundary value of the exponentialTilt Cauchy term in the transform of a
signed Laplace integral. For any compactly supported smooth test the
remainder after projection decays faster than every inverse power. -/
theorem tilted_localization (T : ℝ) {w χ : ℝ → ℂ} (hm : Measurable w)
    (hi : Integrable (exponentialTilt T w) μ)
    (hc : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ) :
    ∃ B : ℝ → ℂ, (∀ Y : ℝ,
      Tendsto (fun e : ℝ => ∫ x : ℝ, osc Y x * χ x * cauchy μ T w x e)
        (𝓝[>] 0) (𝓝 (B Y))) ∧
      ∀ n : ℕ, Tendsto (fun Y : ℝ => (Y:ℂ)^n *
        (B Y + (2*Real.pi*I) * ∫ a, osc Y a * χ a * w a ∂μ)) atTop (𝓝 0) := by
  let hT (x : ℝ) := Complex.exp ((T:ℂ)*x)
  have hχ : ContDiff ℝ ∞ (χ * hT) := hd.mul (show ContDiff ℝ ∞ hT by
    have hcast : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    unfold hT
    fun_prop)
  have hk : HasCompactSupport (χ * hT) := hc.mul_right
  let ψ := hk.toSchwartzMap hχ
  have hm' : Measurable (exponentialTilt T w) := by unfold exponentialTilt; fun_prop
  obtain ⟨hl,hr⟩ := lower_angular ψ hm' hi
  refine ⟨boundary μ (exponentialTilt T w) ψ, ?_, ?_⟩
  · intro Y
    have ht : Tendsto (fun e : ℝ => Complex.exp (-(T:ℂ)*(e*I)))
        (𝓝[>] 0) (𝓝 1) := by
      have h := (show Continuous (fun e : ℝ => Complex.exp (-(T:ℂ)*(e*I))) by fun_prop)
      simpa using ((h.continuousAt (x:=0)).continuousWithinAt (s := Ioi 0)).tendsto
    have h := ht.mul (hl Y)
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with e
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change _ * (osc Y x * (χ x * hT x) * _) = _
    rw [cauchy,mul_sub, sub_eq_add_neg,Complex.exp_add,← neg_mul]
    unfold hT
    ring
  · intro n
    apply (hr n).congr'
    filter_upwards with Y
    congr 3
    apply integral_congr_ae
    filter_upwards with a
    change osc Y a * (χ a * hT a) * exponentialTilt T w a = _
    have h : hT a * Complex.exp (-(T:ℂ)*a) = 1 := by
      unfold hT
      rw [← Complex.exp_add, neg_mul, add_neg_cancel,Complex.exp_zero]
    unfold exponentialTilt
    linear_combination (osc Y a * χ a * w a) * h

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.CauchyWindow
