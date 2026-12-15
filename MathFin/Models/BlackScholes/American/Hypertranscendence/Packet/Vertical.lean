/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data

/-! # Fourier inversion for polynomially weighted vertical Laplace transforms

For a test `χ` supported in `(0, ∞)`, the window `window U χ j` is the Fourier transform of
`iteratedDeriv j χ x * exp (U x)`. Integrating the Laplace transform `twoSidedLaplace w` along
  the vertical
line `Re z = U` against this window recovers the Fourier pairing `windowFourier w (iteratedDeriv
  j χ) y`
of the density, when `exponentialTilt U w` is integrable.

## Main definitions

* `window`: the Fourier transform of the exponentialTilt `j`-th derivative of a test.

## Main results

* `window_cont`, `window_rapid`: the window is continuous and integrable against every
  polynomial weight `(1 + |u|) ^ n`.
* `window_zero`: the window has integral zero.
* `window_deriv`: `window U χ (j + 1) u = (K u - U) * window U χ j u`.
* `window_lap`: the vertical Laplace integral against the window equals
  `windowFourier w (iteratedDeriv j χ) y`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier inversion, Laplace transform, vertical line, Schwartz function, MSC 44A10
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

/-- The Fourier transform of a exponentialTilt derivative of the test. -/
def window (U : ℝ) (χ : ℝ → ℂ) (j : ℕ) (u : ℝ) : ℂ :=
  𝓕 (fun x : ℝ => iteratedDeriv j χ x * Complex.exp ((U:ℂ)*x)) u

variable {χ : ℝ → ℂ} (hχ : Test (Ioi 0) χ) (U : ℝ) (j : ℕ)

include hχ in
private theorem window_test : Test (Ioi 0) (iteratedDeriv j χ) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hχ
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ⟨(contDiff_infty_iff_deriv.mp ih.smooth).2, ih.compact.deriv,
      tsupport_deriv_subset.trans ih.sub⟩

private def tiltedTest (hχ : Test (Ioi 0) χ) (U : ℝ) (j : ℕ) : SchwartzMap ℝ ℂ :=
  let H := window_test hχ j
  let p := fun x : ℝ => Complex.exp ((U:ℂ)*x)
  have ho : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  (H.compact.mul_right (f' := p)).toSchwartzMap (H.smooth.mul (by unfold p; fun_prop))

include hχ

theorem window_cont : Continuous (window U χ j) :=
  (𝓕 (tiltedTest hχ U j)).continuous

theorem window_rapid (n : ℕ) :
    Integrable (fun u => ‖window U χ j u‖ * (1 + |u|)^n) := by
  let ψ := 𝓕 (tiltedTest hχ U j)
  have hi : Integrable (fun u : ℝ => 2^(n-1) * (‖ψ u‖ + ‖u‖^n * ‖ψ u‖)) :=
    (ψ.integrable.norm.add (ψ.integrable_pow_mul volume n)).const_mul _
  change Integrable (fun u : ℝ => ‖ψ u‖ * (1 + |u|)^n)
  apply hi.mono' (show Continuous (fun u : ℝ => ‖ψ u‖ * (1 + |u|)^n) from
    ψ.continuous.norm.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖ψ u‖ * (1 + |u|)^n), Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (add_pow_le zero_le_one (abs_nonneg u) n)
    (norm_nonneg (ψ u))).trans_eq (by rw [one_pow]; ring)

theorem window_zero : (∫ u : ℝ, window U χ j u) = 0 := by
  have h0 : (0 : ℝ) ∉ tsupport (iteratedDeriv j χ) :=
    fun hm => (lt_irrefl (0:ℝ)) ((window_test hχ j).sub hm)
  have he := test_inverse (tiltedTest hχ U j) 0
  simp only [phase_eq_exp, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at he
  exact he.trans (show iteratedDeriv j χ 0 * Complex.exp ((U:ℂ)*(0:ℝ)) = 0 by
    rw [image_eq_zero_of_notMem_tsupport h0, zero_mul])

theorem window_deriv (u : ℝ) :
    window U χ (j+1) u = (CauchyWindow.K * u - (U : ℂ)) * window U χ j u := by
  let F := tiltedTest hχ U j
  let G := tiltedTest hχ U (j+1)
  have hd : deriv (F : ℝ → ℂ) = ⇑(G + (U:ℂ) • F) := by
    funext x
    have hdχ := (((window_test hχ j).smooth.differentiable
      (by simp)).differentiableAt (x := x)).hasDerivAt
    have he := (((hasDerivAt_id' x).ofReal_comp).const_mul (U:ℂ)).cexp
    refine (hdχ.mul he).deriv.trans ?_
    change deriv (iteratedDeriv j χ) x * Complex.exp ((U:ℂ)*x) +
        iteratedDeriv j χ x * (Complex.exp ((U:ℂ)*x) * (U*(↑(1:ℝ):ℂ))) =
      iteratedDeriv (j+1) χ x * Complex.exp ((U:ℂ)*x) +
        (U:ℂ) * (iteratedDeriv j χ x * Complex.exp ((U:ℂ)*x))
    rw [iteratedDeriv_succ, Complex.ofReal_one]
    ring
  have hi : Integrable (deriv (F : ℝ → ℂ)) := by rw [hd]; exact SchwartzMap.integrable _
  have h := congrFun (Real.fourier_deriv F.integrable (F.smooth'.differentiable (by simp)) hi) u
  rw [hd, ← SchwartzMap.fourier_coe, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    add_apply, smul_apply, smul_eq_mul] at h
  change (𝓕 G) u + (U:ℂ) * (𝓕 F) u = CauchyWindow.K * u * (𝓕 F) u at h
  change (𝓕 G) u = (CauchyWindow.K * u - (U:ℂ)) * (𝓕 F) u
  rw [sub_mul, eq_sub_iff_add_eq]
  exact h

/-- If `exponentialTilt U w` is integrable, integrating `twoSidedLaplace w` along the vertical
  line `Re z =
  U` against
the window gives `windowFourier w (iteratedDeriv j χ) y`, the oscillatory integral of the density
  against
the `j`-th derivative of the test. -/
theorem window_lap (y : ℝ) {w : ℝ → ℂ} (hw : Integrable (exponentialTilt U w)) :
    (∫ u : ℝ, window U χ j u * twoSidedLaplace w (U - CauchyWindow.K * ((y+u : ℝ):ℂ))) =
      windowFourier w (iteratedDeriv j χ) y := by
  let V := fun u x : ℝ => phase u x * window U χ j u * (phase y x * exponentialTilt U w x)
  have hi : Integrable (Function.uncurry V) (volume.prod volume) := by
    have hw₁ : Integrable (window U χ j) := (𝓕 (tiltedTest hχ U j)).integrable
    refine (hw₁.norm.mul_prod hw.norm).mono' ?_ ?_
    · have hc : Continuous (fun p : ℝ × ℝ =>
          phase p.1 p.2 * window U χ j p.1) :=
        phase_cont.mul ((window_cont hχ U j).comp continuous_fst)
      have hc' : Continuous (fun p : ℝ × ℝ => phase y p.2) :=
        phase_cont.comp (continuous_const.prodMk continuous_snd)
      exact hc.aestronglyMeasurable.mul (hc'.aestronglyMeasurable.mul
        hw.aestronglyMeasurable.comp_snd)
    · filter_upwards with p
      simp only [Function.uncurry, V, norm_mul, phase_norm, one_mul]
      exact le_rfl
  have h₁ (u : ℝ) : window U χ j u * twoSidedLaplace w (U - CauchyWindow.K * ((y+u : ℝ):ℂ)) =
      ∫ x, V u x := by
    unfold twoSidedLaplace
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have he : Complex.exp (-((U:ℂ) - CauchyWindow.K * ((y+u : ℝ):ℂ)) * x) =
        phase u x * phase y x * Complex.exp (-(U:ℂ)*x) := by
      simp only [phase_eq_exp]
      rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_add]
      congr 1
      ring
    rw [he]
    unfold V exponentialTilt
    ring
  have h₂ (x : ℝ) : (∫ u, V u x) = phase y x * iteratedDeriv j χ x * w x := by
    unfold V
    rw [integral_mul_const]
    have he : (∫ u : ℝ, phase u x * window U χ j u) =
        iteratedDeriv j χ x * Complex.exp ((U:ℂ)*x) := test_inverse (tiltedTest hχ U j) x
    rw [he, exponentialTilt, neg_mul, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  simp_rw [h₁]
  rw [integral_integral_swap hi]
  simp_rw [h₂]
  rfl

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
