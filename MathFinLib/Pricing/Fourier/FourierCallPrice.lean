/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Fourier.ShiftedKernelInversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# The call price from the transform of the log price (Carr–Madan)

Several models have the transform `M(z) = 𝔼[e^{zX}]` of the log price `X` in closed form and no
closed form for its law. Carr and Madan (1999) price the call from the transform alone. As a
function of the log-strike `k` the call price `𝔼[(e^X − e^k)⁺]` does not decay as `k → −∞`, but
multiplied by `e^{ak}`, `a > 0`, it is integrable whenever `𝔼[e^{(1+a)X}] < ∞`, and its Fourier
transform is explicit. Inversion gives

  `𝔼[(e^X − e^k)⁺]
    = e^{−ak}/π · ∫_0^∞ Re(e^{−ivk} M(1 + a + iv) / (a² + a − v² + i(2a + 1)v)) dv`.

The moment `𝔼[e^{(1+a)X}] < ∞` is the only hypothesis. The law of `X` may have atoms and needs no
density: the damped call price is a continuous function of `k`, so the inversion holds at every
strike. The integrand is always integrable, because `|M(1 + a + iv)| ≤ 𝔼[e^{(1+a)X}]` and the
denominator `(a + iv)(1 + a + iv)` is at least `a² + v²` in modulus. Under the measure
`e^{(1+a)X} dQ` the damped call price is the correlation of the law of `X` with one fixed kernel,
the damped payoff `dampedCall a`, and the inversion is that of
`integral_comp_sub_eq_integral_charFun_mul`.

**The constant.** Over the whole line the constant is `1/(2π)`, and the integral is then real
(`ofReal_integral_max_exp_sub_exp`). Over the half-line it is `1/π`, and the real part is needed:
the integrand takes conjugate values at `v` and `−v` (`carrMadanIntegrand_neg`), so the half-line
integral of the integrand itself has in general a nonzero imaginary part. Carr and Madan print the
half-line form (their equation (5)) without the real part.

**A price that can vanish.** The second form takes the terminal price `S ≥ 0` in place of its
logarithm and the transform `𝔼[S^z]`, so that `S = 0` may have positive probability
(`integral_max_sub_eq_fourierCallPrice`).

## Main definitions

* `carrMadanIntegrand M a k v`: the integrand at frequency `v`.
* `fourierCallPrice M a k`: the undiscounted Fourier price at log-strike `k` with damping `a`. It is
  a call price when `M` is the transform of a terminal price with a finite moment of order `1 + a`
  and `a > 0`; for other `M` and `a` it is only the value of the formula.

## Main results

* `integrable_exp_mul_integral_max`: the damped call price is integrable in the log-strike.
* `integrable_carrMadanIntegrand`: the integrand is integrable for every law with the moment.
* `integral_max_exp_sub_exp_eq_fourierCallPrice`: the Carr–Madan formula at log-strike `k`, for any
  law of the log price.
* `integral_max_sub_eq_fourierCallPrice`: the formula for a nonnegative terminal price.
* `Market.price_europeanCall_eq_fourierCallPrice`: the price of the call contract under a
  money-market numéraire.

The jump diffusion is an instance (`Models/Jumps/JumpDiffusionMerton.lean`).

## References

* [P. Carr and D. Madan, *Option valuation using the fast Fourier transform*][CarrMadan1999], §3.1,
  equations (5)–(7)
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

Carr–Madan formula, Fourier inversion, option pricing, characteristic function, damped call price,
MSC 91G20, MSC 60E10, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate

/-! ### The damped call payoff -/

/-- The call payoff struck at `1`, damped by `e^{−(1+a)y}` in the log price `y`. The damped payoff
at log-strike `k` is a shift of it: `e^{ak}(e^x − e^k)⁺ = e^{(1+a)x} · dampedCall a (x − k)`
(`exp_mul_dampedCall_sub`). -/
noncomputable def dampedCall (a y : ℝ) : ℝ := Real.exp (-(1 + a) * y) * max (Real.exp y - 1) 0

/-- The damped call at log-strike `k` is a shift of the kernel:
`e^{(1+a)x} · dampedCall a (x − k) = e^{ak}(e^x − e^k)⁺`. -/
theorem exp_mul_dampedCall_sub (a x k : ℝ) :
    Real.exp ((1 + a) * x) * dampedCall a (x - k) =
      Real.exp (a * k) * max (Real.exp x - Real.exp k) 0 := by
  have h : Real.exp x - Real.exp k = Real.exp k * (Real.exp (x - k) - 1) := by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
  rw [h, ← mul_zero (Real.exp k), ← mul_max_of_nonneg _ _ (Real.exp_pos k).le,
    dampedCall, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- The damped call is continuous. -/
theorem continuous_dampedCall (a : ℝ) : Continuous (dampedCall a) := by
  unfold dampedCall
  fun_prop

/-- The damped call is the difference of two exponentials on `(0, ∞)` and vanishes elsewhere. -/
theorem ofReal_dampedCall (a : ℝ) : (fun y ↦ (dampedCall a y : ℂ)) = (Ioi 0).indicator
    fun y : ℝ ↦ Complex.exp (-a * y) - Complex.exp (-(1 + a) * y) := by
  funext y
  rcases lt_or_ge 0 y with hy | hy
  · rw [indicator_of_mem hy, dampedCall, max_eq_left (by simpa using hy.le), mul_sub,
      ← Real.exp_add, mul_one]
    push_cast
    congr 2
    ring
  · rw [indicator_of_notMem (by simpa using hy), dampedCall, max_eq_right (by simpa using hy),
      mul_zero, Complex.ofReal_zero]

/-- The damped call lies between `0` and `1`. -/
theorem norm_ofReal_dampedCall_le {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : ‖(dampedCall a y : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by unfold dampedCall; positivity), dampedCall]
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right (by simpa using hy), mul_zero]
    exact zero_le_one
  · rw [max_eq_left (by simpa using hy), mul_sub, ← Real.exp_add, mul_one]
    calc _ ≤ Real.exp (-(1 + a) * y + y) := sub_le_self _ (Real.exp_pos _).le
      _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)

/-- The damped call is integrable for `a > 0`. -/
theorem integrable_dampedCall {a : ℝ} (ha : 0 < a) :
    Integrable fun y ↦ (dampedCall a y : ℂ) := by
  rw [ofReal_dampedCall, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (by simpa using ha) 0).sub
    (integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0)

/-- **The transform of the damped call** is `1 / ((a + iv)(1 + a + iv))`. -/
theorem integral_exp_mul_dampedCall {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ∫ y : ℝ, Complex.exp (-(v * y * Complex.I)) * (dampedCall a y : ℂ) =
      ((a + v * Complex.I) * (1 + a + v * Complex.I))⁻¹ := by
  have h1 : (-(a + v * Complex.I)).re < 0 := by simpa using ha
  have h2 : (-(1 + a + v * Complex.I)).re < 0 := by simp; linarith
  have h1' : (a + v * Complex.I : ℂ) ≠ 0 := fun h ↦ by simp [h] at h1
  have h2' : (1 + a + v * Complex.I : ℂ) ≠ 0 := fun h ↦ by simp [h] at h2
  have he (y : ℝ) : Complex.exp (-(v * y * Complex.I)) * (dampedCall a y : ℂ) =
      (Ioi 0).indicator (fun y : ℝ ↦ Complex.exp (-(a + v * Complex.I) * y) -
        Complex.exp (-(1 + a + v * Complex.I) * y)) y := by
    rw [congrFun (ofReal_dampedCall a) y]
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hy, mul_sub, ← Complex.exp_add]
      congr 2 <;> ring
    · simp only [indicator_of_notMem hy, mul_zero]
  simp only [he]
  rw [integral_indicator measurableSet_Ioi, integral_sub (integrableOn_exp_mul_complex_Ioi h1 0)
    (integrableOn_exp_mul_complex_Ioi h2 0), integral_exp_mul_complex_Ioi h1,
    integral_exp_mul_complex_Ioi h2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- The transform of the damped call is at most `1 / (a² + v²)` in modulus. -/
theorem norm_inv_carrMadanDenom_le {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ‖((a + v * Complex.I) * (1 + a + v * Complex.I) : ℂ)⁻¹‖ ≤ (a ^ 2 + v ^ 2)⁻¹ := by
  have h1 : ‖(a + v * Complex.I : ℂ)‖ = √(a ^ 2 + v ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have h2 : ‖(1 + a + v * Complex.I : ℂ)‖ = √((1 + a) ^ 2 + v ^ 2) := by
    rw [Complex.norm_def, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_add_mul_I]
  rw [norm_inv, norm_mul, h1, h2]
  refine inv_anti₀ (by positivity) ?_
  calc a ^ 2 + v ^ 2 = √(a ^ 2 + v ^ 2) * √(a ^ 2 + v ^ 2) :=
        (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ _ := by gcongr; linarith

/-- The bound `1 / (a² + v²)` of the transform of the damped call is integrable. -/
theorem integrable_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable fun v : ℝ ↦ (a ^ 2 + v ^ 2)⁻¹ := by
  refine ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul
    (a ^ 2)⁻¹).congr (.of_forall fun v ↦ ?_)
  simp only
  field_simp

/-! ### The Fourier price -/

/-- The Carr–Madan integrand at frequency `v` for the call at log-strike `k` with damping `a`,
where `M z` stands for the transform `𝔼[S_T^z] = 𝔼[e^{zX}]` of the terminal price `S_T = e^X`:
`e^{−ivk} M(1 + a + iv) / (a² + a − v² + i(2a + 1)v)`. In terms of the characteristic function `φ`
of the log price, `M(1 + a + iv) = φ(v − (a + 1)i)`. -/
noncomputable def carrMadanIntegrand (M : ℂ → ℂ) (a k v : ℝ) : ℂ :=
  Complex.exp (-(v * k * Complex.I)) * M (1 + a + v * Complex.I) /
    (a ^ 2 + a - v ^ 2 + (2 * a + 1) * v * Complex.I)

/-- **The Fourier price** of the call at log-strike `k` with damping `a`, undiscounted:
`e^{−ak}/π · ∫_0^∞ Re(e^{−ivk} M(1 + a + iv) / (a² + a − v² + i(2a + 1)v)) dv`. -/
noncomputable def fourierCallPrice (M : ℂ → ℂ) (a k : ℝ) : ℝ :=
  Real.exp (-a * k) / Real.pi * ∫ v in Ioi 0, (carrMadanIntegrand M a k v).re

/-- The Carr–Madan denominator is the product `(a + iv)(1 + a + iv)`. -/
theorem carrMadanIntegrand_eq (M : ℂ → ℂ) (a k v : ℝ) :
    carrMadanIntegrand M a k v = Complex.exp (-(v * k * Complex.I)) *
      (M (1 + a + v * Complex.I) * ((a + v * Complex.I) * (1 + a + v * Complex.I))⁻¹) := by
  have h : (a ^ 2 + a - v ^ 2 + (2 * a + 1) * v * Complex.I : ℂ)
      = (a + v * Complex.I) * (1 + a + v * Complex.I) := by
    linear_combination -(v : ℂ) ^ 2 * Complex.I_sq
  rw [carrMadanIntegrand, h, div_eq_mul_inv, mul_assoc]

/-- The Fourier price depends on the transform only through its values on the line
`Re z = 1 + a`. -/
theorem fourierCallPrice_congr {M M' : ℂ → ℂ} {a : ℝ}
    (h : ∀ v : ℝ, M (1 + a + v * Complex.I) = M' (1 + a + v * Complex.I)) (k : ℝ) :
    fourierCallPrice M a k = fourierCallPrice M' a k := by
  simp only [fourierCallPrice, carrMadanIntegrand, h]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- The measure `e^{(1+a)X} dQ` carried to the line by `X`. It is finite when `e^{(1+a)X}` is
integrable, and its characteristic function is the transform of `X` on the line `Re z = 1 + a`. -/
private noncomputable def tiltedLaw (Q : Measure Ω) (X : Ω → ℝ) (a : ℝ) : Measure ℝ :=
  (Q.withDensity fun ω ↦ ENNReal.ofReal (Real.exp ((1 + a) * X ω))).map X

private theorem isFiniteMeasure_tiltedLaw {X : Ω → ℝ} {a : ℝ}
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) :
    IsFiniteMeasure (tiltedLaw Q X a) := by
  have := isFiniteMeasure_withDensity_ofReal hX.2
  unfold tiltedLaw
  infer_instance

private theorem integral_tiltedLaw {X : Ω → ℝ} {a : ℝ} (ha : 0 < 1 + a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ x, f x ∂tiltedLaw Q X a = ∫ ω, (Real.exp ((1 + a) * X ω) : ℂ) * f (X ω) ∂Q := by
  have hXm : AEMeasurable X Q :=
    Real.aemeasurable_of_aemeasurable_exp_mul ha.ne' hX.aemeasurable
  rw [tiltedLaw, integral_map (hXm.mono_ac (withDensity_absolutelyContinuous _ _))
    hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀
    hX.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]

private theorem charFun_tiltedLaw {X : Ω → ℝ} {a : ℝ} (ha : 0 < 1 + a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) (v : ℝ) :
    charFun (tiltedLaw Q X a) v = complexMGF X Q (1 + a + v * Complex.I) := by
  rw [charFun_apply_real, integral_tiltedLaw ha hX (by fun_prop), complexMGF]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Under the tilted law the shifted kernel has the mean `e^{ak} 𝔼[(e^X − e^k)⁺]`. -/
private theorem integral_dampedCall_tiltedLaw {X : Ω → ℝ} {a : ℝ} (ha : 0 < 1 + a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) (k : ℝ) :
    ∫ x, (dampedCall a (x - k) : ℂ) ∂tiltedLaw Q X a =
      ((Real.exp (a * k) * ∫ ω, max (Real.exp (X ω) - Real.exp k) 0 ∂Q : ℝ) : ℂ) := by
  have hc : Continuous fun x ↦ (dampedCall a (x - k) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_dampedCall a).comp (continuous_sub_right k))
  rw [integral_tiltedLaw ha hX hc]
  simp only [← Complex.ofReal_mul, exp_mul_dampedCall_sub]
  rw [integral_complex_ofReal, integral_const_mul]

/-- **The damped call price is integrable in the log-strike**: if `𝔼[e^{(1+a)X}] < ∞` for some
`a > 0`, then `k ↦ e^{ak} 𝔼[(e^X − e^k)⁺]` is integrable on `ℝ`. -/
theorem integrable_exp_mul_integral_max {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) :
    Integrable fun k ↦ Real.exp (a * k) * ∫ ω, max (Real.exp (X ω) - Real.exp k) 0 ∂Q := by
  have := isFiniteMeasure_tiltedLaw hX
  have h := (integrable_comp_sub_prod (m := tiltedLaw Q X a)
    (Complex.continuous_ofReal.comp (continuous_dampedCall a))
    (integrable_dampedCall ha)).integral_prod_left.re
  refine h.congr (.of_forall fun k ↦ ?_)
  exact congrArg Complex.re (integral_dampedCall_tiltedLaw (by linarith) hX k)

/-- The transform of the log price on the line `Re z = 1 + a`, times that of the damped call, is
integrable. -/
theorem integrable_complexMGF_mul_inv {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) :
    Integrable fun v : ℝ ↦ complexMGF X Q (1 + a + v * Complex.I) *
      ((a + v * Complex.I) * (1 + a + v * Complex.I))⁻¹ := by
  have := isFiniteMeasure_tiltedLaw hX
  have ha' : 0 < 1 + a := by linarith
  simp only [← charFun_tiltedLaw ha' hX]
  refine Integrable.bdd_mul (c := (tiltedLaw Q X a).real univ) ?_
    measurable_charFun.aestronglyMeasurable (.of_forall fun v ↦ norm_charFun_le v)
  exact (integrable_inv_sq_add_sq ha).mono' (by fun_prop)
    (.of_forall (norm_inv_carrMadanDenom_le ha))

/-- **The Carr–Madan integrand is integrable for every law**: if `𝔼[e^{(1+a)X}] < ∞` for some
`a > 0`, then `v ↦ e^{−ivk} 𝔼[e^{(1+a+iv)X}] / (a² + a − v² + i(2a + 1)v)` is integrable on `ℝ`.
The transform is bounded by `𝔼[e^{(1+a)X}]` and the denominator is at least `a² + v²`, so no
smoothness of the law, and no Gaussian part, is needed. -/
theorem integrable_carrMadanIntegrand {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) (k : ℝ) :
    Integrable (carrMadanIntegrand (complexMGF X Q) a k) := by
  simp only [funext (carrMadanIntegrand_eq (complexMGF X Q) a k)]
  refine (integrable_complexMGF_mul_inv ha hX).bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun v ↦ ?_)
  rw [← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact (Complex.norm_exp_ofReal_mul_I _).le

/-- **The call price from the transform of the log price, over the whole line.** If
`𝔼[e^{(1+a)X}] < ∞` for some `a > 0`, then for every log-strike `k`
`𝔼[(e^X − e^k)⁺] = e^{−ak}/(2π) · ∫_ℝ e^{−ivk} 𝔼[e^{(1+a+iv)X}] / (a² + a − v² + i(2a + 1)v) dv`,
an equality of complex numbers. The measure `Q` need not be a probability measure, and the law of
`X` may have atoms. -/
theorem ofReal_integral_max_exp_sub_exp {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) (k : ℝ) :
    ((∫ ω, max (Real.exp (X ω) - Real.exp k) 0 ∂Q : ℝ) : ℂ) =
      (Real.exp (-a * k) / (2 * Real.pi) : ℝ) *
        ∫ v : ℝ, carrMadanIntegrand (complexMGF X Q) a k v := by
  have := isFiniteMeasure_tiltedLaw hX
  have ha' : 0 < 1 + a := by linarith
  have hc : Continuous fun y ↦ (dampedCall a y : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_dampedCall a)
  have h := integral_comp_sub_eq_integral_charFun_mul (m := tiltedLaw Q X a) hc
    (norm_ofReal_dampedCall_le ha.le) (integrable_dampedCall ha)
    (by simpa only [charFun_tiltedLaw ha' hX, integral_exp_mul_dampedCall ha] using
      integrable_complexMGF_mul_inv ha hX) k
  simp only [charFun_tiltedLaw ha' hX, integral_exp_mul_dampedCall ha,
    ← carrMadanIntegrand_eq] at h
  rw [integral_dampedCall_tiltedLaw ha' hX] at h
  have he : Real.exp (-a * k) * Real.exp (a * k) = 1 := by
    rw [← Real.exp_add]; simp
  rw [div_eq_mul_inv, Complex.ofReal_mul, mul_assoc, ← h, ← Complex.ofReal_mul, ← mul_assoc, he,
    one_mul]

/-- The Carr–Madan integrand of a transform `𝔼[e^{zX}]` takes conjugate values at `v` and `−v`. -/
theorem carrMadanIntegrand_neg (X : Ω → ℝ) (Q : Measure Ω) (a k v : ℝ) :
    carrMadanIntegrand (complexMGF X Q) a k (-v) =
      conj (carrMadanIntegrand (complexMGF X Q) a k v) := by
  have hM : complexMGF X Q (1 + a + (-v : ℝ) * Complex.I) =
      conj (complexMGF X Q (1 + a + v * Complex.I)) := by
    rw [complexMGF, complexMGF, ← integral_conj]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [← Complex.exp_conj]
    simp
  rw [carrMadanIntegrand, carrMadanIntegrand, hM]
  simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_neg, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_one, Complex.ofReal_neg]
  congr 2 <;> ring_nf

/-- **The Carr–Madan formula for the call price.** If `𝔼[e^{(1+a)X}] < ∞` for some `a > 0`, then
for every log-strike `k`
`𝔼[(e^X − e^k)⁺]
  = e^{−ak}/π · ∫_0^∞ Re(e^{−ivk} 𝔼[e^{(1+a+iv)X}] / (a² + a − v² + i(2a + 1)v)) dv`.
The log price `X` may have any law with this moment, atoms included, `Q` need not be a probability
measure, and the integrand is integrable (`integrable_carrMadanIntegrand`). -/
theorem integral_max_exp_sub_exp_eq_fourierCallPrice {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : Integrable (fun ω ↦ Real.exp ((1 + a) * X ω)) Q) (k : ℝ) :
    ∫ ω, max (Real.exp (X ω) - Real.exp k) 0 ∂Q = fourierCallPrice (complexMGF X Q) a k := by
  have h := congrArg Complex.re (ofReal_integral_max_exp_sub_exp ha hX k)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  have hre : (∫ v, carrMadanIntegrand (complexMGF X Q) a k v).re =
      2 * ∫ v in Ioi 0, (carrMadanIntegrand (complexMGF X Q) a k v).re := by
    rw [← integral_comp_abs (f := fun v ↦ (carrMadanIntegrand (complexMGF X Q) a k v).re)]
    refine (integral_re (𝕜 := ℂ) (integrable_carrMadanIntegrand ha hX k)).symm.trans
      (integral_congr_ae (.of_forall fun v ↦ ?_))
    rcases abs_choice v with hv | hv <;> simp only [hv]
    · rfl
    · rw [carrMadanIntegrand_neg, Complex.conj_re]
      rfl
  rw [h, hre, fourierCallPrice]
  field_simp

/-! ### Terminal prices that may vanish, and the market price -/

/-- **The Carr–Madan formula for a nonnegative terminal price.** If `S ≥ 0` almost everywhere and
`𝔼[S^{1+a}] < ∞` for some `a > 0`, then for every strike `K > 0`
`𝔼[(S − K)⁺] = K^{−a}/π
  · ∫_0^∞ Re(e^{−iv log K} 𝔼[S^{1+a+iv}] / (a² + a − v² + i(2a + 1)v)) dv`.
The price may vanish with positive probability, as after a default: `0^z = 0` on the line
`Re z = 1 + a`, so the event `{S = 0}` contributes to neither side. -/
theorem integral_max_sub_eq_fourierCallPrice {S : Ω → ℝ} (hS : ∀ᵐ ω ∂Q, 0 ≤ S ω) {a : ℝ}
    (ha : 0 < a) (hint : Integrable (fun ω ↦ S ω ^ (1 + a)) Q) {K : ℝ} (hK : 0 < K) :
    ∫ ω, max (S ω - K) 0 ∂Q =
      fourierCallPrice (fun z ↦ ∫ ω, (S ω : ℂ) ^ z ∂Q) a (Real.log K) := by
  have ha' : 0 < 1 + a := by linarith
  have hSm : AEMeasurable S Q := by
    refine (hint.aemeasurable.pow_const (1 + a)⁻¹).congr (hS.mono fun ω hω ↦ ?_)
    exact Real.rpow_rpow_inv hω ha'.ne'
  set A := {ω | 0 < S ω}
  have hA : NullMeasurableSet A Q := hSm.nullMeasurableSet_preimage measurableSet_Ioi
  have h0 : ∀ᵐ ω ∂Q, ω ∉ A → S ω = 0 := hS.mono fun ω hω hA ↦ le_antisymm (not_lt.1 hA) hω
  have hX : Integrable (fun ω ↦ Real.exp ((1 + a) * Real.log (S ω))) (Q.restrict A) := by
    refine (hint.restrict (s := A)).congr ((ae_restrict_iff'₀ hA).2 (.of_forall fun ω hω ↦ ?_))
    simp only
    rw [Real.rpow_def_of_pos hω, mul_comm]
  have h := integral_max_exp_sub_exp_eq_fourierCallPrice ha hX (Real.log K)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := A)
    (h0.mono fun ω h hω ↦ by rw [h hω]; simpa using hK.le)]
  refine (setIntegral_congr_fun₀ hA fun ω hω ↦ ?_).trans
    (h.trans (fourierCallPrice_congr (fun v ↦ ?_) _))
  · simp only [Real.exp_log hω, Real.exp_log hK]
  · have hz : (1 + a + v * Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [complexMGF, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := A)
      (h0.mono fun ω h hω ↦ by rw [h hω, Complex.ofReal_zero, Complex.zero_cpow hz])]
    refine setIntegral_congr_fun₀ hA fun ω hω ↦ ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt hω)),
      Complex.ofReal_log (le_of_lt hω), mul_comm]

/-- **The call price in a money-market numéraire from the transform of the terminal price.** If the
numéraire is `e^{rt}`, the asset at `T` is nonnegative `Q`-almost everywhere and
`𝔼_Q[S_T^{1+a}] < ∞` for some `a > 0`, the call struck at `K > 0` is worth
`e^{−rT} K^{−a}/π · ∫_0^∞ Re(e^{−iv log K} 𝔼_Q[S_T^{1+a+iv}] / (a² + a − v² + i(2a + 1)v)) dv`.
As for `Market.price_europeanCall_of_numeraire_exp`, `Q` may be any measure; the value is an
arbitrage-free price when `Q` is a pricing measure. -/
theorem Market.price_europeanCall_eq_fourierCallPrice {M : Market Unit Ω} {r : ℝ}
    (hN : M.IsMoneyMarket r) {T : NNReal} (hS : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) {a : ℝ} (ha : 0 < a)
    (hint : Integrable (fun ω ↦ M.asset () T ω ^ (1 + a)) Q) {K : ℝ} (hK : 0 < K) :
    M.price Q (Contracts.europeanCall K T) = Real.exp (-r * T) *
      fourierCallPrice (fun z ↦ ∫ ω, (M.asset () T ω : ℂ) ^ z ∂Q) a (Real.log K) := by
  rw [Market.price_europeanCall_of_numeraire_exp hN, integral_max_sub_eq_fourierCallPrice hS ha
    hint hK]

end MathFinLib
