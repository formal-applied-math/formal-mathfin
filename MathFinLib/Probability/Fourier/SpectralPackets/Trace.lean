/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.SpectralPackets.TraceBounds
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Monotonicity.Lemmas

/-! # Boundary trace with a local analytic multiplier

Let `χ` be a test supported in `s`, `w` a continuous density with `exponentialTilt D w`
  integrable, and
suppose `partialM f D` is entire. Multiply the continued transform `sheetM f w D` by a function
`P` that is analytic at each point of `s`, and pair it with `phase y · χ` along the line
`Im z = -e`. As `e → 0⁺` these pairings converge, and the limit differs from
`-K * windowFourier w (χ P) y` by a term that decays faster than any power of `y`.

## Main results

* `sheet_trace`: the lower boundary values `B y` exist, and for each `p ≥ 0`,
  `(1 + y) ^ p * (B y + K * windowFourier w (fun x => χ x * P x) y) → 0` as `y → ∞`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

boundary value, Cauchy transform, Fourier transform, rapid decay, analytic multiplier,
MSC 44A10, MSC 12H05
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory CauchyWindow
open scoped Topology ContDiff
noncomputable section

variable {s : Set ℝ} {χ f w : ℝ → ℂ} {D : ℝ}

private theorem kernel_cont (hw : Continuous w) (hi : Integrable (exponentialTilt D w))
    {e : ℝ} (he : 0 < e) :
    Continuous (fun x : ℝ => ∫ a : ℝ, exponentialTilt D w a / denom e a x) := by
  apply continuous_of_dominated (bound := fun a => ‖exponentialTilt D w a‖ / e)
  · intro x
    exact (show Continuous (fun a => exponentialTilt D w a / denom e a x) from
      Continuous.div (by unfold exponentialTilt; fun_prop) (by unfold denom; fun_prop)
        (fun a => denom_ne he a x)).aestronglyMeasurable
  · intro x
    filter_upwards with a
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) he (denom_lb he a x)
  · exact hi.norm.div_const e
  · filter_upwards with a
    exact Continuous.div continuous_const (by unfold denom; fun_prop)
      (fun x => denom_ne he a x)

/-- A pointwise bound by the parameter times an integrable envelope forces the integrals to zero. -/
theorem tendsto_integral_zero_of_norm_le_mul {F : ℝ → ℝ → ℂ} {B : ℝ → ℝ} (hi : Integrable B)
    (h : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x, ‖F e x‖ ≤ B x * e) :
    Tendsto (fun e => ∫ x, F e x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := hlim.const_mul (∫ x, B x)
  rw [mul_zero] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [h] with e he
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.mul_const e) (Eventually.of_forall he)

private theorem scale_rapid {R : ℝ → ℂ}
    (h : ∀ n : ℕ, Tendsto (fun Y : ℝ => (Y:ℂ)^n * R Y) atTop (𝓝 0)) (p : ℝ) :
    Tendsto (fun y : ℝ => (rayWeight p y : ℂ) * R (2*Real.pi*y)) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt p
  have hs : Tendsto (fun y : ℝ => 2*Real.pi*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < 2*Real.pi)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (tendsto_zero_iff_norm_tendsto_zero.mp ((h n).comp hs))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hy0 : 0 ≤ y := by linarith
  have hy1 : 1+y ≤ 2*Real.pi*y := by nlinarith [Real.pi_gt_three]
  simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_real, rayWeight,
    max_eq_left hy0, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + y) ^ p),
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi*y)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (1+y)^(n:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hn.le
    _ ≤ _ := by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) hy1 n

private theorem scale_phase (y x : ℝ) : osc (2*Real.pi*y) x = phase y x := by
  rw [← angular_phase, mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]

private theorem trace_angular (hχ : Test s χ) (hw : Continuous w)
    (hi : Integrable (exponentialTilt D w)) (he : AnalyticOnNhd ℂ (partialM f D) univ)
    (P : ℂ → ℂ) (hp : ∀ x ∈ s, AnalyticAt ℂ P (x:ℂ)) :
    ∃ B : ℝ → ℂ, (∀ Y : ℝ, Tendsto (fun e : ℝ =>
      ∫ x : ℝ, osc Y x * χ x * (P (x - e * Complex.I) *
        sheetM f w D (x - e * Complex.I))) (𝓝[>] 0) (𝓝 (B Y))) ∧
      ∀ n : ℕ, Tendsto (fun Y : ℝ => (Y:ℂ)^n *
        (B Y + K * ∫ x : ℝ, osc Y x * (χ x * P x) * w x)) atTop (𝓝 0) := by
  let E (e x : ℝ) := partialM f D (x - e * Complex.I)
  let H (z : ℂ) := Complex.exp ((D:ℂ)*z)
  have hH : Continuous H := by unfold H; fun_prop
  have hE : Continuous (Function.uncurry E) := by
    exact he.continuous.comp
      (show Continuous (fun p : ℝ × ℝ => (p.2:ℂ) - p.1 * Complex.I) by fun_prop)
  have hE0 : ContDiff ℝ ∞ (E 0) := by
    have ha : ContDiff ℂ ∞ (partialM f D) := he.contDiff
    simpa only [E,Complex.ofReal_zero,zero_mul,sub_zero,Function.comp_def] using
      (ha.restrict_scalars ℝ).comp (show ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) from
        Complex.ofRealCLM.contDiff)
  have ht := hχ.mul_analytic hp
  obtain ⟨B,hB,hBr⟩ :=
    localization D (μ := volume) hw.measurable hi ht.compact ht.smooth hE hE0
  refine ⟨B,?_,hBr⟩
  intro Y
  obtain ⟨A,hA,hF⟩ := traceRemainder_bound hχ hp Y he.continuous
  obtain ⟨C,hC,hG⟩ := traceRemainder_bound hχ hp Y hH
  have hreg := tendsto_integral_zero_of_norm_le_mul (F := traceRemainder Y χ P (partialM f D)) hA
    (hF.mono fun _ h => h.2)
  have hm : Measurable (exponentialTilt D w) :=
    (show Continuous (exponentialTilt D w) by unfold exponentialTilt; fun_prop).measurable
  have hsing := residual_zero (F := traceRemainder Y χ P H) hm hi hC
    (hG.mono fun _ h => ⟨h.1.measurable, h.2⟩)
  have h := ((hB Y).add hreg).add hsing
  rw [add_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hF,hG,self_mem_nhdsWithin] with e hFe hGe he0
  have he' : 0 < e := he0
  have hk := kernel_cont hw hi he'
  have hca : Continuous (fun x => cauchy volume D w x e) :=
    (hH.comp (show Continuous (fun x : ℝ => (x:ℂ) - e * Complex.I) by fun_prop)).mul hk
  have hec : Continuous (E e) := hE.comp (continuous_const.prodMk continuous_id)
  have ho := osc_cont Y
  have hbase :=
    ((ho.mul ht.smooth.continuous).mul (hec.add hca)).integrable_of_hasCompactSupport
    ((ht.compact.mul_left (f := osc Y)).mul_right
      (f' := fun x => E e x + cauchy volume D w x e)) (μ := volume)
  have hfi := hFe.1.integrable_of_hasCompactSupport
    (traceRemainder_compact hχ Y P (partialM f D) e) (μ := volume)
  have hgi := (hGe.1.mul hk).integrable_of_hasCompactSupport
    ((traceRemainder_compact hχ Y P H e).mul_right
      (f' := fun x => ∫ a : ℝ, exponentialTilt D w a / denom e a x)) (μ := volume)
  erw [← integral_add hbase hfi, ← integral_add (hbase.add hfi) hgi]
  apply integral_congr_ae
  filter_upwards with x
  rw [sheetM_cauchy]
  simp only [Pi.add_apply, Pi.mul_apply, E, H, traceRemainder, cauchy, exponentialTilt]
  ring

/-- Lower boundary values of the continued transform `sheetM f w D` multiplied by a function `P`
analytic at each point of the support set `s`. The limits `B y` exist as `e → 0⁺`, and
`B y + K * windowFourier w (χ P) y` decays faster than every power `(1 + y) ^ p`, `p ≥ 0`. -/
theorem sheet_trace (hχ : Test s χ) (hw : Continuous w)
    (hi : Integrable (exponentialTilt D w)) (he : AnalyticOnNhd ℂ (partialM f D) univ)
    (P : ℂ → ℂ) (hp : ∀ x ∈ s, AnalyticAt ℂ P (x:ℂ)) :
    ∃ B : ℝ → ℂ, (∀ y : ℝ, Tendsto (fun e : ℝ =>
      ∫ x : ℝ, phase y x * χ x * (P (x - e * Complex.I) *
        sheetM f w D (x - e * Complex.I))) (𝓝[>] 0) (𝓝 (B y))) ∧
      ∀ p : ℝ, 0 ≤ p → Tendsto (fun y => (rayWeight p y : ℂ) *
        (B y + K * windowFourier w (fun x => χ x * P x) y)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hBr⟩ := trace_angular hχ hw hi he P hp
  refine ⟨fun y => B (2*Real.pi*y), ?_, ?_⟩
  · intro y
    simpa only [scale_phase] using hB (2*Real.pi*y)
  · intro p _
    simpa only [scale_phase, windowFourier] using scale_rapid hBr p

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
