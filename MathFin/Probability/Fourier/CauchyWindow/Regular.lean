/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Probability.Fourier.CauchyWindow.Angular

/-!
# Smooth contributions and regularized Cauchy kernels

A smooth compactly supported function tested against `exp (i Y x)` decays faster than any
power of `Y`. Multipliers whose size is bounded by the regularization times an integrable
envelope do not contribute to the boundary limit of a Cauchy transform. Together with
`tilted_localization`, this localizes a full transform: a regular term continuous in
`(e, x)` and smooth on the real line, plus a exponentialTilt Cauchy term.

## Main results

* `CauchyWindow.schwartz_rapid`, `CauchyWindow.regular_rapid`: rapid decay of tested smooth
  functions.
* `CauchyWindow.residual_zero`: a multiplier bounded by `e` times an integrable envelope
  contributes `0` in the limit `e → 0⁺`.
* `CauchyWindow.localization`: boundary values and rapid decay of the remainder for the sum
  of a regular term and the exponentialTilt Cauchy term.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Cauchy transform, Fourier transform, boundary value, rapid decay, MSC 44A10, MSC 35R35
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.CauchyWindow
open Filter Set MeasureTheory Complex
open scoped FourierTransform Topology ContDiff
noncomputable section

theorem schwartz_rapid (ψ : SchwartzMap ℝ ℂ) (n : ℕ) :
    Tendsto (fun Y : ℝ => (Y:ℂ)^n * ∫ x, osc Y x * ψ x) atTop (𝓝 0) := by
  let p := 2 * Real.pi
  have hp : 0 < p := by unfold p; positivity
  let C := SchwartzMap.seminorm ℝ (n+1) 0 (𝓕 ψ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_const_nhds (x := p^(n+1) * C) |>.div_atTop
      (tendsto_id : Tendsto (fun Y : ℝ => Y) atTop atTop))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hY
  have hφ : (∫ x, osc Y x * ψ x) = (𝓕 ψ) (-(Y/p)) := by
    change _ = 𝓕 (ψ : ℝ → ℂ) (-(Y/p))
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [← angular_phase,phase_eq_exp,K,smul_eq_mul]
    unfold p
    push_cast
    ring_nf
  rw [hφ,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hY.le]
  have hc : ‖-(Y/p)‖^(n+1) * ‖(𝓕 ψ) (-(Y/p))‖ ≤ C :=
    SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 ψ) (n+1) (-(Y/p))
  rw [norm_neg,Real.norm_of_nonneg (div_pos hY hp).le,div_pow,div_mul_eq_mul_div] at hc
  apply (le_div_iff₀ hY).mpr
  convert (div_le_iff₀ (pow_pos hp _)).mp hc using 1 <;> ring

theorem regular_rapid {χ : ℝ → ℂ} (hc : HasCompactSupport χ)
    (hd : ContDiff ℝ ∞ χ) {E : ℝ → ℂ} (he : ContDiff ℝ ∞ E) (n : ℕ) :
    Tendsto (fun Y : ℝ => (Y:ℂ)^n * ∫ x, osc Y x * χ x * E x) atTop (𝓝 0) := by
  have hk : HasCompactSupport (χ * E) := hc.mul_right
  simp_rw [mul_assoc]
  exact schwartz_rapid (hk.toSchwartzMap (hd.mul he)) n

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ}

/-- Replacing an analytic multiplier by its value on the real axis costs
nothing in the boundary limit. The error test is allowed to depend on the
regularization, provided its norm is bounded by the regularization times a
fixed integrable envelope. This works even if the source has atoms. -/
theorem residual_zero (hm : Measurable g) (hg : Integrable g μ)
    {F : ℝ → ℝ → ℂ} {B : ℝ → ℝ} (hi : Integrable B)
    (h : ∀ᶠ e in 𝓝[>] (0:ℝ), Measurable (F e) ∧ ∀ x, ‖F e x‖ ≤ B x * e) :
    Tendsto (fun e : ℝ => ∫ x : ℝ, F e x * ∫ a, g a / denom e a x ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  let H := fun e (p : ℝ × ℝ) => F e p.2 * (g p.1 / denom e p.1 p.2)
  have hb : ∀ᶠ e in 𝓝[>] (0:ℝ), AEStronglyMeasurable (H e) (μ.prod volume) ∧
      ∀ᵐ p ∂μ.prod volume, ‖H e p‖ ≤ ‖g p.1‖ * B p.2 := by
    filter_upwards [h,self_mem_nhdsWithin] with e he he'
    have he0 : 0 < e := he'
    have hmF := he.1
    refine ⟨(show Measurable (H e) by unfold H denom; fun_prop).aestronglyMeasurable, ?_⟩
    filter_upwards with p
    have h0 : 0 ≤ B p.2 := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (he.2 p.2)) he0
    unfold H
    rw [norm_mul,norm_div]
    calc
      _ ≤ (B p.2 * e) * (‖g p.1‖ / e) :=
        mul_le_mul (he.2 _) (div_le_div_of_nonneg_left (norm_nonneg _) he0 (denom_lb he0 _ _))
          (by positivity) (by positivity)
      _ = _ := by field_simp
  have ha : ∀ᵐ p : ℝ × ℝ ∂μ.prod volume, p.1 ≠ p.2 := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards with a
    rw [ae_iff]
    simp only [not_not]
    rw [show {x : ℝ | a = x} = {a} by ext x; simp [eq_comm]]
    exact measure_singleton a
  have hl : ∀ᵐ p ∂μ.prod volume, Tendsto (fun e => H e p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    filter_upwards [ha] with p hp
    have ht : Tendsto (fun e => F e p.2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hl' : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have he := hl'.const_mul (B p.2)
      rw [mul_zero] at he
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (h.mono fun _ h' => h'.2 _) he
    have hd : Continuous (fun e => denom e p.1 p.2) := by unfold denom; fun_prop
    have h0 : denom 0 p.1 p.2 ≠ 0 := by simp [denom,sub_eq_zero,hp]
    simpa only [H,zero_mul,Pi.div_apply] using ht.mul (tendsto_const_nhds (x := g p.1) |>.div
      (hd.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto h0)
  have hint := hg.norm.mul_prod hi
  have ht := tendsto_integral_filter_of_dominated_convergence (F := H)
    _ (hb.mono fun _ q => q.1) (hb.mono fun _ q => q.2) hint hl
  simp only [integral_zero] at ht
  apply ht.congr'
  filter_upwards [hb] with e he
  rw [integral_prod_symm _ (hint.mono' he.1 he.2)]
  simp only [H,integral_const_mul]

theorem osc_norm (Y x : ℝ) : ‖osc Y x‖ = 1 := by
  rw [← angular_phase,phase_norm]

private theorem integrable_pair (hm : Measurable g) (hg : Integrable g μ)
    {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f)
    {e : ℝ} (he : 0 < e) :
    Integrable (fun x => f x * ∫ a, g a / denom e a x ∂μ) := by
  let H := fun p : ℝ × ℝ => f p.1 * (g p.2 / denom e p.2 p.1)
  have hH : Integrable H (volume.prod μ) := by
    apply (hi.norm.mul_prod (hg.norm.div_const e)).mono'
    · exact (show Measurable H by unfold H denom; fun_prop).aestronglyMeasurable
    filter_upwards with p
    simp only [H,norm_mul,norm_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (norm_nonneg _) he (denom_lb he _ _)) (norm_nonneg _)
  simpa only [H,integral_const_mul] using hH.integral_prod_left

private theorem regular_limit {E : ℝ → ℝ → ℂ} {χ : ℝ → ℂ}
    (hχ : HasCompactSupport χ) (hc : Continuous χ)
    (he : Continuous (Function.uncurry E)) (Y : ℝ) :
    Tendsto (fun e => ∫ x : ℝ, osc Y x * χ x * E e x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, osc Y x * χ x * E 0 x)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b:=1)).prod
    (show IsCompact (tsupport χ) from hχ) |>.exists_bound_of_continuousOn he.continuousOn
  have hE (e : ℝ) : Continuous (E e) := he.comp (continuous_const.prodMk continuous_id)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖χ x‖*C)
  · exact Eventually.of_forall fun e =>
      (show Continuous (fun x => osc Y x * χ x * E e x) by
        simp_rw [osc_eq_exp]; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e he0 he1
    filter_upwards with x
    rw [norm_mul,norm_mul,osc_norm,one_mul]
    by_cases hx : χ x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left
        (hC (e,x) ⟨⟨le_of_lt he0,le_of_lt he1⟩,subset_tsupport χ hx⟩) (norm_nonneg _)
  · exact (hc.integrable_of_hasCompactSupport hχ).norm.mul_const _
  · filter_upwards with x
    have hE' : Continuous (fun e => E e x) := he.comp (continuous_id.prodMk continuous_const)
    exact (continuous_const.mul hE').continuousWithinAt

/-- Localization of the full transform. E e x is the regular term at x−i e,
e.g. an entire finite-time transform. Only continuity in (e,x) and smoothness
on the real line are required for E. -/
theorem localization (T : ℝ) {w χ : ℝ → ℂ} (hm : Measurable w)
    (hi : Integrable (exponentialTilt T w) μ)
    (hc : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ)
    {E : ℝ → ℝ → ℂ} (he : Continuous (Function.uncurry E)) (hs : ContDiff ℝ ∞ (E 0)) :
    ∃ B : ℝ → ℂ, (∀ Y : ℝ, Tendsto (fun e : ℝ =>
      ∫ x : ℝ, osc Y x * χ x * (E e x + cauchy μ T w x e))
        (𝓝[>] 0) (𝓝 (B Y))) ∧
      ∀ n : ℕ, Tendsto (fun Y : ℝ => (Y:ℂ)^n *
        (B Y + (2*Real.pi*I) * ∫ a, osc Y a * χ a * w a ∂μ)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := tilted_localization T hm hi hc hd
  refine ⟨fun Y => (∫ x : ℝ, osc Y x * χ x * E 0 x) + B Y, ?_, ?_⟩
  · intro Y
    apply ((regular_limit hc hd.continuous he Y).add (hB Y)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he'
    have hE : Continuous (E e) := he.comp (continuous_const.prodMk continuous_id)
    have hφ : Continuous (fun x => osc Y x * χ x) := by
      simp_rw [osc_eq_exp]
      exact Continuous.mul (by fun_prop) hd.continuous
    have hk : HasCompactSupport (fun x => osc Y x * χ x) :=
      hc.mul_left (f := osc Y)
    have hri : Integrable (fun x => osc Y x * χ x * E e x) :=
      (hφ.mul hE).integrable_of_hasCompactSupport (hk.mul_right (f' := E e))
    have hci : Integrable (fun x => osc Y x * χ x * cauchy μ T w x e) := by
      let d := fun x : ℝ => Complex.exp ((T:ℂ)*(x-e*I))
      have hc' : Continuous d := by unfold d; fun_prop
      have hm' : Measurable (exponentialTilt T w) := by unfold exponentialTilt; fun_prop
      have h1 := integrable_pair hm' hi (hφ.mul hc').measurable
        ((hφ.mul hc').integrable_of_hasCompactSupport (hk.mul_right (f' := d)))
        (show 0 < e from he')
      simp only [cauchy, ← mul_assoc]
      exact h1
    simp only [mul_add]
    rw [integral_add hri hci]
  · intro n
    have h := (regular_rapid hc hd hs n).add (hb n)
    rw [add_zero] at h
    exact h.congr' (Eventually.of_forall fun Y => by ring)

end
end MathFin.BlackScholes.AmericanPut.Hyper.CauchyWindow
