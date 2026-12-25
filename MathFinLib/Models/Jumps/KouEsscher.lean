/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionEsscherProcess
public import MathFinLib.Models.Jumps.KouJumpDiffusion

/-!
# The Esscher measure of the Kou jump-diffusion

Kou's double-exponential jump law has the moment generating function
`p η₁ / (η₁ - u) + (1 - p) η₂ / (η₂ + u)` on `(-η₂, η₁)`. With jumps of both signs, `0 < p < 1`, it
tends to `+∞` at both ends, and `e^{u x}` is integrable exactly for `u ∈ (-η₂, η₁)`: the law is
steep. So the general Esscher theorem applies. For `η₁ > 1` and a positive jump rate there is, for
every interest rate, exactly one `θ` for which the Esscher measure with the density proportional to
`e^{θ X_T}` is a pricing measure for the stock `S₀ e^{X_t}`. A Gaussian part is not needed.

## Main results

* `tendsto_integral_exp_mul_kouJumpLaw_nhdsLT`, `tendsto_integral_exp_mul_kouJumpLaw_nhdsGT`: the
  moment generating function blows up at `η₁` and at `-η₂`.
* `integrable_exp_mul_kouJumpLaw_iff`: the exponential moments are finite exactly on `(-η₂, η₁)`.
* `JumpDiffusionProcess.isPricingMeasure_tilted_kou_iff`: which Esscher measures price the stock.
* `JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted_kou`: exactly one does.

## References

* [H. U. Gerber and E. S. W. Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]
* [S. G. Kou, *A jump-diffusion model for option pricing*][Kou2002]

## Tags

Kou jump-diffusion, double-exponential jumps, Esscher transform, steep moment generating function,
equivalent martingale measure, pricing measure, MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

variable {p η₁ η₂ : ℝ}

/-- **The moment generating function of Kou's jump law blows up at `η₁`**, if there are upward
jumps, `p > 0`. -/
theorem tendsto_integral_exp_mul_kouJumpLaw_nhdsLT (hp₀ : 0 < p) (hp₁ : p ≤ 1) (h₁ : 0 < η₁)
    (h₂ : 0 < η₂) :
    Tendsto (fun u ↦ ∫ x, rexp (u * x) ∂(kouJumpLaw p η₁ η₂)) (𝓝[<] η₁) atTop := by
  have hlt : -η₂ < η₁ := by linarith
  have hI : ∀ᶠ u in 𝓝[<] η₁, p * (η₁ / (η₁ - u)) + (1 - p) * (η₂ / (η₂ + u))
      = ∫ x, rexp (u * x) ∂(kouJumpLaw p η₁ η₂) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
    exact (integral_exp_mul_kouJumpLaw hp₀.le hp₁ h₁ h₂ hu.2 hu.1).2.symm
  refine Tendsto.congr' hI ?_
  have h0 : Tendsto (fun u ↦ η₁ - u) (𝓝[<] η₁) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦
      sub_pos.2 (show u < η₁ from hu)⟩
    have h := (continuous_sub_left η₁).tendsto η₁
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun u ↦ p * (η₁ / (η₁ - u))) (𝓝[<] η₁) atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop (mul_pos hp₀ h₁)).congr fun u ↦ ?_
    simp only [Function.comp_apply]
    ring
  have h4 : ContinuousAt (fun u ↦ (1 - p) * (η₂ / (η₂ + u))) η₁ :=
    continuousAt_const.mul (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by positivity : η₂ + η₁ ≠ 0))
  exact h3.atTop_add (h4.tendsto.mono_left nhdsWithin_le_nhds)

/-- **The moment generating function of Kou's jump law blows up at `-η₂`**, if there are downward
jumps, `p < 1`. -/
theorem tendsto_integral_exp_mul_kouJumpLaw_nhdsGT (hp₀ : 0 ≤ p) (hp₁ : p < 1) (h₁ : 0 < η₁)
    (h₂ : 0 < η₂) :
    Tendsto (fun u ↦ ∫ x, rexp (u * x) ∂(kouJumpLaw p η₁ η₂)) (𝓝[>] (-η₂)) atTop := by
  have hlt : -η₂ < η₁ := by linarith
  have hI : ∀ᶠ u in 𝓝[>] (-η₂), p * (η₁ / (η₁ - u)) + (1 - p) * (η₂ / (η₂ + u))
      = ∫ x, rexp (u * x) ∂(kouJumpLaw p η₁ η₂) := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
    exact (integral_exp_mul_kouJumpLaw hp₀ hp₁.le h₁ h₂ hu.2 hu.1).2.symm
  refine Tendsto.congr' hI ?_
  have h0 : Tendsto (fun u ↦ η₂ + u) (𝓝[>] (-η₂)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦
      show 0 < η₂ + u by linarith [show -η₂ < u from hu]⟩
    have h := (continuous_const_add η₂).tendsto (-η₂)
    rw [add_neg_cancel] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun u ↦ (1 - p) * (η₂ / (η₂ + u))) (𝓝[>] (-η₂)) atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop
      (mul_pos (sub_pos.2 hp₁) h₂)).congr fun u ↦ ?_
    simp only [Function.comp_apply]
    ring
  have h4 : ContinuousAt (fun u ↦ p * (η₁ / (η₁ - u))) (-η₂) :=
    continuousAt_const.mul (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (show η₁ - -η₂ ≠ 0 by linarith))
  exact (h4.tendsto.mono_left nhdsWithin_le_nhds).add_atTop h3

/-- **Kou's jump law has the exponential moment of order `u` exactly for `u ∈ (-η₂, η₁)`**, with
jumps of both signs. Outside, a finite moment would bound the moment generating function near the end
of the interval, where it blows up. -/
theorem integrable_exp_mul_kouJumpLaw_iff (hp₀ : 0 < p) (hp₁ : p < 1) (h₁ : 0 < η₁) (h₂ : 0 < η₂)
    {u : ℝ} :
    Integrable (fun x ↦ rexp (u * x)) (kouJumpLaw p η₁ η₂) ↔ u ∈ Ioo (-η₂) η₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (integral_exp_mul_kouJumpLaw hp₀.le hp₁.le h₁ h₂ h.2 h.1).1⟩
  have := isProbabilityMeasure_kouJumpLaw hp₀.le hp₁.le h₁ h₂
  have hb (v : ℝ) (hv : v ∈ Ioo (-η₂) η₁) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hvt : v = t * u) :
      ∫ x, rexp (v * x) ∂(kouJumpLaw p η₁ η₂)
        ≤ ∫ x, (1 + rexp (u * x)) ∂(kouJumpLaw p η₁ η₂) := by
    refine integral_mono (integral_exp_mul_kouJumpLaw hp₀.le hp₁.le h₁ h₂ hv.2 hv.1).1
      ((integrable_const 1).add h) fun x ↦ ?_
    dsimp only
    rw [hvt, mul_assoc]
    rcases le_total (u * x) 0 with hx | hx
    · have h3 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht₀ hx)
      linarith [Real.exp_pos (u * x)]
    · have h3 := Real.exp_le_exp.2 (mul_le_of_le_one_left hx ht₁)
      linarith
  set C := ∫ x, (1 + rexp (u * x)) ∂(kouJumpLaw p η₁ η₂)
  constructor
  · by_contra hu
    rw [not_lt] at hu
    have hu0 : u < 0 := by linarith
    obtain ⟨v, hv1, hv2⟩ := (((tendsto_integral_exp_mul_kouJumpLaw_nhdsGT hp₀.le hp₁ h₁
      h₂).eventually_gt_atTop C).and (Ioo_mem_nhdsGT (by linarith : -η₂ < 0))).exists
    refine (hb v ⟨hv2.1, hv2.2.trans h₁⟩ (v / u) (div_nonneg_of_nonpos hv2.2.le hu0.le)
      ((div_le_one_of_neg hu0).2 (hu.trans hv2.1.le)) (div_mul_cancel₀ v hu0.ne).symm).not_gt hv1
  · by_contra hu
    rw [not_lt] at hu
    have hu0 : 0 < u := h₁.trans_le hu
    obtain ⟨v, hv1, hv2⟩ := (((tendsto_integral_exp_mul_kouJumpLaw_nhdsLT hp₀ hp₁.le h₁
      h₂).eventually_gt_atTop C).and (Ioo_mem_nhdsLT h₁)).exists
    refine (hb v ⟨by linarith [hv2.1], hv2.2⟩ (v / u) (div_nonneg hv2.1.le hu0.le)
      ((div_le_one hu0).2 (hv2.2.le.trans hu)) (div_mul_cancel₀ v hu0.ne').symm).not_gt hv1

namespace JumpDiffusionProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {b σ S₀ : ℝ} {Λ : ℝ≥0}

/-- **Which Esscher measures price the stock in Kou's model.** Let the jumps be double exponential
with both signs, `Λ > 0`, `S₀ ≠ 0` and `T > 0`. The measure `P` tilted by `e^{θ X_T}` is a pricing
measure up to `T` for the stock `S₀ e^{X_t}` and the interest rate `r` if and only if
`θ ∈ (-η₂, η₁ - 1)` and `κ (1 + θ) - κ θ = r`. -/
theorem isPricingMeasure_tilted_kou_iff
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ (kouJumpLaw p η₁ η₂)) (hp₀ : 0 < p) (hp₁ : p < 1)
    (h₁ : 0 < η₁) (h₂ : 0 < η₂) (hΛ : 0 < Λ) (hS₀ : S₀ ≠ 0) (r : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (θ : ℝ) :
    (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) ↔
      θ ∈ Ioo (-η₂) (η₁ - 1) ∧
        jumpDiffusionExponent b σ Λ (kouJumpLaw p η₁ η₂) (1 + θ)
          - jumpDiffusionExponent b σ Λ (kouJumpLaw p η₁ η₂) θ = r := by
  have := isProbabilityMeasure_kouJumpLaw hp₀.le hp₁.le h₁ h₂
  have := h.isProbabilityMeasure
  have hI (u : ℝ) := integrable_exp_mul_kouJumpLaw_iff hp₀ hp₁ h₁ h₂ (u := u)
  constructor
  · intro hpm
    have hlaw := h.law 0 T zero_le
    rw [tsub_zero] at hlaw
    have h0 : ∀ᵐ ω ∂P, X T ω - X 0 ω = X T ω := h.zero.mono fun ω hω ↦ by simp [hω]
    have hν (u : ℝ) (hu : Integrable (fun ω ↦ rexp (u * X T ω)) P) :
        Integrable (fun x ↦ rexp (u * x)) (kouJumpLaw p η₁ η₂) := by
      refine integrable_exp_mul_of_jumpDiffusionIncrementLaw b σ hΛ hT ?_
      rw [← hlaw.map_eq, integrable_map_measure (by fun_prop) hlaw.aemeasurable]
      exact hu.congr (h0.mono fun ω hω ↦ by simp only [Function.comp_apply, hω])
    have hθP : Integrable (fun ω ↦ rexp (θ * X T ω)) P := by
      by_contra hc
      have := hpm.isProb
      rw [tilted_of_not_integrable hc] at this
      exact IsProbabilityMeasure.ne_zero (0 : Measure Ω) rfl
    have hθ := hν θ hθP
    have hθ1 : Integrable (fun x ↦ rexp ((1 + θ) * x)) (kouJumpLaw p η₁ η₂) := by
      refine hν _ ?_
      have h1 := (hpm.martingale ()).integrable T
      have hdefl : (h.market S₀ r).deflated () (min T T)
          = fun ω ↦ (S₀ * rexp (-(r * T))) * rexp (X T ω) := by
        ext ω
        simp only [min_self, Market.deflated, market, Real.exp_neg]
        ring
      rw [hdefl, integrable_const_mul_iff (mul_ne_zero hS₀ (Real.exp_pos _).ne').isUnit,
        integrable_tilted_iff hθP] at h1
      refine h1.congr (.of_forall fun ω ↦ ?_)
      simp only [smul_eq_mul, ← Real.exp_add]
      congr 1
      ring
    refine ⟨⟨((hI θ).1 hθ).1, ?_⟩, (h.isPricingMeasure_tilted_iff hS₀ hθ hθ1 hT).1 hpm⟩
    linarith [((hI _).1 hθ1).2]
  · rintro ⟨hθ, hr⟩
    exact (h.isPricingMeasure_tilted_iff hS₀ ((hI _).2 ⟨hθ.1, by linarith [hθ.2]⟩)
      ((hI _).2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hT).2 hr

/-- **Exactly one Esscher measure prices the stock in Kou's model.** Let the jumps be double
exponential with both signs, `η₁ > 1`, `Λ > 0`, `S₀ ≠ 0` and `T > 0`. For every interest rate `r`
there is exactly one `θ` for which `P` tilted by `e^{θ X_T}` is a pricing measure up to `T` for the
stock `S₀ e^{X_t}`. A Gaussian part is not needed. -/
theorem existsUnique_isPricingMeasure_tilted_kou
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ (kouJumpLaw p η₁ η₂)) (hp₀ : 0 < p) (hp₁ : p < 1)
    (h₁ : 1 < η₁) (h₂ : 0 < η₂) (hΛ : 0 < Λ) (hS₀ : S₀ ≠ 0) (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃! θ, (h.market S₀ r).IsPricingMeasure T (P.tilted fun ω ↦ θ * X T ω) := by
  have h₁' : 0 < η₁ := zero_lt_one.trans h₁
  simp only [h.isPricingMeasure_tilted_kou_iff hp₀ hp₁ h₁' h₂ hΛ hS₀ r hT]
  exact existsUnique_esscher_of_steep b σ r hΛ (α := -η₂) (β := η₁) (by linarith)
    (fun u hu ↦ (integrable_exp_mul_kouJumpLaw_iff hp₀ hp₁ h₁' h₂).2 hu)
    (tendsto_integral_exp_mul_kouJumpLaw_nhdsGT hp₀.le hp₁ h₁' h₂)
    (tendsto_integral_exp_mul_kouJumpLaw_nhdsLT hp₀ hp₁.le h₁' h₂)

end JumpDiffusionProcess

end MathFinLib
