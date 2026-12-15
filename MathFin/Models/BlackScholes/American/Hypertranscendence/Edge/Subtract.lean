/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Fourier
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.ModelReal
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.ModelBounds
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Root

/-!
# Two model tails remove the first and third half-powers

The model tails `t^(-3/2)` and `t^(-5/2)` on `[1, ∞)` have edge branches with germs
`A (w²) - 2 √π w` and `B (w²) + (4/3) √π w³`, with `A` and `B` entire. If `g` is integrable
with an edge branch of germ `S`, subtracting `edgeCoefficient S` times the first tail and a suitable
multiple of the second removes the `w` and `w³` terms, and the remainder has a `C²` Fourier
transform.

## Main definitions

* `edgeCoefficient A`: the leading coefficient `-A'(0) / (2 √π)`.
* `edgeRemainder g a b`: `g - a · edgeModel - b · edgeModel₂`.

## Main results

* `edge_models_fourier`: the edge branches of the two model tails.
* `edge_subtract`: for integrable `g` with `EdgeBranch g S`, some `d` makes the Fourier
  transform of `edgeRemainder g (edgeCoefficient S) d` a `C²` function.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Tauberian theorem, Fourier transform, square-root singularity, American put, MSC 44A10,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

private theorem edge_fourier_linear {g f : ℝ → ℂ} (hg : Integrable g)
    (hf : Integrable f) (c : ℂ) (y : ℝ) :
    𝓕 (fun t => g t - c * f t) y = 𝓕 g y - c * 𝓕 f y := by
  let E (t : ℝ) := Complex.exp (((-2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I)
  have hi {h : ℝ → ℂ} (hh : Integrable h) : Integrable (fun t => E t * h t) := by
    apply hh.norm.mono' ((show Continuous E by unfold E; fun_prop).aestronglyMeasurable.mul
      hh.aestronglyMeasurable)
    filter_upwards with t
    simp [E, Complex.norm_exp]
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub (hi hg) ((hi hf).const_mul c)]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem edge_models_fourier :
    ∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A univ ∧ AnalyticOnNhd ℂ B univ ∧
      EdgeBranch edgeModel (fun w => A (w^2) - 2 * Real.sqrt Real.pi * w) ∧
      EdgeBranch edgeModel₂ (fun w => B (w^2) + (4:ℂ)/3 * Real.sqrt Real.pi * w^3) := by
  obtain ⟨A,B,hA,hB,h⟩ := edge_models_real
  obtain ⟨m,i,b,_⟩ := edge_model_bounds
  obtain ⟨m',i',b',_⟩ := edge_model₂_bounds
  refine ⟨A,B,hA,hB,?_,?_⟩
  · apply edge_transfer m i b (fun t ht => by simp [edgeModel, show ¬1 ≤ t by linarith])
      zero_lt_one
    · intro z _ _
      exact ((hA _ trivial).comp (analyticAt_id.pow 2)).sub
        (analyticAt_const.mul analyticAt_id)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [show Complex.sqrt (x:ℂ) ^ 2 = x by simp only [Complex.sqrt, Complex.cpow_ofNat_inv_pow],
      Complex.sqrt_of_nonneg (by exact_mod_cast (show 0 ≤ x from le_of_lt hx))]
    exact (h x hx).1
  · apply edge_transfer m' i' b'
      (fun t ht => by simp [edgeModel₂,edgeModel, show ¬1 ≤ t by linarith]) zero_lt_one
    · intro z _ _
      exact ((hB _ trivial).comp (analyticAt_id.pow 2)).add
        (analyticAt_const.mul (analyticAt_id.pow 3))
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [show Complex.sqrt (x:ℂ) ^ 2 = x by simp only [Complex.sqrt, Complex.cpow_ofNat_inv_pow],
      Complex.sqrt_of_nonneg (by exact_mod_cast (show 0 ≤ x from le_of_lt hx))]
    exact (h x hx).2

/-- Leading coefficient `-A'(0) / (2 √π)` of the inverse transform at a square-root edge. -/
def edgeCoefficient (A : ℂ → ℂ) : ℂ :=
  -deriv A 0 / (2 * Real.sqrt Real.pi)

/-- The signal `g` with `a` times the first and `b` times the second model tail removed. -/
def edgeRemainder (g : ℝ → ℂ) (a b : ℂ) (t : ℝ) :=
  g t - a * edgeModel t - b * edgeModel₂ t

theorem edge_subtract {g : ℝ → ℂ} {S : ℂ → ℂ} (hi : Integrable g)
    (he : EdgeBranch g S) :
    ∃ d : ℂ, ContDiff ℝ 2 (𝓕 (edgeRemainder g (edgeCoefficient S) d)) := by
  obtain ⟨A,B,hA,hB,⟨_,h₁,k₁⟩,_,h₂,k₂⟩ := edge_models_fourier
  obtain ⟨c,e,rfl',hc⟩ := edge_root_cancel he.1
  subst c
  let a := edgeCoefficient S
  let d : ℂ := e / ((4:ℂ)/3 * Real.sqrt Real.pi)
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha : a * (2 * Real.sqrt Real.pi) = -deriv S 0 := div_mul_cancel₀ _ (by positivity)
  have hd : d * ((4:ℂ)/3 * Real.sqrt Real.pi) = e := div_mul_cancel₀ _ (by positivity)
  have hm := edge_model_bounds.2.1
  have hm' := edge_model₂_bounds.2.1
  have hrewrite : 𝓕 (edgeRemainder g a d) =
      fun y => 𝓕 g y - a * 𝓕 edgeModel y - d * 𝓕 edgeModel₂ y := by
    funext y
    exact (edge_fourier_linear (hi.sub (hm.const_mul a)) hm' d y).trans
      (congrArg (fun z => z - d * 𝓕 edgeModel₂ y) (edge_fourier_linear hi hm a y))
  refine ⟨d,?_⟩
  rw [hrewrite,contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    have hf : ContDiffAt ℝ 2 edgeFreq 0 := by
      have ho : ContDiffAt ℝ 2 (fun y : ℝ => (y : ℂ)) 0 :=
        Complex.ofRealCLM.contDiff.contDiffAt
      exact (contDiffAt_const.mul ho).mul contDiffAt_const
    have hA' : ContDiffAt ℝ 2 (fun y => a * A (edgeFreq y)) 0 :=
      contDiffAt_const.mul (((hA _ trivial).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ hf)
    have hB' : ContDiffAt ℝ 2 (fun y => d * B (edgeFreq y)) 0 :=
      contDiffAt_const.mul (((hB _ trivial).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ hf)
    apply ((hc.sub hA').sub hB').congr_of_eventuallyEq
    filter_upwards [he.2.1,h₁,h₂] with u hu hu₁ hu₂
    have hs : Complex.sqrt (edgeFreq u) ^ 2 = edgeFreq u := by
      simp only [Complex.sqrt, Complex.cpow_ofNat_inv_pow]
    rw [hu,hu₁,hu₂,hs]
    linear_combination (Complex.sqrt (edgeFreq u)) * ha - (Complex.sqrt (edgeFreq u))^3 * hd
  exact ((he.2.2 _ hy).sub (contDiffAt_const.mul (k₁ _ hy))).sub
    (contDiffAt_const.mul (k₂ _ hy))

end
end MathFin.BlackScholes.AmericanPut.Hyper
