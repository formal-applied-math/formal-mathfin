/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Subtract
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Test
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Weight
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Smooth
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Squeeze

/-!
# Recovery of the leading coefficient from local averages

Let `g` be integrable with `(1 + t⁺)^(3/2) ‖g t‖ ≤ C` and an edge branch with germ `A`.
Averaging the weighted signal `(1 + t⁺)^(3/2) g` against the Fourier transform of a smooth
compactly supported `χ` with total mass one gives local averages that tend to
`edgeCoefficient A = -A'(0) / (2 √π)`. For a nonnegative antitone `f` on `(0, ∞)`, a one-sided
comparison upgrades this to a pointwise limit.

## Main results

* `edge_averages`: the local averages of the weighted signal tend to `edgeCoefficient A`.
* `edge_tauberian`: if `f ≥ 0` is antitone on `(0, ∞)`, `ρ > 0`, and `g = edgeSignal ρ f`
  satisfies the hypotheses above, then `(1 + t)^(3/2) exp (ρ t) f t → Re (edgeCoefficient A)` as
  `t → ∞`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Tauberian theorem, square-root singularity, Fourier transform, American put, MSC 44A10,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

variable {C M : ℝ} {g f χ : ℝ → ℂ}

private theorem edge_sub_bound (hg : ∀ t, edgeWeight t * ‖g t‖ ≤ C)
    (hf : ∀ t, edgeWeight t * ‖f t‖ ≤ M) (a : ℂ) (t : ℝ) :
    edgeWeight t * ‖g t - a * f t‖ ≤ C + ‖a‖ * M := by
  have hp : 0 ≤ edgeWeight t := Real.rpow_nonneg
    (by linarith [le_max_right t (0:ℝ)] : 0 ≤ 1 + max t 0) _
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp).trans
  rw [mul_add,norm_mul, mul_left_comm _ ‖a‖]
  exact add_le_add (hg _) (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))

private def edgeMean (χ g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, (edgeWeight (t-u) : ℂ) * g (t-u) * (𝓕 χ) u

private theorem edge_mean_sub (hg : Measurable g) (hf : Measurable f)
    (bg : ∀ t, edgeWeight t * ‖g t‖ ≤ C)
    (bf : ∀ t, edgeWeight t * ‖f t‖ ≤ M)
    (hs : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ) (a : ℂ) (t : ℝ) :
    edgeMean χ (fun v => g v - a * f v) t =
      edgeMean χ g t - a * edgeMean χ f t := by
  unfold edgeMean
  rw [← integral_const_mul,← integral_sub (edge_convolution_integrable hg bg hs hd t)
      ((edge_convolution_integrable hf bf hs hd t).const_mul a)]
  apply integral_congr_ae
  filter_upwards with u
  ring

private theorem edge_mean_model (hg : Measurable g) (bg : ∀ t, edgeWeight t * ‖g t‖ ≤ C)
    (hs : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ)
    {a : ℂ} (hl : Tendsto (fun t : ℝ => (edgeWeight t : ℂ) * g t) atTop (𝓝 a))
    (hm : (∫ u, 𝓕 χ u) = 1) : Tendsto (edgeMean χ g) atTop (𝓝 a) := by
  let U := fun (t u : ℝ) => (edgeWeight (t-u) : ℂ) * g (t-u) * (𝓕 χ) u
  have hi : Integrable (𝓕 χ) := (𝓕 (hs.toSchwartzMap hd)).integrable
  have hb (t u : ℝ) : ‖U t u‖ ≤ C * ‖𝓕 χ u‖ := by
    have hp : 0 ≤ edgeWeight (t-u) := Real.rpow_nonneg
      (by linarith [le_max_right (t-u) (0:ℝ)] : 0 ≤ 1 + max (t-u) 0) _
    simp only [U,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (bg _) (norm_nonneg _)
  have ht (u : ℝ) : Tendsto (fun t : ℝ => t-u) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-u)
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have h := tendsto_integral_filter_of_dominated_convergence (F := U)
    (f := fun u => a * 𝓕 χ u) (l := atTop) (fun u => C * ‖𝓕 χ u‖)
    (Eventually.of_forall fun t => (edge_convolution_integrable hg bg hs hd t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t))
    (hi.norm.const_mul C) (Eventually.of_forall fun u => (hl.comp (ht u)).mul_const (𝓕 χ u))
  rwa [integral_const_mul,hm,mul_one] at h

theorem edge_averages {A : ℂ → ℂ} (hm : Measurable g) (hi : Integrable g)
    (hb : ∀ t, edgeWeight t * ‖g t‖ ≤ C) (ha : EdgeBranch g A)
    (hs : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ) (hχ : (∫ u, 𝓕 χ u) = 1) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, (edgeWeight (t-u) : ℂ) * g (t-u) * (𝓕 χ) u)
      atTop (𝓝 (edgeCoefficient A)) := by
  obtain ⟨d,hcd⟩ := edge_subtract hi ha
  let a := edgeCoefficient A
  let R := edgeRemainder g a d
  obtain ⟨m₁,i₁,b₁,l₁⟩ := edge_model_bounds
  obtain ⟨m₂,i₂,b₂,l₂⟩ := edge_model₂_bounds
  have hiR : Integrable R := (hi.sub (i₁.const_mul a)).sub (i₂.const_mul d)
  have hm' : Measurable (fun t => g t - a * edgeModel t) :=
    hm.sub (measurable_const.mul m₁)
  have hmR : Measurable R := hm'.sub (measurable_const.mul m₂)
  have hb' := edge_sub_bound hb b₁ a
  have hbR := edge_sub_bound hb' b₂ d
  have h₀ : Tendsto (edgeMean χ R) atTop (𝓝 0) :=
    edge_weighted hmR hbR hs hd (edge_smooth hiR hcd hs hd)
  have h₁ := edge_mean_model m₁ b₁ hs hd l₁ hχ
  have h₂ := edge_mean_model m₂ b₂ hs hd l₂ hχ
  have hl := (h₀.add (h₂.const_mul d)).add (h₁.const_mul a)
  rw [mul_zero, add_zero, mul_one,zero_add] at hl
  apply hl.congr'
  filter_upwards with t
  change edgeMean χ R t + d * edgeMean χ edgeModel₂ t + a * edgeMean χ edgeModel t =
    edgeMean χ g t
  rw [show R = fun s => g s - a * edgeModel s - d * edgeModel₂ s from rfl,
    edge_mean_sub hm' m₂ hb' b₂ hs hd,sub_add_cancel,edge_mean_sub hm m₁ hb b₁ hs hd,
    sub_add_cancel]

/-- For `f ≥ 0` antitone and measurable on `(0, ∞)` and `ρ > 0`, if the scaled ray
`edgeSignal ρ f` is integrable, bounded by `C / (1 + t⁺)^(3/2)`, and has an edge branch with germ
`A`, then `(1 + t⁺)^(3/2) exp (ρ t) f t` tends to `Re (edgeCoefficient A)`. -/
theorem edge_tauberian {A : ℂ → ℂ} {ρ : ℝ} {f : ℝ → ℝ}
    (hr : 0 < ρ) (hf : AntitoneOn f (Ioi 0)) (hm : Measurable f)
    (hp : ∀ t, 0 < t → 0 ≤ f t) (hb : ∀ t, edgeWeight t * ‖edgeSignal ρ f t‖ ≤ C)
    (hi : Integrable (edgeSignal ρ f)) (ha : EdgeBranch (edgeSignal ρ f) A) :
    Tendsto (fun t => edgeWeight t * (edgeSignal ρ f t).re) atTop
      (𝓝 (edgeCoefficient A).re) := by
  apply edge_squeeze hr hf hm hp hb
  intro a b ε hab he
  obtain ⟨χ,K,hs,hd,hf',hK,iK,i₁,hε⟩ := edge_test hab he
  refine ⟨K,hK,iK,i₁,hε,?_⟩
  have hχ : (∫ u, 𝓕 χ u) = 1 := by
    rw [funext hf',integral_complex_ofReal,i₁,Complex.ofReal_one]
  have hg : Measurable (edgeSignal ρ f) := by
    unfold edgeSignal
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    · fun_prop
    · exact measurable_const
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (edge_averages hg hi hb ha hs hd hχ)
  apply hl.congr'
  filter_upwards with t
  simp only [Function.comp_apply]
  refine (integral_re (edge_convolution_integrable hg hb hs hd t)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [hf']
  simp [RCLike.re_to_complex]

end
end MathFin.BlackScholes.AmericanPut.Hyper
