/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Data
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Rate
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

/-!
# From a real Laplace identity to its Fourier boundary values

Let `g` be measurable, integrable, supported in `(0, ∞)` and bounded by `C / (1 + t⁺)^(3/2)`.
Suppose `A ∘ √` is analytic at every `z` with `0 ≤ Re z < ρ`, and that the two-sided Laplace
transform of `g` equals `A (√x)` for small real `x > 0`. By the identity theorem on the strip
`0 < Re z < ρ` and continuity up to the imaginary axis, the Fourier transform of `g` is
`A (√(2π i y))`; hence `g` has an edge branch with germ `A`.

## Main results

* `edge_transfer`: under these hypotheses, `EdgeBranch g A`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Laplace transform, Fourier transform, identity theorem, square-root singularity, American put,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff
noncomputable section

variable {g : ℝ → ℂ} {A : ℂ → ℂ} {ρ C : ℝ}

private theorem laplace_analytic (hm : Measurable g) (hC : 0 ≤ C) (hb : ∀ t, ‖g t‖ ≤ C)
    (hs : ∀ t, t ≤ 0 → g t = 0) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (twoSidedLaplace g) z := by
  have he : twoSidedLaplace g = fun w => rateTransform 0 g (-w) := by
    funext w
    rw [twoSidedLaplace,rateTransform,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht)]
      rfl
    · rw [indicator_of_notMem (mt mem_Ioi.mp ht),hs t (le_of_not_gt ht),mul_zero]
  rw [he]
  have ha := rate_analytic (R := 0) hm (le_refl 0) hC (fun t _ => by simpa using hb t)
  exact (ha (-z) (show (-z).re < 0 by simpa using hz)).comp (f := fun x : ℂ => -x)
    analyticAt_id.neg

private theorem edge_match_open (hm : Measurable g) (hC : 0 ≤ C) (hb : ∀ t, ‖g t‖ ≤ C)
    (hs : ∀ t, t ≤ 0 → g t = 0) (hr : 0 < ρ)
    (ha : ∀ z : ℂ, 0 ≤ z.re → z.re < ρ → AnalyticAt ℂ A (Complex.sqrt z))
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, twoSidedLaplace g x = A (Complex.sqrt x))
    {w : ℂ} (hw : 0 < w.re) (hu : w.re < ρ) :
    twoSidedLaplace g w = A (Complex.sqrt w) := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < ρ}
  have hU : IsPreconnected U :=
    ((convex_halfSpace_gt
        (show IsLinearMap ℝ Complex.re from ⟨Complex.add_re,fun _ _ => by simp⟩) 0).inter
      (convex_halfSpace_lt
        (show IsLinearMap ℝ Complex.re from ⟨Complex.add_re,fun _ _ => by simp⟩)
          ρ)).isPreconnected
  have left : AnalyticOnNhd ℂ (twoSidedLaplace g) U := fun _ h =>
    laplace_analytic hm hC hb hs h.1
  have right : AnalyticOnNhd ℂ (fun z => A (Complex.sqrt z)) U := by
    intro z hz
    exact (ha z (le_of_lt hz.1) hz.2).comp
      (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane z
        (Complex.mem_slitPlane_iff.mpr (.inl hz.1)))
  have hseq := (eventually_nhdsWithin_iff.mp he).eventually_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ρ := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hr)] with r h h'
    exact ⟨h,h'⟩
  obtain ⟨r,⟨hr₀,hr₁⟩,heq⟩ := (hpos.and (hseq.filter_mono nhdsWithin_le_nhds)).exists
  refine left.eqOn_of_preconnected_of_frequently_eq right hU
    (show (r : ℂ) ∈ U from ⟨hr₀,hr₁⟩) ?_ (show w ∈ U from ⟨hw,hu⟩)
  have hl : Tendsto Complex.ofReal (𝓝[>] r) (𝓝[≠] (r : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto r).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun hn => (ne_of_gt hx) (Complex.ofReal_injective hn)
  apply hl.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, heq.filter_mono nhdsWithin_le_nhds] with x hx hx'
  exact hx' (show 0 < x from hr₀.trans hx)

private theorem edge_limit (hm : Measurable g) (hi : Integrable g)
    (hs : ∀ t, t ≤ 0 → g t = 0) (z : ℂ) (hz : z.re = 0) :
    Tendsto (fun x : ℝ => twoSidedLaplace g (x+z)) (𝓝[>] 0) (𝓝 (twoSidedLaplace g z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖)
  · filter_upwards with x
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards with t
    by_cases ht : t ≤ 0
    · simp [hs t ht]
    rw [norm_mul,Complex.norm_exp]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.exp_le_one_iff]
    simp only [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,hz,
      Complex.ofReal_im,add_zero,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hx)) (lt_of_not_ge ht).le
  · exact hi.norm
  · filter_upwards with t
    have h : Continuous (fun x : ℝ => Complex.exp (-(x+z)*t) * g t) := by fun_prop
    simpa using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem edge_transfer (hm : Measurable g) (hi : Integrable g)
    (hb : ∀ t, edgeWeight t * ‖g t‖ ≤ C)
    (hs : ∀ t, t ≤ 0 → g t = 0) (hr : 0 < ρ)
    (ha : ∀ z : ℂ, 0 ≤ z.re → z.re < ρ → AnalyticAt ℂ A (Complex.sqrt z))
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, twoSidedLaplace g x = A (Complex.sqrt x)) :
    EdgeBranch g A := by
  have hen (t : ℝ) : ‖g t‖ ≤ C := by
    have hw : 1 ≤ edgeWeight t := Real.one_le_rpow
      (by linarith [le_max_right t (0:ℝ)] : 1 ≤ 1 + max t 0) (by norm_num)
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans (hb t)
  have hC := (norm_nonneg (g 0)).trans (hen 0)
  have hf (y : ℝ) : (edgeFreq y).re = 0 := by simp [edgeFreq]
  have hf' (y : ℝ) := ha (edgeFreq y) (hf y).ge ((hf y).trans_lt hr)
  have hmatch (y : ℝ) : 𝓕 g y = A (Complex.sqrt (edgeFreq y)) := by
    have hh : 𝓕 g y = twoSidedLaplace g (edgeFreq y) := by
      rw [Real.fourier_real_eq_integral_exp_smul,twoSidedLaplace]
      apply integral_congr_ae
      filter_upwards with t
      rw [smul_eq_mul,edgeFreq]
      push_cast
      ring_nf
    rw [hh]
    have hx : Tendsto (fun x : ℝ => (x:ℂ)+edgeFreq y) (𝓝[>] 0) (𝓝 (edgeFreq y)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).add_const (edgeFreq y)
    have hy := (hf' y).continuousAt.tendsto.comp
      ((Complex.continuousAt_sqrt (Or.inl (hf y).ge)).tendsto.comp hx)
    refine tendsto_nhds_unique (edge_limit hm hi hs _ (hf y)) (hy.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hr)] with x hxp hxl
    apply Eq.symm
    apply edge_match_open hm hC hen hs hr ha he
    · simpa [hf] using (show 0 < x from hxp)
    · simpa [hf] using (show x < ρ from hxl)
  refine ⟨by simpa using ha 0 le_rfl hr, Eventually.of_forall hmatch, ?_⟩
  intro y hy
  have hslit : edgeFreq y ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [edgeFreq, Real.pi_pos.ne', hy]
  have hroot := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hslit
  rw [funext hmatch]
  have hcd : ContDiffAt ℝ 2 edgeFreq y := by
    have hc : ContDiffAt ℝ 2 (fun x : ℝ => (x:ℂ)) y := Complex.ofRealCLM.contDiff.contDiffAt
    exact (contDiffAt_const.mul hc).mul contDiffAt_const
  exact (((hf' y).comp hroot).restrictScalars (𝕜 := ℝ)).contDiffAt.comp y hcd

end
end MathFin.BlackScholes.AmericanPut.Hyper
