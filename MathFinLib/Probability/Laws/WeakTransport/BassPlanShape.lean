/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.BassPlan
import MathFinLib.Probability.Analysis.ConvexSequences
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The shape of an optimal Bass plan

For an irreducible pair of laws with a second moment, the optimal Bass plan has `Y = f (a X + Z)`
with `f` nondecreasing, and it is unique. The near potentials of the plan are convex functions;
after centring they have a convergent subsequence, and `f` is half the right derivative of the
limit. The shift `a x` is the limit superior of the differences of the shifts of the potentials,
and irreducibility keeps it finite.

## Main definitions

The plans are `MathFinLib.IsOptimalBassPlan`, from
`MathFinLib.Probability.Laws.WeakTransport.BassPlan`.

## Main results

* `MathFinLib.IsOptimalBassPlan.exists_monotone_eq`: the shape of an optimal plan.
* `MathFinLib.IsOptimalBassPlan.unique`: uniqueness.

## References

* [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale Benamou–Brenier:
  a probabilistic perspective*][BackhoffBeiglbockHuesmannKallblad2020]. The proofs here are
  different.

## Tags

Bass martingale, martingale optimal transport, convex functions, MSC 49Q22, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathFinLib

variable {μ ν : Measure ℝ} {Θ Θ' : Measure (ℝ × ℝ × ℝ)}

/-- A property that holds almost everywhere under a law with standard normal second marginal holds
at a point whose second coordinate is in a given unit interval. -/
lemma exists_snd_mem_Ioo_of_map_snd_eq_gaussianReal {ρ : Measure (ℝ × ℝ)}
    (h : ρ.map Prod.snd = gaussianReal 0 1) {P : ℝ × ℝ → Prop} (hP : ∀ᵐ r ∂ρ, P r) (u : ℝ) :
    ∃ r, r.2 ∈ Ioo u (u + 1) ∧ P r := by
  have h0 : ρ (Prod.snd ⁻¹' Ioo u (u + 1)) ≠ 0 := by
    rw [← Measure.map_apply measurable_snd measurableSet_Ioo, h]
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    simp at this
  by_contra hc
  push Not at hc
  refine h0 (measure_mono_null ?_ (ae_iff.1 hP))
  intro r hr hPr
  exact hc r hr hPr

/-! ### Limits of almost supporting lines

`G j` are convex functions that converge continuously to `Gl`, and `s` is, up to errors `e j → 0`,
the slope of a supporting line of `G j` at `y + δ j`. -/

section Support

variable {G : ℕ → ℝ → ℝ} {Gl : ℝ → ℝ} {δ e : ℕ → ℝ} {y s : ℝ}

/-- If the points converge, the limit slope is the derivative of the limit function. -/
lemma eq_rightDeriv_of_tendsto_of_support
    (hlim : ∀ (u : ℕ → ℝ) v, Tendsto u atTop (𝓝 v) →
      Tendsto (fun j ↦ G j (u j)) atTop (𝓝 (Gl v)))
    (he : Tendsto e atTop (𝓝 0))
    (hsg : ∀ j z, G j (y + δ j) + s * (z - y) - e j ≤ G j (z + δ j)) {c : ℝ}
    (hδ : Tendsto δ atTop (𝓝 c)) (hd : DifferentiableAt ℝ Gl (y + c)) :
    s = derivWithin Gl (Ioi (y + c)) (y + c) := by
  have hle (v : ℝ) : Gl (y + c) + s * (v - (y + c)) ≤ Gl v := by
    have h1 := hlim _ _ (hδ.const_add y)
    have h2 := hlim _ _ (hδ.const_add (v - c))
    rw [sub_add_cancel] at h2
    have h3 := le_of_tendsto_of_tendsto' ((h1.add_const (s * (v - c - y))).sub he) h2
      fun j ↦ hsg j (v - c)
    rwa [sub_zero, sub_sub, add_comm c] at h3
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
  exact eq_deriv_of_forall_le hd hle

/-- If the points go to `+∞`, the limit slope is above every derivative of the limit function. -/
lemma rightDeriv_le_of_tendsto_atTop_of_support (hG : ∀ j, ConvexOn ℝ univ (G j))
    (hGl : ConvexOn ℝ univ Gl)
    (hlim : ∀ (u : ℕ → ℝ) v, Tendsto u atTop (𝓝 v) →
      Tendsto (fun j ↦ G j (u j)) atTop (𝓝 (Gl v)))
    (he : Tendsto e atTop (𝓝 0))
    (hsg : ∀ j z, G j (y + δ j) + s * (z - y) - e j ≤ G j (z + δ j))
    (hδ : Tendsto δ atTop atTop) (w : ℝ) : derivWithin Gl (Ioi w) w ≤ s := by
  have h1 : ∀ᶠ j in atTop, G j (w + 1) - G j w - e j ≤ s := by
    filter_upwards [hδ.eventually_ge_atTop (w + 1 - y)] with j hj
    have h2 := hsg j (y - 1)
    have h3 := ConvexOn.sub_le_sub_of_add_one_le (hG j) (a := w) (b := y + δ j) (by linarith)
    rw [show y - 1 - y = -1 by ring, show y - 1 + δ j = y + δ j - 1 by ring] at h2
    linarith
  have h4 := le_of_tendsto (((hlim _ _ tendsto_const_nhds).sub
    (hlim _ _ tendsto_const_nhds)).sub he) h1
  rw [sub_zero] at h4
  have h5 := hGl.rightDeriv_le_slope_of_mem_interior (x := w) (y := w + 1) (by simp)
    (mem_univ _) (by linarith)
  rw [slope_def_field, add_sub_cancel_left, div_one] at h5
  exact h5.trans h4

/-- If the points go to `-∞`, the limit slope is below every derivative of the limit function. -/
lemma le_rightDeriv_of_tendsto_atBot_of_support (hG : ∀ j, ConvexOn ℝ univ (G j))
    (hGl : ConvexOn ℝ univ Gl)
    (hlim : ∀ (u : ℕ → ℝ) v, Tendsto u atTop (𝓝 v) →
      Tendsto (fun j ↦ G j (u j)) atTop (𝓝 (Gl v)))
    (he : Tendsto e atTop (𝓝 0))
    (hsg : ∀ j z, G j (y + δ j) + s * (z - y) - e j ≤ G j (z + δ j))
    (hδ : Tendsto δ atTop atBot) (w : ℝ) : s ≤ derivWithin Gl (Ioi w) w := by
  have h1 : ∀ᶠ j in atTop, s ≤ G j w - G j (w - 1) + e j := by
    filter_upwards [hδ.eventually_le_atBot (w - 1 - y)] with j hj
    have h2 := hsg j (y + 1)
    have h3 := ConvexOn.sub_le_sub_of_add_one_le (hG j) (a := y + δ j) (b := w) (by linarith)
    rw [show y + 1 - y = 1 by ring, show y + 1 + δ j = y + δ j + 1 by ring] at h2
    linarith
  have h4 := ge_of_tendsto (((hlim _ _ tendsto_const_nhds).sub
    (hlim _ _ tendsto_const_nhds)).add he) h1
  rw [add_zero] at h4
  have h5 := (hGl.slope_le_leftDeriv_of_mem_interior (x := w - 1) (y := w) (mem_univ _)
    (by simp) (by linarith)).trans (hGl.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
  rw [slope_def_field, sub_sub_cancel, div_one] at h5
  exact h4.trans h5

end Support

/-! ### The shape of an optimal plan -/

/-- The three possible forms of the conditional law `ρ` of target and noise, according to the
value `d` of the shift. -/
private def IsShapeAt (ρ : Measure (ℝ × ℝ)) (f : ℝ → ℝ) (d : EReal) : Prop :=
  (∃ c : ℝ, d = c ∧ ∀ᵐ r ∂ρ, r.1 = f (r.2 + c)) ∨
    (d = ⊤ ∧ ∀ᵐ r ∂ρ, ∀ w, f w ≤ r.1) ∨ (d = ⊥ ∧ ∀ᵐ r ∂ρ, ∀ w, r.1 ≤ f w)

/-- The limit of the almost supporting lines, along shifts that realise their limit superior. -/
private lemma isShapeAt_limsup {ρ : Measure (ℝ × ℝ)} (hρ : ρ.map Prod.snd = gaussianReal 0 1)
    {G : ℕ → ℝ → ℝ} {Gl : ℝ → ℝ} (hG : ∀ n, ConvexOn ℝ univ (G n)) (hGl : ConvexOn ℝ univ Gl)
    (hlim : ∀ (N : ℕ → ℕ) (u : ℕ → ℝ) v, Tendsto N atTop atTop → Tendsto u atTop (𝓝 v) →
      Tendsto (fun j ↦ G (N j) (u j)) atTop (𝓝 (Gl v)))
    {δ : ℕ → ℝ} {e : ℕ → ℝ × ℝ → ℝ} (he : ∀ᵐ r ∂ρ, Tendsto (fun n ↦ e n r) atTop (𝓝 0))
    (hsg : ∀ n (r : ℝ × ℝ) z, G n (r.2 + δ n) + 2 * r.1 * (z - r.2) - e n r ≤ G n (z + δ n)) :
    IsShapeAt ρ (fun u ↦ derivWithin Gl (Ioi u) u / 2)
      (limsup (fun n ↦ (δ n : EReal)) atTop) := by
  set d := limsup (fun n ↦ (δ n : EReal)) atTop with hd
  obtain ⟨N, hN, hNd⟩ := MapClusterPt.tendsto_subseq
    (show MapClusterPt d atTop fun n ↦ (δ n : EReal) from (isGreatest_mapClusterPt_limsup).1)
  replace hN := hN.tendsto_atTop
  have hl (u : ℕ → ℝ) (v : ℝ) (hu : Tendsto u atTop (𝓝 v)) := hlim N u v hN hu
  have key : ∀ᵐ r ∂ρ, Tendsto (fun j ↦ e (N j) r) atTop (𝓝 0) := he.mono fun r hr ↦ hr.comp hN
  change Tendsto (fun j ↦ (δ (N j) : EReal)) atTop (𝓝 d) at hNd
  induction hdx : d using EReal.rec with
  | coe c =>
    refine .inl ⟨c, rfl, ?_⟩
    rw [hdx, EReal.tendsto_coe] at hNd
    have hdiff : ∀ᵐ r ∂ρ, DifferentiableAt ℝ Gl (r.2 + c) := by
      have h1 : ∀ᵐ z ∂gaussianReal 0 1, DifferentiableAt ℝ Gl (z + c) :=
        (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
          ((measurePreserving_add_right volume c).quasiMeasurePreserving.ae
            (ConvexOn.ae_differentiableAt hGl))
      rw [← hρ] at h1
      exact ae_of_ae_map measurable_snd.aemeasurable h1
    filter_upwards [key, hdiff] with r hr hrd
    have := eq_rightDeriv_of_tendsto_of_support hl hr (fun j ↦ hsg (N j) r) hNd hrd
    linarith
  | top =>
    refine .inr (.inl ⟨rfl, ?_⟩)
    rw [hdx, EReal.tendsto_nhds_top_iff_real] at hNd
    have hδ : Tendsto (fun j ↦ δ (N j)) atTop atTop := tendsto_atTop.2 fun b ↦
      (hNd b).mono fun j hj ↦ (EReal.coe_lt_coe_iff.1 hj).le
    filter_upwards [key] with r hr w
    have := rightDeriv_le_of_tendsto_atTop_of_support (fun j ↦ hG (N j)) hGl hl hr
      (fun j ↦ hsg (N j) r) hδ w
    linarith
  | bot =>
    refine .inr (.inr ⟨rfl, ?_⟩)
    rw [hdx, EReal.tendsto_nhds_bot_iff_real] at hNd
    have hδ : Tendsto (fun j ↦ δ (N j)) atTop atBot := tendsto_atBot.2 fun b ↦
      (hNd b).mono fun j hj ↦ (EReal.coe_lt_coe_iff.1 hj).le
    filter_upwards [key] with r hr w
    have := le_rightDeriv_of_tendsto_atBot_of_support (fun j ↦ hG (N j)) hGl hl hr
      (fun j ↦ hsg (N j) r) hδ w
    linarith

/-- No point of the interval of irreducibility separates the values of the target. -/
private lemma IsBassPlan.not_ae_one_side [IsProbabilityMeasure μ]
    [IsFiniteMeasure Θ] (h : IsBassPlan μ ν Θ) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {b : ℝ}
    (hb : ∫ x, |x - b| ∂μ < ∫ x, |x - b| ∂ν)
    (hside : ∀ᵐ x ∂μ, (∀ᵐ r ∂Θ.condKernel x, b ≤ r.1) ∨ ∀ᵐ r ∂Θ.condKernel x, r.1 ≤ b) :
    False := by
  set κ := Θ.condKernel
  have hfst : Θ.fst = μ := h.map_fst
  have hdis : μ ⊗ₘ κ = Θ := hfst ▸ Θ.disintegrate κ
  have hi : Integrable (fun p : ℝ × ℝ × ℝ ↦ |p.2.1 - b|) (μ ⊗ₘ κ) := by
    rw [hdis]
    exact (((h.memLp_target hν).integrable one_le_two).sub (integrable_const b)).abs
  have e1 : ∫ y, |y - b| ∂ν = ∫ x, ∫ r, |r.1 - b| ∂κ x ∂μ := by
    rw [← Measure.integral_compProd hi, hdis, ← h.map_snd, integral_map (by fun_prop) (by fun_prop)]
  have e2 : ∫ x, ∫ r, |r.1 - b| ∂κ x ∂μ = ∫ x, |x - b| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hside, h.ae_condKernel hμ hν] with x hx hκ
    have hy : Integrable (fun r ↦ r.1) (κ x) := hκ.2.1.integrable one_le_two
    have e : ∫ r, r.1 - b ∂κ x = x - b := by
      rw [integral_sub hy (integrable_const b), hκ.2.2]
      simp
    rcases hx with hx | hx
    · have h1 : ∫ r, |r.1 - b| ∂κ x = ∫ r, r.1 - b ∂κ x :=
        integral_congr_ae (hx.mono fun r hr ↦ abs_of_nonneg (sub_nonneg.2 hr))
      have h2 : 0 ≤ ∫ r, r.1 - b ∂κ x :=
        integral_nonneg_of_ae (hx.mono fun r hr ↦ sub_nonneg.2 hr)
      rw [h1, abs_of_nonneg (e ▸ h2), e]
    · have h1 : ∫ r, |r.1 - b| ∂κ x = ∫ r, -(r.1 - b) ∂κ x :=
        integral_congr_ae (hx.mono fun r hr ↦ abs_of_nonpos (sub_nonpos.2 hr))
      have h2 : ∫ r, r.1 - b ∂κ x ≤ 0 :=
        integral_nonpos_of_ae (hx.mono fun r hr ↦ sub_nonpos.2 hr)
      rw [h1, integral_neg, abs_of_nonpos (e ▸ h2), e]
  linarith

/-- Irreducibility keeps the shift finite. -/
private lemma IsBassPlan.ae_shift_finite [IsProbabilityMeasure μ]
    [IsFiniteMeasure Θ] (h : IsBassPlan μ ν Θ) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {I : Set ℝ} (hI : I.OrdConnected)
    (hirr : ∀ z ∈ I, ∫ x, |x - z| ∂μ < ∫ x, |x - z| ∂ν) {f : ℝ → ℝ} {d : ℝ → EReal}
    (hgood : ∀ᵐ x ∂μ, x ∈ I ∧ MemLp (fun r ↦ r.1) 2 (Θ.condKernel x) ∧
      ∫ r, r.1 ∂Θ.condKernel x = x ∧ IsShapeAt (Θ.condKernel x) f (d x))
    {x₀ : ℝ} (hx₀I : x₀ ∈ I) (hx₀L : MemLp (fun r ↦ r.1) 2 (Θ.condKernel x₀))
    (hx₀m : ∫ r, r.1 ∂Θ.condKernel x₀ = x₀) (hx₀s : IsShapeAt (Θ.condKernel x₀) f (d x₀))
    (hd₀ : d x₀ = 0) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, d x = c ∧ ∀ᵐ r ∂Θ.condKernel x, r.1 = f (r.2 + c) := by
  set κ := Θ.condKernel
  have h0 : ∀ᵐ r ∂κ x₀, r.1 = f r.2 := by
    rcases hx₀s with ⟨c, hc, hs⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [hd₀, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hc
      simpa [← hc] using hs
    · simp [hd₀] at h
    · simp [hd₀] at h
  have hint₀ : Integrable (fun r ↦ r.1) (κ x₀) := hx₀L.integrable one_le_two
  have htop (x) (hxI : x ∈ I) (hint : Integrable (fun r ↦ r.1) (κ x)) (hm : ∫ r, r.1 ∂κ x = x)
      (hs : ∀ᵐ r ∂κ x, ∀ w, f w ≤ r.1) : False := by
    obtain ⟨r₁, hr₁⟩ := hs.exists
    have hbdd : BddAbove (range f) := ⟨r₁.1, forall_mem_range.2 hr₁⟩
    have h1 : ⨆ w, f w ≤ x := by
      have := integral_mono_ae (integrable_const _) hint (hs.mono fun r hr ↦ ciSup_le hr)
      rwa [integral_const, probReal_univ, one_smul, hm] at this
    have h2 : x₀ ≤ ⨆ w, f w := by
      have := integral_mono_ae hint₀ (integrable_const (⨆ w, f w))
        (h0.mono fun r hr ↦ hr.trans_le (le_ciSup hbdd r.2))
      rwa [integral_const, probReal_univ, one_smul, hx₀m] at this
    refine h.not_ae_one_side hμ hν (hirr _ (hI.out hx₀I hxI ⟨h2, h1⟩)) ?_
    filter_upwards [hgood] with z hz
    rcases hz.2.2.2 with ⟨c, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact .inr (h.mono fun r hr ↦ hr.trans_le (le_ciSup hbdd _))
    · exact .inl (h.mono fun r hr ↦ ciSup_le hr)
    · exact .inr (h.mono fun r hr ↦ (hr 0).trans (le_ciSup hbdd 0))
  have hbot (x) (hxI : x ∈ I) (hint : Integrable (fun r ↦ r.1) (κ x)) (hm : ∫ r, r.1 ∂κ x = x)
      (hs : ∀ᵐ r ∂κ x, ∀ w, r.1 ≤ f w) : False := by
    obtain ⟨r₁, hr₁⟩ := hs.exists
    have hbdd : BddBelow (range f) := ⟨r₁.1, forall_mem_range.2 hr₁⟩
    have h1 : x ≤ ⨅ w, f w := by
      have := integral_mono_ae hint (integrable_const _) (hs.mono fun r hr ↦ le_ciInf hr)
      rwa [integral_const, probReal_univ, one_smul, hm] at this
    have h2 : ⨅ w, f w ≤ x₀ := by
      have := integral_mono_ae (integrable_const (⨅ w, f w)) hint₀
        (h0.mono fun r hr ↦ (ciInf_le hbdd r.2).trans_eq hr.symm)
      rwa [integral_const, probReal_univ, one_smul, hx₀m] at this
    refine h.not_ae_one_side hμ hν (hirr _ (hI.out hxI hx₀I ⟨h1, h2⟩)) ?_
    filter_upwards [hgood] with z hz
    rcases hz.2.2.2 with ⟨c, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl (h.mono fun r hr ↦ (ciInf_le hbdd _).trans_eq hr.symm)
    · exact .inl (h.mono fun r hr ↦ (ciInf_le hbdd 0).trans (hr 0))
    · exact .inr (h.mono fun r hr ↦ le_ciInf hr)
  filter_upwards [hgood] with x ⟨hxI, hxL, hxm, hxs⟩
  have hint : Integrable (fun r ↦ r.1) (κ x) := hxL.integrable one_le_two
  rcases hxs with h | ⟨-, h⟩ | ⟨-, h⟩
  exacts [h, (htop x hxI hint hxm h).elim, (hbot x hxI hint hxm h).elim]

/-- **The shape of an optimal Bass plan**: for an irreducible pair of laws with
second moments, the target is a nondecreasing function of the noise shifted by a function of the
source. -/
theorem IsOptimalBassPlan.exists_monotone_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hΘ : IsOptimalBassPlan μ ν Θ) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hirr : IsIrreduciblePair μ ν) :
    ∃ f a : ℝ → ℝ, Monotone f ∧ Measurable a ∧ ∀ᵐ p ∂Θ, p.2.1 = f (a p.1 + p.2.2) := by
  have := hΘ.1.isProbabilityMeasure
  obtain ⟨I, hI, hI0, hirr⟩ := hirr
  obtain ⟨F, k, g, hF, hkm, hsg, hg⟩ := hΘ.exists_near_potentials hμ hν
  set κ := Θ.condKernel
  have hfst : Θ.fst = μ := hΘ.1.map_fst
  have hdis : μ ⊗ₘ κ = Θ := hfst ▸ Θ.disintegrate κ
  have hgood : ∀ᵐ x ∂μ, x ∈ I ∧ ((κ x).map Prod.snd = gaussianReal 0 1 ∧
      MemLp (fun r ↦ r.1) 2 (κ x) ∧ ∫ r, r.1 ∂κ x = x) ∧
      ∀ᵐ r ∂κ x, Tendsto (fun n ↦ g n (x, r)) atTop (𝓝 0) := by
    rw [← hdis] at hg
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ I from hI0, hΘ.1.ae_condKernel hμ hν,
      Measure.ae_ae_of_ae_compProd hg] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨x₀, hx₀I, hx₀κ, hx₀⟩ := hgood.exists
  set G : ℕ → ℝ → ℝ := fun n u ↦ F n (u + k n x₀) - F n (k n x₀) with hG
  have hGc (n) : ConvexOn ℝ univ (G n) := by
    have := (hF n).translate_left (k n x₀)
    rw [preimage_univ] at this
    exact this.sub (concaveOn_const _ convex_univ)
  have hG0 (n) : G n 0 = 0 := by simp [hG]
  have hsgG (n : ℕ) (x : ℝ) (r : ℝ × ℝ) (z : ℝ) :
      G n (r.2 + (k n x - k n x₀)) + 2 * r.1 * (z - r.2) - g n (x, r) ≤
        G n (z + (k n x - k n x₀)) := by
    have := hsg n x r z
    simp only [hG, add_sub, sub_add_cancel]
    linarith
  have hGb : ∀ u : ℝ, ∃ B, ∀ n, |G n u| ≤ B := by
    refine ConvexOn.exists_abs_le_of_exists_le hGc hG0 fun v ↦ ?_
    obtain ⟨r, hr, hr'⟩ := exists_snd_mem_Ioo_of_map_snd_eq_gaussianReal hx₀κ.1 hx₀ v
    obtain ⟨M, hM⟩ := hr'.bddAbove_range
    refine ⟨r.2, hr, 2 * r.1 * r.2 + M, fun n ↦ ?_⟩
    have h1 := hsgG n x₀ r 0
    simp only [sub_self, add_zero, zero_sub, mul_neg, hG0] at h1
    have h2 : g n (x₀, r) ≤ M := hM ⟨n, rfl⟩
    linarith
  obtain ⟨φ, Gl, hφ, hGl, hconv⟩ := ConvexOn.exists_strictMono_tendsto hGc hGb
  set f : ℝ → ℝ := fun u ↦ derivWithin Gl (Ioi u) u / 2
  have hfm : Monotone f := fun u v huv ↦ by
    have := monotoneOn_univ.1 (show MonotoneOn (fun u ↦ derivWithin Gl (Ioi u) u) univ by
      simpa using hGl.monotoneOn_rightDeriv) huv
    exact div_le_div_of_nonneg_right this zero_le_two
  set d : ℝ → EReal := fun x ↦
    limsup (fun n ↦ ((k (φ n) x - k (φ n) x₀ : ℝ) : EReal)) atTop with hd
  have hdm : Measurable d := Measurable.limsup fun n ↦
    ((hkm (φ n)).sub_const _).coe_real_ereal
  have hshape (x : ℝ) (h : (κ x).map Prod.snd = gaussianReal 0 1)
      (hx : ∀ᵐ r ∂κ x, Tendsto (fun n ↦ g n (x, r)) atTop (𝓝 0)) : IsShapeAt (κ x) f (d x) :=
    isShapeAt_limsup h (fun n ↦ hGc (φ n)) hGl hconv
      (hx.mono fun r hr ↦ hr.comp hφ.tendsto_atTop) fun n r z ↦ hsgG (φ n) x r z
  have hfin := hΘ.1.ae_shift_finite hμ hν hI hirr (f := f) (d := d)
    (hgood.mono fun x hx ↦ ⟨hx.1, hx.2.1.2.1, hx.2.1.2.2, hshape x hx.2.1.1 hx.2.2⟩)
    hx₀I hx₀κ.2.1 hx₀κ.2.2 (hshape x₀ hx₀κ.1 hx₀) (by simp [hd])
  refine ⟨f, fun x ↦ (d x).toReal, hfm, hdm.ereal_toReal, ?_⟩
  have hmeas : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 = f ((d p.1).toReal + p.2.2)} :=
    measurableSet_eq_fun (by fun_prop)
      (hfm.measurable.comp ((hdm.ereal_toReal.comp measurable_fst).add (by fun_prop)))
  rw [← hdis, Measure.ae_compProd_iff hmeas]
  filter_upwards [hfin] with x ⟨c, hc, hs⟩
  simpa [hc, add_comm] using hs

/-- **The optimal Bass plan is unique** for an irreducible pair of laws with second moments. -/
theorem IsOptimalBassPlan.unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hΘ : IsOptimalBassPlan μ ν Θ) (hΘ' : IsOptimalBassPlan μ ν Θ') (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (hirr : IsIrreduciblePair μ ν) : Θ = Θ' := by
  have := hΘ.1.isProbabilityMeasure
  have := hΘ'.1.isProbabilityMeasure
  set c : ℝ≥0∞ := 2⁻¹ with hc
  have hc0 : c ≠ 0 := by simp [hc]
  set M := c • Θ + c • Θ' with hM
  have hcc : c + c = 1 := ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure M := ⟨by simp [hM, hcc]⟩
  have hct : c ≠ ∞ := by simp [hc]
  have hmap {β : Type} [MeasurableSpace β] {T : ℝ × ℝ × ℝ → β} (hT : Measurable T)
      {ρ : Measure β} (h : Θ.map T = ρ) (h' : Θ'.map T = ρ) : M.map T = ρ := by
    rw [hM, Measure.map_add _ _ hT, Measure.map_smul, Measure.map_smul, h, h', ← add_smul, hcc,
      one_smul]
    all_goals fun_prop
  have hint {F : ℝ × ℝ × ℝ → ℝ} (h : Integrable F Θ) (h' : Integrable F Θ')
      (s : Set (ℝ × ℝ × ℝ)) :
      ∫ p in s, F p ∂M = c.toReal * ∫ p in s, F p ∂Θ + c.toReal * ∫ p in s, F p ∂Θ' := by
    rw [hM, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure (h.restrict.smul_measure hct) (h'.restrict.smul_measure hct),
      integral_smul_measure, integral_smul_measure]
    rfl
  have hMB : IsBassPlan μ ν M := by
    refine isBassPlan_of_setIntegral hμ hν (hmap (by fun_prop) hΘ.1.map_fst hΘ'.1.map_fst)
      (hmap (by fun_prop) hΘ.1.map_snd hΘ'.1.map_snd)
      (hmap (by fun_prop) hΘ.1.map_noise hΘ'.1.map_noise) fun s hs ↦ ?_
    rw [hint ((hΘ.1.memLp_target hν).integrable one_le_two)
        ((hΘ'.1.memLp_target hν).integrable one_le_two),
      hint ((hΘ.1.memLp_fst hμ).integrable one_le_two)
        ((hΘ'.1.memLp_fst hμ).integrable one_le_two),
      hΘ.1.setIntegral_eq hν hs, hΘ'.1.setIntegral_eq hν hs]
  have hMopt : IsOptimalBassPlan μ ν M := by
    refine ⟨hMB, fun Θ'' h'' ↦ ?_⟩
    have h := hint (hΘ.1.integrable_sq_sub hν) (hΘ'.1.integrable_sq_sub hν) univ
    simp only [Measure.restrict_univ] at h
    have h1 := hΘ.2 _ h''
    have h2 := hΘ'.2 _ h''
    have h3 : c.toReal = 1 / 2 := by simp [hc]
    rw [h, h3]
    linarith
  obtain ⟨f, a, hf, ha, hae⟩ := hMopt.exists_monotone_eq hμ hν hirr
  set T : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, f (a q.1 + q.2), q.2)
  have hT : Measurable T := by
    have := hf.measurable
    exact measurable_fst.prodMk ((this.comp (by fun_prop)).prodMk measurable_snd)
  have key {ρ : Measure (ℝ × ℝ × ℝ)} (h : IsBassPlan μ ν ρ) (hρ : ρ ≪ M) :
      ρ = (μ.prod (gaussianReal 0 1)).map T := by
    have hp : Measurable fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2) := by fun_prop
    rw [← h.map_noise, Measure.map_map hT hp]
    conv_lhs => rw [← Measure.map_id (μ := ρ)]
    refine Measure.map_congr (Filter.Eventually.mono (hρ.ae_le hae) fun p hp ↦ ?_)
    simp only [id, Function.comp_apply, T, ← hp]
  rw [key hΘ.1 ((Measure.absolutelyContinuous_smul hc0).trans
      (Measure.AbsolutelyContinuous.rfl.add_right _)), key hΘ'.1]
  rw [hM, add_comm]
  exact (Measure.absolutelyContinuous_smul hc0).trans
    (Measure.AbsolutelyContinuous.rfl.add_right _)


end MathFinLib
