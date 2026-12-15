/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Existence
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Horizontal

/-! # Analyticity at every positive time and decay on a right half-plane

Under the wall `Model`, the gap `F` is real analytic on `(0, ∞)`. Moreover, for some `T > 0`
it agrees on `(T, ∞)` with a function `G` holomorphic on `re z > T` that satisfies a
`HalfPlaneBound` with exponential rate `ρ`: `‖G (u + i y)‖ ≤ exp (-ρ u) g y` with `g`
integrable and tending to zero. Both statements come from the holomorphic extension of the
radial travel integral on the zones around each starting time.

## Main results

* `Wall.Data.spectrum_bound`: some `T > 0`, `G` and `g` give a `HalfPlaneBound G g T ρ` with
  `G t = F t` for real `t > T`.
* `Wall.Data.analytic`: `t ↦ F t` is real analytic on `(0, ∞)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, free boundary, real analyticity, holomorphic extension, half-plane,
MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

namespace Data
variable {D : Data} {Q U : ℂ → ℂ} {T M δ t : ℝ}

theorem spectrum_bound (hm : D.Model Q) :
    ∃ T G g, 0 < T ∧ HalfPlaneBound G g T D.ρ ∧
      ∀ t : ℝ, T < t → G t = (D.F t : ℂ) := by
  obtain ⟨M,δ,hM,hδ,h⟩ := extension hm (show (0:ℝ) < 1 by norm_num)
  have hx : Tendsto (fun u : ℝ => Real.exp (-D.ρ*u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr D.ρpos))
  obtain ⟨T,hT,hth⟩ :=
    ((eventually_ge_atTop (1:ℝ)).and (hx.eventually (gt_mem_nhds hδ))).exists
  have he : zone D.ρ T δ = {w : ℂ | 0 < w.re} := by
    ext w
    exact ⟨fun hw => hw.1,fun hw => ⟨hw,(mul_le_of_le_one_right (Real.exp_pos _).le
      (small_le _)).trans_lt hth⟩⟩
  obtain ⟨U,hu,hb,ht⟩ := h T hT
  rw [he] at hu hb ht
  have ht' : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨G,g,hg,hF⟩ := half_plane hm ht' hM hu hb (fun t h => ht t h)
  exact ⟨T,G,g,ht',hg,hF⟩

private theorem segment_eq (hm : D.Model Q) (ht : 0 < T)
    (he : ∀ u : ℝ, (u:ℂ) ∈ zone D.ρ T δ → U u = D.actual T u)
    (hw : (t:ℂ) ∈ zone D.ρ T δ) :
    travel D.ρ T U t = ((D.F T - D.F (T+t) : ℝ) : ℂ) := by
  rw [← travel_actual hm ht (show 0 < t from hw.1),travel,travel]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hs := (zone_radial _ _ _).seg hw r ⟨hr.1,hr.2.le⟩
  rw [← Complex.ofReal_mul] at hs
  dsimp only
  rw [← Complex.ofReal_mul, he _ hs]

private theorem vertex {a : ℝ} (ha : 0 < a) (hat : a < t) (hδ : 0 < δ) :
    ∃ T : ℝ, a ≤ T ∧ ((t-T:ℝ):ℂ) ∈ zone D.ρ T δ := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (sub_pos.mpr hat) (pow_pos hδ 2))
  have hT : a ≤ t-d := by linarith [lt_min_iff.mp hd' |>.1]
  have hh : 0 < t-d := ha.trans_le hT
  have he : Real.exp (-D.ρ*(t-d)) ≤ 1 := Real.exp_le_one_iff.mpr
    (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg D.ρpos.le hh.le))
  refine ⟨t-d,hT,?_⟩
  rw [sub_sub_cancel]
  refine ⟨hd,?_⟩
  rw [Complex.norm_real,Real.norm_of_nonneg hd.le]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (Real.sqrt_nonneg _) he)
  exact Real.sqrt_lt' hδ |>.mpr ((min_le_left _ _).trans_lt (lt_min_iff.mp hd').2)

theorem analytic (hm : D.Model Q) :
    AnalyticOnNhd ℝ (fun t => (D.F t : ℂ)) (Ioi 0) := by
  intro t ht
  obtain ⟨M,δ,_,hδ,h⟩ := extension hm (half_pos ht)
  obtain ⟨T,hT,hw⟩ := vertex (D := D) (half_pos ht) (half_lt_self ht) hδ
  obtain ⟨U,hu,hb,he⟩ := h T hT
  have ho := zone_open D.ρ T δ
  have hx := travel_smooth (ρ := D.ρ) (T := T) ho (zone_radial _ _ _) hu hb
  have hc : DifferentiableOn ℂ (travel D.ρ T U) (zone D.ρ T δ) :=
    fun _ hz => (hx hz).differentiableWithinAt
  have ha : AnalyticAt ℝ (travel D.ρ T U) ((t-T:ℝ):ℂ) :=
    (hc.analyticAt (ho.mem_nhds hw)).restrictScalars
  have ht' : AnalyticAt ℝ (fun s : ℝ => ((s-T:ℝ):ℂ)) t :=
    by
      simp_rw [Complex.ofReal_sub]
      exact (Complex.ofRealCLM.analyticAt t).sub analyticAt_const
  apply ((analyticAt_const (v:=(D.F T:ℂ))).sub
    (ha.comp (f := fun s : ℝ => ((s-T:ℝ):ℂ)) ht')).congr
  filter_upwards [ht'.continuousAt.eventually (ho.mem_nhds hw)] with s hs
  change (D.F T:ℂ) - travel D.ρ T U ((s-T:ℝ):ℂ) = (D.F s:ℂ)
  rw [segment_eq hm ((half_pos ht).trans_le hT) he hs,add_sub_cancel,Complex.ofReal_sub,
    sub_sub_cancel]

end Data
end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
