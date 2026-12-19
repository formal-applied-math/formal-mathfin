/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.Tauberian.Data

/-!
# One-sided Tauberian squeeze for the edge signal

On a short interval the exponential and polynomial weights have ratio close to one, so an
antitone input permits only a small rise in the weighted signal. Averaging to the past and the
future then traps the pointwise value between two moving averages with small errors.

## Main results

* `edge_squeeze`: let `ρ > 0`, `f ≥ 0` antitone and measurable on `(0, ∞)`, and the scaled ray
  `edgeSignal ρ f` bounded by `C / (1 + t⁺)^(3/2)`. If for every interval `(a, b)` and `ε > 0`
  there is a nonnegative kernel of mass one, with mass less than `ε` outside `(a, b)`, whose
  averages of the weighted signal tend to `L`, then the weighted signal itself tends to `L`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Tauberian theorem, monotone function, moving average, American put, MSC 44A10, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {f : ℝ → ℝ} {ρ C L : ℝ}

/-- A local comparison of bounded functions controls their averages against a localized kernel. -/
theorem integral_mul_le_of_locally_le_of_small_tail {g h K : ℝ → ℝ} {s : Set ℝ} {a : ℝ}
    (hg : Measurable g) (hh : Measurable h)
    (hgb : ∀ u, g u ∈ Icc 0 C) (hhb : ∀ u, h u ∈ Icc 0 C)
    (hs : MeasurableSet s) (ha : 0 < a) (hnear : ∀ u ∈ s, g u ≤ h u + a*C)
    (hK : ∀ u, 0 ≤ K u) (hi : Integrable K) (h1 : (∫ u, K u) = 1)
    (htail : (∫ u in sᶜ, K u) < a) :
    (∫ u, g u * K u) ≤ (∫ u, h u * K u) + 2*a*C := by
  have hC : 0 ≤ C := (hgb 0).1.trans (hgb 0).2
  have hig := hi.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall fun u =>
    (Real.norm_of_nonneg (hgb u).1).le.trans (hgb u).2)
  have hih := hi.bdd_mul hh.aestronglyMeasurable (Eventually.of_forall fun u =>
    (Real.norm_of_nonneg (hhb u).1).le.trans (hhb u).2)
  have hi₁ := hi.const_mul (a*C)
  have hi₂ := (hi.indicator hs.compl).const_mul C
  have hle (u : ℝ) : g u * K u ≤ h u * K u + a*C * K u + C * sᶜ.indicator K u := by
    by_cases hu : u ∈ s
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hu),mul_zero,add_zero,← add_mul]
      exact mul_le_mul_of_nonneg_right (hnear u hu) (hK u)
    · rw [indicator_of_mem (mem_compl hu)]
      refine (mul_le_mul_of_nonneg_right (hgb u).2 (hK u)).trans (le_add_of_nonneg_left ?_)
      exact add_nonneg (mul_nonneg (hhb u).1 (hK u)) (mul_nonneg (mul_nonneg ha.le hC) (hK u))
  have hbound := integral_mono hig ((hih.add hi₁).add hi₂) hle
  have hsum : Integrable (fun u => h u * K u + a*C * K u) := hih.add hi₁
  simp only [Pi.add_apply] at hbound
  rw [integral_add hsum hi₂, integral_add hih hi₁, integral_const_mul, integral_const_mul,
    integral_indicator hs.compl, h1] at hbound
  linarith only [hbound, mul_le_mul_of_nonneg_left htail.le hC]

private theorem edge_weight_mono : Monotone edgeWeight := by
  intro x y h
  exact Real.rpow_le_rpow (add_nonneg zero_le_one (le_max_right _ _))
    (add_le_add le_rfl (max_le_max h le_rfl)) (by norm_num)

private def weightedSignal (ρ : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  edgeWeight t * (edgeSignal ρ f t).re

private theorem weighted_signal_measurable (ρ : ℝ) (hm : Measurable f) :
    Measurable (weightedSignal ρ f) := by
  have hw : Measurable edgeWeight := by unfold edgeWeight rayWeight; fun_prop
  have he : Measurable (edgeSignal ρ f) := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    fun_prop
  exact hw.mul (Complex.continuous_re.measurable.comp he)

private theorem weighted_signal_bound (hp : ∀ t, 0 < t → 0 ≤ f t)
    (hb : ∀ t, edgeWeight t * ‖edgeSignal ρ f t‖ ≤ C) (t : ℝ) :
    weightedSignal ρ f t ∈ Icc 0 C := by
  constructor
  · apply mul_nonneg (edgeWeight_pos t).le
    by_cases ht : 0 < t
    · simp only [edgeSignal,ite_eq_left ht,Complex.ofReal_re]
      exact mul_nonneg (Real.exp_pos _).le (hp _ ht)
    · simp only [edgeSignal,ite_eq_right ht,Complex.zero_re,le_refl]
  · exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (edgeWeight_pos t).le).trans (hb t)

/-- For every sufficiently large endpoint y, control every forward rise
over an interval of length d ending at y. -/
private theorem weighted_signal_rise (hr : 0 < ρ) (hf : AntitoneOn f (Ioi 0))
    (hp : ∀ t, 0 < t → 0 ≤ f t) (hb : ∀ t, edgeWeight t * ‖edgeSignal ρ f t‖ ≤ C)
    {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in atTop, ∀ x ∈ Icc (y-d) y,
      weightedSignal ρ f y ≤ weightedSignal ρ f x + a*C := by
  let d := Real.log (1+a/2) / ρ
  have hd : 0 < d := div_pos (Real.log_pos (by linarith)) hr
  have hex : 1 * Real.exp (ρ*d) < 1+a := by
    rw [show ρ*d = Real.log (1+a/2) from mul_div_cancel₀ _ hr.ne',
      Real.exp_log (by positivity : 0 < 1+a/2)]
    linarith
  have hratio : Tendsto (fun y : ℝ => edgeWeight y / edgeWeight (y-d) * Real.exp (ρ*d))
      atTop (𝓝 (1 * Real.exp (ρ*d))) :=
    (rayWeight_ratio (3/2) d).mul_const _
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop d,hratio.eventually (gt_mem_nhds hex)] with y hy hr'
  intro x hx
  have hy0 := hd.trans hy
  have hx0 := (sub_pos.mpr hy).trans_le hx.1
  have he : edgeWeight y * Real.exp (ρ*d) ≤ (1+a) * edgeWeight x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (edge_weight_mono hx.1) (by positivity))
    apply (div_le_iff₀ (edgeWeight_pos (y-d))).mp
    rw [mul_div_right_comm]
    exact le_of_lt hr'
  have hm : Real.exp (ρ*y) ≤ Real.exp (ρ*d) * Real.exp (ρ*x) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hr.le)
  have hinc : weightedSignal ρ f y ≤ (1+a) * weightedSignal ρ f x := by
    simp only [weightedSignal,edgeSignal,ite_eq_left hy0,ite_eq_left hx0,Complex.ofReal_re]
    calc
      _ ≤ edgeWeight y * (Real.exp (ρ*y) * f x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf hx0 hy0 hx.2) (Real.exp_pos _).le)
          (edgeWeight_pos y).le
      _ ≤ edgeWeight y * (Real.exp (ρ*d) * Real.exp (ρ*x) * f x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hp x hx0)) (edgeWeight_pos y).le
      _ = (edgeWeight y * Real.exp (ρ*d)) * (Real.exp (ρ*x) * f x) := by ring
      _ ≤ ((1+a) * edgeWeight x) * (Real.exp (ρ*x) * f x) :=
        mul_le_mul_of_nonneg_right he (mul_nonneg (Real.exp_pos _).le (hp x hx0))
      _ = _ := by ring
  linarith only [hinc, mul_le_mul_of_nonneg_left (weighted_signal_bound hp hb x).2 ha.le]

/-- For an antitone nonnegative input, if nonnegative kernels of mass one concentrated in any
open interval all give averages of `(1 + t⁺)^(3/2) exp (ρ t) f t` tending to `L`, the weighted
signal itself tends to `L`. -/
theorem edge_squeeze (hr : 0 < ρ) (hf : AntitoneOn f (Set.Ioi 0)) (hm : Measurable f)
    (hp : ∀ t, 0 < t → 0 ≤ f t) (hb : ∀ t, edgeWeight t * ‖edgeSignal ρ f t‖ ≤ C)
    (ha : ∀ a b ε : ℝ, a < b → 0 < ε →
      ∃ K : ℝ → ℝ, (∀ u, 0 ≤ K u) ∧ Integrable K ∧
      (∫ u, K u) = 1 ∧ (∫ u in (Set.Ioo a b)ᶜ, K u) < ε ∧
      Tendsto (fun t : ℝ => ∫ u : ℝ, edgeWeight (t-u) * (edgeSignal ρ f (t-u)).re * K u)
        atTop (𝓝 L)) :
    Tendsto (fun t => edgeWeight t * (edgeSignal ρ f t).re) atTop (𝓝 L) := by
  let F := weightedSignal ρ f
  have hF : Measurable F := weighted_signal_measurable ρ hm
  have hbound (t : ℝ) : F t ∈ Icc 0 C := weighted_signal_bound hp hb t
  have hC : 0 ≤ C := (hbound 0).1.trans (hbound 0).2
  change Tendsto F atTop (𝓝 L)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let a := ε/(4*(C+1))
  have hap : 0 < a := by unfold a; positivity
  have hsmall : 2*a*C < ε/2 := by
    have hprod : a * (4*(C+1)) = ε := div_mul_cancel₀ _ (by positivity : 4*(C+1) ≠ 0)
    linarith only [hprod,hap]
  obtain ⟨d,hd,hnear⟩ := weighted_signal_rise hr hf hp hb hap
  obtain ⟨N,hN⟩ := eventually_atTop.mp hnear
  obtain ⟨P,hP,hiP,hP1,htP,hlP⟩ := ha 0 d a hd hap
  obtain ⟨Q,hQ,hiQ,hQ1,htQ,hlQ⟩ := ha (-d) 0 a (neg_neg_of_pos hd) hap
  have hupper : ∀ᶠ t : ℝ in atTop, (∫ u, F (t-u) * P u) < L + ε/2 :=
    hlP.eventually (gt_mem_nhds (by linarith : L < L + ε/2))
  have hlower : ∀ᶠ t : ℝ in atTop, L - ε/2 < (∫ u, F (t-u) * Q u) :=
    hlQ.eventually (lt_mem_nhds (by linarith : L - ε/2 < L))
  filter_upwards [eventually_ge_atTop N,hupper,hlower] with t ht h₁ h₂
  have hmeas : Measurable (fun u => F (t-u)) := hF.comp (measurable_const.sub measurable_id)
  have hpast (u : ℝ) (hu : u ∈ Ioo 0 d) : F t ≤ F (t-u) + a*C :=
    hN t ht _ ⟨sub_le_sub_left hu.2.le _, sub_le_self _ hu.1.le⟩
  have hfuture (u : ℝ) (hu : u ∈ Ioo (-d) 0) : F (t-u) ≤ F t + a*C := by
    have hle : t ≤ t-u := by linarith [hu.2]
    exact hN _ (ht.trans hle) _ ⟨by linarith [hu.1],hle⟩
  have hleft := integral_mul_le_of_locally_le_of_small_tail (g := fun _ => F t)
    measurable_const hmeas
    (fun _ => hbound t) (fun u => hbound (t-u)) measurableSet_Ioo hap hpast hP hiP hP1 htP
  have hright := integral_mul_le_of_locally_le_of_small_tail (h := fun _ => F t)
    hmeas measurable_const
    (fun u => hbound (t-u)) (fun _ => hbound t) measurableSet_Ioo hap hfuture hQ hiQ hQ1 htQ
  rw [integral_const_mul,hP1,mul_one] at hleft
  rw [integral_const_mul,hQ1,mul_one] at hright
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hleft,hright,h₁,h₂,hsmall]

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
