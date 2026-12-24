/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.OUSemigroupGenerator
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The Ornstein–Uhlenbeck generator at time zero

For a twice continuously differentiable bounded function with bounded derivatives,
the generator can grow linearly. Use one standard normal to represent the transition
at every time. Its first absolute moment supplies a common integrable bound, even
as the transition degenerates at zero. Yang Ye's positive-time backward equation
then gives the right derivative at zero and the integrated equation.

On the domain of the uniform generator, the contraction bound transports the
difference quotient through a second transition. This gives the other reading
of the backward equation for bounded continuous functions in that domain.

## Main results

* `continuousOn_ouSemigroup_of_linear_growth` gives continuity in time on the closed half-line.
* `ouSemigroup_uniform_generator` transports the uniform limit through a transition.
* `ouSemigroup_deriv_of_uniform_limit` identifies the positive-time derivative.
* `ouSemigroup_generator_limit` identifies the pointwise infinitesimal generator.
* `ouSemigroup_dynkin` gives Dynkin's formula in expectation at deterministic times.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 3, Props. 3.5–3.6
* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], ch. 3

## Tags

Ornstein–Uhlenbeck, Markov semigroup, infinitesimal generator, Dynkin formula, MSC 60J60
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace MathFinLib.OUSemigroup

/-- A continuous payoff with linear growth gives a continuous transition expectation
up to time zero. The dominating variable uses the stationary standard deviation. -/
theorem continuousOn_ouSemigroup_of_linear_growth {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hb : 0 ≤ b) (h : ∀ y, |g y| ≤ a + b * |y|)
    {σ κ : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (x : ℝ) :
    ContinuousOn (fun t ↦ ouSemigroup g σ κ t x) (Ici 0) := by
  let X := fun t z : ℝ ↦ Real.exp (-(κ * t)) * x + Real.sqrt (ouVar σ κ t) * z
  let s := Real.sqrt (σ ^ 2 * (1 / (2 * κ)))
  have hx : ∀ t ∈ Ici (0 : ℝ), ∀ z, |X t z| ≤ |x| + s * |z| := by
    intro t ht z
    have he : Real.exp (-(κ * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ.le ht))
    have hv : Real.sqrt (ouVar σ κ t) ≤ s :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (by positivity))
          (sq_nonneg _))
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) he
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have hi : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs
  have hc : ContinuousOn (fun t ↦ ∫ z, g (X t z) ∂gaussianReal 0 1) (Ici 0) := by
    refine continuousOn_of_dominated (F := fun t z ↦ g (X t z))
      (bound := fun z ↦ a + b * (|x| + s * |z|)) ?_ ?_ ?_ ?_
    · intro t _
      exact (hg.comp (show Continuous (X t) by unfold X; fun_prop)).aestronglyMeasurable
    · intro t ht
      filter_upwards with z
      rw [Real.norm_eq_abs]
      exact (h _).trans (by gcongr; exact hx t ht z)
    · exact (integrable_const _).add (((integrable_const _).add (hi.const_mul s)).const_mul b)
    · filter_upwards with z
      exact (hg.comp (show Continuous (fun t ↦ X t z) by
        unfold X ouVar ouHeatTime
        fun_prop)).continuousOn
  refine hc.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hp
  · simp [ouSemigroup_zero, X, ouVar, ouHeatTime]
  · have hl := hasLaw_const_add_mul_of_stdNormal
      (HasLaw.id (μ := gaussianReal 0 1)) (Real.exp (-(κ * t)) * x) (Real.sqrt (ouVar σ κ t))
    refine (ouSemigroup_eq_expectation_of_hasLaw hg hσ hκ hp
      (X := X t) (μ := gaussianReal 0 1) ?_).symm
    have hv : (⟨Real.sqrt (ouVar σ κ t) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
        (ouVar σ κ t).toNNReal := by
      ext
      exact (Real.sq_sqrt (ouVar_pos hσ hκ hp).le).trans
        (Real.coe_toNNReal _ (ouVar_pos hσ hκ hp).le).symm
    rwa [hv] at hl

/-- The spatial derivative appearing in the backward equation is differentiable. -/
theorem differentiableAt_deriv_ouSemigroup {f : ℝ → ℝ} {C : ℝ} (hc : Continuous f)
    (hb : ∀ y, |f y| ≤ C) {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (deriv (fun z ↦ ouSemigroup f σ κ t z)) x := by
  rw [show deriv (fun z ↦ ouSemigroup f σ κ t z) = _ from
    funext fun y ↦ (hasDerivAt_ouSemigroup_x hc hb hσ hκ ht (x := y)).deriv]
  exact (hasDerivAt_ouSemigroup_xx hc hb hσ hκ ht).differentiableAt

/-- The second reading of the backward equation on the uniform generator domain.
The difference quotient converges uniformly to `g`. Contraction transports the
limit past the transition at time `t`, without differentiating `f` in space. -/
theorem ouSemigroup_uniform_generator {f g : ℝ → ℝ} {C : ℝ} (hc : Continuous f)
    (hb : ∀ y, |f y| ≤ C) {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)
    (hg : TendstoUniformly (fun h y ↦ (ouSemigroup f σ κ h y - f y) / h) g (𝓝[>] 0)) :
    TendstoUniformly
        (fun h y ↦ (ouSemigroup (fun z ↦ ouSemigroup f σ κ t z) σ κ h y -
          ouSemigroup f σ κ t y) / h) (fun y ↦ ouSemigroup g σ κ t y) (𝓝[>] 0) := by
  have hcont (h : ℝ) (hh : 0 < h) : Continuous (fun z ↦ ouSemigroup f σ κ h z) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (hasDerivAt_ouSemigroup_x hc hb hσ hκ hh).continuousAt
  have hgc : Continuous g := hg.continuous (Eventually.frequently (by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ((hcont h hh).sub hc).div_const h))
  have hgb : ∃ D, ∀ z, |g z| ≤ D := by
    have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h, hh, he⟩ := (hp.and
      (Metric.tendstoUniformly_iff.mp hg 1 one_pos)).exists
    refine ⟨1 + (C + C) / |h|, fun z ↦ ?_⟩
    have e := he z
    rw [Real.dist_eq] at e
    have htri := dist_triangle (g z) ((ouSemigroup f σ κ h z - f z) / h) 0
    simp only [Real.dist_eq, sub_zero] at htri
    refine htri.trans (add_le_add e.le ?_)
    rw [abs_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
      (abs_ouSemigroup_le hc.measurable hb hσ hκ hh) (hb z))) (abs_nonneg h)
  obtain ⟨D, hD⟩ := hgb
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp hg (ε / 2) (by positivity)]
    with h hh he
  intro x
  let F := fun z ↦ ouSemigroup f σ κ h z
  let R := fun z ↦ (F z - f z) / h - g z
  have hr : ∀ z, |R z| ≤ ε / 2 := fun z ↦ by
    simpa only [Real.dist_eq, abs_sub_comm, R, F] using (he z).le
  have hrc : Continuous R := (((hcont h hh).sub hc).div_const h).sub hgc
  have heq : ouSemigroup R σ κ t x =
      (ouSemigroup F σ κ t x - ouSemigroup f σ κ t x) / h - ouSemigroup g σ κ t x := by
    have hv := ouVar_pos hσ hκ ht
    let m := Real.exp (-(κ * t)) * x
    have hi := integrable_bdd_mul_shift (x := m) hc.measurable hb hv
    have hj := integrable_bdd_mul_shift (x := m) hgc.measurable hD hv
    have hk := integrable_bdd_mul_shift (x := m) (hcont h hh).measurable
      (fun z ↦ abs_ouSemigroup_le (x := z) hc.measurable hb hσ hκ hh) hv
    simp only [ouSemigroup_eq_integral _ _ _ _ _ ht, R, sub_mul, div_mul_eq_mul_div]
    erw [integral_sub ((hk.sub hi).div_const h) hj]
    simp only [Pi.sub_apply]
    erw [integral_div, integral_sub hk hi]
  have hbound := abs_ouSemigroup_le (x := x) hrc.measurable hr hσ hκ ht
  rw [heq, show ouSemigroup F σ κ t x = ouSemigroup f σ κ (t + h) x by
    rw [add_comm, ouSemigroup_comp hc.measurable hb hσ hκ (le_of_lt hh) ht.le]] at hbound
  rw [dist_comm, Real.dist_eq, ← ouSemigroup_comp hc.measurable hb hσ hκ ht.le (le_of_lt hh)]
  exact hbound.trans_lt (half_lt_self hε)

/-- Differentiate in time at a positive time by evaluating the uniform generator identity. -/
theorem ouSemigroup_deriv_of_uniform_limit {f g : ℝ → ℝ} {C : ℝ} (hc : Continuous f)
    (hb : ∀ y, |f y| ≤ C) {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)
    (hg : TendstoUniformly (fun h y ↦ (ouSemigroup f σ κ h y - f y) / h) g (𝓝[>] 0))
    (x : ℝ) :
    deriv (fun u ↦ ouSemigroup f σ κ u x) t = ouSemigroup g σ κ t x := by
  have hd := (hasDerivAt_ouSemigroup_t hc hb hσ hκ ht (x := x)).differentiableAt.hasDerivAt
  refine tendsto_nhds_unique hd.tendsto_slope_zero_right ?_
  refine ((ouSemigroup_uniform_generator hc hb hσ hκ ht hg).tendsto_at x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [← ouSemigroup_comp hc.measurable hb hσ hκ ht.le (le_of_lt hh), smul_eq_mul, div_eq_inv_mul]

variable {f f' f'' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
  (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hf''c : Continuous f'') {C C' C'' : ℝ}
  (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |f' y| ≤ C') (hC'' : ∀ y, |f'' y| ≤ C'')
  {σ κ : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ)

include hf' hf''c hC' hC'' hσ hκ in
/-- The generator on a bounded smooth test function can grow linearly in the state. -/
theorem continuousOn_ouSemigroup_generator (x : ℝ) :
    ContinuousOn (fun t ↦ ouSemigroup (ouGenerator κ σ f' f'') σ κ t x) (Ici 0) := by
  have hc' := continuous_iff_continuousAt.mpr fun y ↦ (hf' y).continuousAt
  have hpos : 0 ≤ C' := (abs_nonneg _).trans (hC' 0)
  refine continuousOn_ouSemigroup_of_linear_growth (a := σ ^ 2 / 2 * C'')
    (b := κ * C') (by unfold ouGenerator; fun_prop) (by positivity) ?_ hσ hκ x
  intro y
  unfold ouGenerator
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul, abs_of_pos hκ, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
  calc
    _ ≤ κ * |y| * C' + σ ^ 2 / 2 * C'' := by gcongr <;> first | exact hC' y | exact hC'' y
    _ = _ := by ring

include hf hf' hf''c hC hC' hC'' hσ hκ

/-- The difference quotient at zero tends to the differential generator pointwise. -/
theorem ouSemigroup_generator_limit (x : ℝ) :
    Tendsto (fun t ↦ (ouSemigroup f σ κ t x - f x) / t) (𝓝[>] 0)
      (𝓝 (ouGenerator κ σ f' f'' x)) := by
  have hfc := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  have hlim := continuousOn_ouSemigroup_generator hf' hf''c hC' hC'' hσ hκ x 0 self_mem_Ici
  have hd : HasDerivWithinAt (fun t ↦ ouSemigroup f σ κ t x)
      (ouGenerator κ σ f' f'' x) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0) ?_ ?_ self_mem_nhdsWithin ?_
    · exact fun t ht ↦
        (hasDerivAt_ouSemigroup_t hfc hC hσ hκ ht).differentiableAt.differentiableWithinAt
    · simpa only [ContinuousWithinAt, ouSemigroup_zero] using
        (ouSemigroup_tendsto_zero hf hC hC' hσ hκ (x := x))
    · have h0 := hlim.mono Ioi_subset_Ici_self
      rw [ContinuousWithinAt, ouSemigroup_zero] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ouSemigroup_deriv_eq_generator hf hf' hf''c hC hC' hC'' hσ hκ ht).symm
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    (hd.mono Ioi_subset_Ici_self)
  refine hs.congr' (.of_forall fun t ↦ ?_)
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul, ouSemigroup_zero]

/-- Dynkin's formula in expectation for a fixed horizon. -/
theorem ouSemigroup_dynkin (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ouSemigroup f σ κ T x - f x =
      ∫ t in (0 : ℝ)..T, ouSemigroup (ouGenerator κ σ f' f'') σ κ t x := by
  have hfc := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  have hc := continuousOn_ouSemigroup_of_linear_growth (a := C) (b := 0) hfc le_rfl
    (by simpa only [zero_mul, add_zero] using hC) hσ hκ x
  have hi := continuousOn_ouSemigroup_generator hf' hf''c hC' hC'' hσ hκ x
  have hint := (hi.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)).intervalIntegrable_of_Icc
    (μ := volume) hT
  symm
  rw [← ouSemigroup_zero f σ κ x]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (hc.mono Icc_subset_Ici_self) ?_ hint
  intro t ht
  rw [← ouSemigroup_deriv_eq_generator hf hf' hf''c hC hC' hC'' hσ hκ ht.1]
  exact (hasDerivAt_ouSemigroup_t hfc hC hσ hκ ht.1).differentiableAt.hasDerivAt

end MathFinLib.OUSemigroup
