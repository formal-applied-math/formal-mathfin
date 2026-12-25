/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.SolutionMean

/-!
# The backward Kolmogorov equation of a diffusion with Lipschitz coefficients

Let `X` solve `dX = b(t, X) dt + σ(t, X) dB` for a finite Brownian family, with coefficients that
are Lipschitz in the state and continuous. Let `w(s, x) = E[g(X_T)]` for the solution that is at `x`
at the time `s`. This file proves: **if** the partial derivatives of `w` in the state of the orders
one and two exist on `[0, T] × ℝ^ι` and are continuous there in time and state and bounded, **then**
`w` is differentiable in time and

`w_t + b · w_x + ½ tr(σσᵀ w_xx) = 0`.

Whether these derivatives exist is another question. For smooth `b`, `σ` and `g` the answer is in
`MathFinLib.Probability.Brownian.SDE.TransitionRegularity`; the diffusion matrix may be degenerate
there and here.

## The proof

The function `w` is given by the transition law, and by the Chapman–Kolmogorov equation `w(s, x)` is
the mean of `w(s + h, ·)` at the solution that starts at `x` at the time `s` and runs for `h`. Itô's
formula for the function `w(s + h, ·)` of the state gives the difference quotient in time, and its
limit for `h → 0` is the derivative from the right. A continuous function with a continuous
derivative from the right is differentiable.

## Main definitions

* `HasBoundedSpaceDerivs`: partial derivatives in the state of the orders one and two that are
  bounded and continuous in time and state.

## Main results

* `HasBoundedSpaceDerivs.hasC12On_of_eq_integral_transitionKernel`: `w` is of class `C^{1,2}` and
  solves the equation.
* `HasBoundedSpaceDerivs.hasC12On_of_eq_integral_transitionKernel_of_le`: the same on `[0, T']` for
  some `T' ≤ T`, if the derivatives are bounded there only.
* `HasBoundedSpaceDerivs.hasDerivWithinAt_time`: the derivative in time, one-sided at the ends.

## References

* [A. Friedman, *Stochastic Differential Equations and Applications*, Volume 1][Friedman1975SDE],
  chapter 5

## Tags

backward Kolmogorov equation, transition kernel, Chapman–Kolmogorov equation, generator, Markov
semigroup, MSC 60J60, MSC 35K10
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open scoped NNReal ENNReal

namespace MathFinLib

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T K C : ℝ≥0}
  {g : (ι → ℝ) → ℝ} {w : ℝ × (ι → ℝ) → ℝ} {w_x : ι → ℝ × (ι → ℝ) → ℝ}
  {w_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}

/-- `w_x` and `w_xx` are the first and the second partial derivatives of `w` in the space variables
on `U`, continuous there in time and state together and at most `C` in absolute value. Nothing is
asked in the time variable. -/
structure HasBoundedSpaceDerivs (w : ℝ × (ι → ℝ) → ℝ) (w_x : ι → ℝ × (ι → ℝ) → ℝ)
    (w_xx : ι → ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) (C : ℝ≥0) : Prop where
  space : ∀ i, ∀ p ∈ U, HasLineDerivAt ℝ w (w_x i p) p (0, Pi.single i 1)
  space_space : ∀ i k, ∀ p ∈ U, HasLineDerivAt ℝ (w_x i) (w_xx i k p) p (0, Pi.single k 1)
  continuousOn_space : ∀ i, ContinuousOn (w_x i) U
  continuousOn_space_space : ∀ i k, ContinuousOn (w_xx i k) U
  abs_space_le : ∀ i, ∀ p ∈ U, |w_x i p| ≤ C
  abs_space_space_le : ∀ i k, ∀ p ∈ U, |w_xx i k p| ≤ C

namespace HasBoundedSpaceDerivs

variable (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C)
include hd

omit [Fintype ι] in
private theorem slice {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) :
    (∀ i z, HasLineDerivAt ℝ (fun y ↦ w (s, y)) (w_x i (s, z)) z (Pi.single i 1)) ∧
      (∀ i k z, HasLineDerivAt ℝ (fun y ↦ w_x i (s, y)) (w_xx i k (s, z)) z (Pi.single k 1)) ∧
      (∀ i, Continuous fun z ↦ w_x i (s, z)) ∧ ∀ i k, Continuous fun z ↦ w_xx i k (s, z) := by
  have h1 {f : ℝ × (ι → ℝ) → ℝ} (hf : ContinuousOn f (Icc 0 (T : ℝ) ×ˢ univ)) :
      Continuous fun z ↦ f (s, z) := by
    rw [← continuousOn_univ]
    exact hf.comp (Continuous.prodMk_right s).continuousOn fun z _ ↦ ⟨hs, mem_univ z⟩
  exact ⟨fun i z ↦ by simpa [HasLineDerivAt] using hd.space i (s, z) ⟨hs, mem_univ z⟩,
    fun i k z ↦ by simpa [HasLineDerivAt] using hd.space_space i k (s, z) ⟨hs, mem_univ z⟩,
    fun i ↦ h1 (hd.continuousOn_space i), fun i k ↦ h1 (hd.continuousOn_space_space i k)⟩

/-- A function with bounded partial derivatives in space is Lipschitz in space, uniformly in time.
-/
theorem lipschitzWith {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) :
    LipschitzWith (Fintype.card ι * C) fun z ↦ w (s, z) :=
  lipschitzWith_of_hasLineDerivAt (hd.slice hs).1 (hd.slice hs).2.2.1
    fun i z ↦ hd.abs_space_le i _ ⟨hs, mem_univ z⟩

/-- A function with bounded partial derivatives in space, continuous in time and state, grows at
most linearly, uniformly in time. -/
theorem exists_abs_le (hw : ContinuousOn w (Icc 0 (T : ℝ) ×ˢ univ)) :
    ∃ A : ℝ, ∀ p ∈ Icc 0 (T : ℝ) ×ˢ univ, |w p| ≤ A * (‖p.2‖ + 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t : ℝ ↦ w (t, 0))
    (hw.comp (by fun_prop) fun t ht ↦ ⟨ht, mem_univ _⟩)
  refine ⟨M + (Fintype.card ι * C : ℝ≥0), fun p hp ↦
    (norm_le_mul_norm_add_one_of_lipschitzWith (hd.lipschitzWith hp.1) p.2).trans ?_⟩
  gcongr
  exact hM p.1 hp.1

end HasBoundedSpaceDerivs

/-- **The function between two times.** Let `w (s, x)` be the mean of `g` under the transition law
from `s` to `T`, with bounded space derivatives, and let `Y` solve the equation moved by `s`, from
`x`. Then `w (s, x) - w (s + h, x)` is `E ∫₀ʰ (½ tr(σσᵀ w_xx) + b · w_x) dr`, where the coefficients
are taken at `(s + r, Y r)` and the derivatives of `w` at `(s + h, Y r)`. -/
private theorem HasBoundedSpaceDerivs.eq_add_integral
    (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C) (hc : IsLipschitzCoeff b σ)
    (hw : ∀ s : ℝ≥0, s ≤ T → ∀ x, w (s, x) = ∫ z, g z ∂transitionKernel hc s T x)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ P}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {s h : ℝ≥0} (hh : s + h ≤ T)
    {Y : Ω → C(ℝ≥0, ι → ℝ)} (hY : SolvesSDE hB (fun t ↦ b (s + t)) (fun t ↦ σ (s + t)) Y)
    {x : ι → ℝ} (hx : ∀ᵐ ω ∂P, Y ω 0 = x) :
    Integrable (fun ω ↦ ∫ r in Ioc 0 h, itoDriftND 0 w_x w_xx (((s + h : ℝ≥0) : ℝ), Y ω r)
        (b (s + r) (Y ω r)) (σ (s + r) (Y ω r)) ∂timeMeasure) P ∧
      w (s, x) = w (((s + h : ℝ≥0) : ℝ), x) + ∫ ω, ∫ r in Ioc 0 h, itoDriftND 0 w_x w_xx
        (((s + h : ℝ≥0) : ℝ), Y ω r) (b (s + r) (Y ω r)) (σ (s + r) (Y ω r)) ∂timeMeasure ∂P := by
  have hmem (t : ℝ≥0) (ht : t ≤ T) : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.2, ht⟩
  have hTg : (fun z ↦ w ((T : ℝ), z)) = g := funext fun z ↦ by
    rw [hw T le_rfl, transitionKernel_of_le hc le_rfl, integral_dirac]
  have hgL : LipschitzWith (Fintype.card ι * C) g := hTg ▸ hd.lipschitzWith (hmem T le_rfl)
  have hgA (z : ι → ℝ) : |g z| ≤ (‖g 0‖ + (Fintype.card ι * C : ℝ≥0)) * (‖z‖ + 1) ^ 1 := by
    simpa using norm_le_mul_norm_add_one_of_lipschitzWith hgL z
  obtain ⟨K, hK⟩ := hc.shift s h
  have hS := hd.slice (hmem _ hh)
  obtain ⟨h1, h2⟩ := ((hY h).congr_start hx).integral_comp_eq hBc hK hS.1 hS.2.1 hS.2.2.1 hS.2.2.2
    (fun i z ↦ hd.abs_space_le i _ ⟨hmem _ hh, mem_univ z⟩)
    (fun i k z ↦ hd.abs_space_space_le i k _ ⟨hmem _ hh, mem_univ z⟩) le_rfl
  refine ⟨h1, Eq.trans ?_ h2⟩
  have hm : Measurable fun ω ↦ Y ω (s + h - s) :=
    (ContinuousMap.measurable_eval _).comp hY.measurable
  have h3 : ∫ y, w (((s + h : ℝ≥0) : ℝ), y) ∂transitionKernel hc s (s + h) x = w (s, x) := by
    rw [hw s (le_self_add.trans hh), ← integral_integral_transitionKernel hc hgL.continuous hgA
      le_self_add hh]
    exact integral_congr_ae (ae_of_all _ fun y ↦ hw _ hh y)
  rw [← h3, ← hY.map_eq_transitionKernel hc hBc hx, integral_map hm.aemeasurable
    (hd.lipschitzWith (hmem _ hh)).continuous.aestronglyMeasurable, add_tsub_cancel_left]

omit [DecidableEq ι] in
private theorem tendsto_itoDriftND_zero {α : Type*} {l : Filter α} {q : α → ℝ × (ι → ℝ)}
    {p : ℝ × (ι → ℝ)} {a : α → ι → ℝ} {a₀ : ι → ℝ} {c : α → ι → J → ℝ} {c₀ : ι → J → ℝ}
    (hx : ∀ i, Tendsto (fun y ↦ w_x i (q y)) l (𝓝 (w_x i p)))
    (hxx : ∀ i k, Tendsto (fun y ↦ w_xx i k (q y)) l (𝓝 (w_xx i k p)))
    (ha : Tendsto a l (𝓝 a₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun y ↦ itoDriftND 0 w_x w_xx (q y) (a y) (c y)) l
      (𝓝 (itoDriftND 0 w_x w_xx p a₀ c₀)) := by
  have hc' (i : ι) (j : J) : Tendsto (fun y ↦ c y i j) l (𝓝 (c₀ i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc i) j
  simp only [itoDriftND, Pi.zero_apply]
  exact (tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦
    (hx i).mul (tendsto_pi_nhds.1 ha i))).add (tendsto_const_nhds.mul (tendsto_finsetSum _
      fun i _ ↦ tendsto_finsetSum _ fun k _ ↦ (hxx i k).mul (tendsto_finsetSum _
        fun j _ ↦ (hc' i j).mul (hc' k j))))

private theorem abs_setIntegral_timeMeasure_le {f : ℝ≥0 → ℝ} {h : ℝ≥0} {A : ℝ}
    (hf : ∀ r ∈ Ioc 0 h, |f r| ≤ A) : |∫ r in Ioc 0 h, f r ∂timeMeasure| ≤ A * h := by
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := timeMeasure) (s := Ioc 0 h) (f := f)
    (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top) hf
  rwa [Measure.real, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg h)] at h1

/-- The mean over a short time interval, of functions that also depend on its length. -/
private theorem tendsto_inv_mul_setIntegral_timeMeasure {H : ℝ → ℝ≥0 → ℝ} {s c : ℝ}
    (hH : ∀ᶠ t in 𝓝[>] s, Continuous (H t))
    (h : Tendsto (Function.uncurry H) (𝓝[>] s ×ˢ 𝓝 0) (𝓝 c)) :
    Tendsto (fun t ↦ (t - s)⁻¹ * ∫ r in Ioc 0 (t - s).toNNReal, H t r ∂timeMeasure) (𝓝[>] s)
      (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    eventually_prod_iff.1 (Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, hQδ⟩ := Metric.eventually_nhds_iff.1 hQ
  filter_upwards [hH, hP, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right s hδ))] with t ht hPt hst htδ
  have h0 : 0 < t - s := sub_pos.2 hst
  have h1 : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ h0.le
  have h2 := abs_setIntegral_timeMeasure_le (f := fun r ↦ H t r - c) (h := (t - s).toNNReal)
    (A := ε / 2) fun r hr ↦ (hPQ hPt (hQδ (by
      have h3 : (r : ℝ) ≤ t - s := h1 ▸ NNReal.coe_le_coe.2 hr.2
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)]
      linarith [show t < s + δ from htδ]))).le
  rw [integral_sub (ht.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
    Ioc_subset_Icc_self) (integrableOn_const (by
      rw [timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top)), setIntegral_const, Measure.real, timeMeasure_Ioc,
    NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg _), h1, smul_eq_mul] at h2
  rw [Real.dist_eq, show (t - s)⁻¹ * ∫ r in Ioc 0 (t - s).toNNReal, H t r ∂timeMeasure
    - c = (t - s)⁻¹ * (∫ r in Ioc 0 (t - s).toNNReal, H t r ∂timeMeasure - (t - s) * c) by
      field_simp, abs_mul, abs_of_pos (inv_pos.2 h0)]
  calc _ ≤ (t - s)⁻¹ * (ε / 2 * (t - s)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

namespace HasBoundedSpaceDerivs

private theorem abs_itoDriftND_le (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C)
    {U : ℝ≥0} (hK : LipschitzCoeff b σ U K) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) {r : ℝ≥0}
    (hr : r ≤ U) {z : ι → ℝ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) :
    |itoDriftND 0 w_x w_xx (t, z) (b r z) (σ r z)| ≤ C * (Fintype.card ι * K
      + Fintype.card ι * (Fintype.card ι * (Fintype.card J * (K : ℝ) ^ 2))) * (ρ + 1) ^ 2 :=
  abs_itoDriftND_zero_le C.2 (by linarith [norm_nonneg z])
    (fun i ↦ hd.abs_space_le i _ ⟨ht, mem_univ z⟩)
    (fun i k ↦ hd.abs_space_space_le i k _ ⟨ht, mem_univ z⟩)
    ((hK.norm_drift_le hr _).trans (by gcongr)) ((hK.norm_diffusion_le hr _).trans (by gcongr))

/-- Lipschitz in time, with a constant that depends on the point. -/
private theorem exists_lipschitzOnWith
    (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C) (hc : IsLipschitzCoeff b σ)
    (hw : ∀ s : ℝ≥0, s ≤ T → ∀ x, w (s, x) = ∫ z, g z ∂transitionKernel hc s T x) (x : ι → ℝ) :
    ∃ A : ℝ≥0, LipschitzOnWith A (fun t : ℝ ↦ w (t, x)) (Icc 0 (T : ℝ)) := by
  obtain ⟨K, hK⟩ := hc (T + T)
  let M : ℝ := C * (Fintype.card ι * K
    + Fintype.card ι * (Fintype.card ι * (Fintype.card J * (K : ℝ) ^ 2)))
  let A : ℝ := M * (2 * (lpConst ι J T K 2 * (‖x‖ ^ 2 + K ^ 2 * T) + 1))
  have hM : 0 ≤ M := by positivity
  have hA : 0 ≤ A := by positivity
  have h1 (s h : ℝ≥0) (hh : s + h ≤ T) :
      |w (s, x) - w (((s + h : ℝ≥0) : ℝ), x)| ≤ A * h := by
    obtain ⟨Ω, _, P, _, ℱ, B, hB, Y, hBc, hY⟩ := (hc.shift s).exists_solvesSDE_from
    obtain ⟨hX, hx⟩ := hY x
    have hK' : LipschitzCoeff (fun t ↦ b (s + t)) (fun t ↦ σ (s + t)) T K :=
      hK.shift (add_le_add_left (le_self_add.trans hh) T)
    obtain ⟨R, -, hR, hRi, hRA⟩ := ((hX T).congr_start hx).exists_norm_le_integral_pow_le hBc hK'
    rw [(hd.eq_add_integral hc hw hBc hh hX hx).2, add_sub_cancel_left, ← Real.norm_eq_abs]
    have hhT : h ≤ T := le_add_self.trans hh
    calc _ ≤ ∫ ω, M * (R ω + 1) ^ 2 * h ∂P := by
          refine norm_integral_le_of_norm_le (((hRi 2).const_mul M).mul_const (h : ℝ)) ?_
          filter_upwards [hR] with ω hω
          exact abs_setIntegral_timeMeasure_le fun r hr ↦ hd.abs_itoDriftND_le hK'
            ⟨NNReal.coe_nonneg _, hh⟩ (hr.2.trans hhT) (hω r (hr.2.trans hhT))
      _ = M * (∫ ω, (R ω + 1) ^ 2 ∂P) * h := by
          rw [integral_mul_const, integral_const_mul]
      _ ≤ A * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using hRA 2 le_rfl) hM)
            (NNReal.coe_nonneg h)
  have h2 {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      |w (s, x) - w (t, x)| ≤ A * (t - s) := by
    lift s to ℝ≥0 using hs
    lift t to ℝ≥0 using s.2.trans hst
    obtain ⟨h, rfl⟩ := exists_add_of_le (NNReal.coe_le_coe.1 hst)
    simpa using h1 s h (NNReal.coe_le_coe.1 ht)
  refine ⟨A.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hA]
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 hst)]
    exact h2 hs.1 hst ht.2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    exact h2 ht.1 hst hs.2

/-- The derivative from the right in time. -/
private theorem hasDerivWithinAt_Ioi
    (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C) (hc : IsLipschitzCoeff b σ)
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ))
    (hw : ∀ s : ℝ≥0, s ≤ T → ∀ x, w (s, x) = ∫ z, g z ∂transitionKernel hc s T x) {s : ℝ≥0}
    (hs : s < T) (x : ι → ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ w (t, x)) (-itoDriftND 0 w_x w_xx (s, x) (b s x) (σ s x))
      (Ioi (s : ℝ)) s := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, Y, hBc, hY⟩ := (hc.shift s).exists_solvesSDE_from
  obtain ⟨hX, hx⟩ := hY x
  obtain ⟨K, hK⟩ := hc.shift s T
  obtain ⟨R, -, hR, hRi, -⟩ := ((hX T).congr_start hx).exists_norm_le_integral_pow_le hBc hK
  let F (t : ℝ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    itoDriftND 0 w_x w_xx (t, Y x ω r) (b (s + r) (Y x ω r)) (σ (s + r) (Y x ω r))
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (s : ℝ), t ∈ Ioc (s : ℝ) T := Ioc_mem_nhdsGT hs
  have hcoe {t : ℝ} (ht : t ∈ Ioc (s : ℝ) T) : ((s + (t - s).toNNReal : ℝ≥0) : ℝ) = t := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 ht.1.le), add_sub_cancel]
  have hle {t : ℝ} (ht : t ∈ Ioc (s : ℝ) T) : s + (t - s).toNNReal ≤ T :=
    NNReal.coe_le_coe.1 ((hcoe ht).trans_le ht.2)
  have hrep {t : ℝ} (ht : t ∈ Ioc (s : ℝ) T) := hd.eq_add_integral hc hw hBc (hle ht) hX hx
  have hlim : Tendsto (fun t : ℝ ↦ ∫ ω, (t - s)⁻¹ * ∫ r in Ioc 0 (t - s).toNNReal, F t r ω
      ∂timeMeasure ∂P) (𝓝[>] (s : ℝ))
      (𝓝 (∫ _ω, itoDriftND 0 w_x w_xx (s, x) (b s x) (σ s x) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ C * (Fintype.card ι * K
      + Fintype.card ι * (Fintype.card ι * (Fintype.card J * (K : ℝ) ^ 2))) * (R ω + 1) ^ 2)
      ?_ ?_ ((hRi 2).const_mul _) ?_
    · filter_upwards [hmem] with t ht
      have h1 := (hrep ht).1
      rw [hcoe ht] at h1
      exact h1.aestronglyMeasurable.const_mul _
    · filter_upwards [hmem] with t ht
      filter_upwards [hR] with ω hω
      have h0 : 0 < t - s := sub_pos.2 ht.1
      have hT : (t - s).toNNReal ≤ T := le_add_self.trans (hle ht)
      have h1 := abs_setIntegral_timeMeasure_le (f := fun r ↦ F t r ω) (h := (t - s).toNNReal)
        fun r hr ↦ hd.abs_itoDriftND_le hK ⟨s.2.trans ht.1.le, ht.2⟩ (hr.2.trans hT)
          (hω r (hr.2.trans hT))
      rw [Real.coe_toNNReal _ h0.le] at h1
      rw [norm_mul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_comm]
      exact h1
    · filter_upwards [hx] with ω hω
      have hYc := (Y x ω).continuous
      refine tendsto_inv_mul_setIntegral_timeMeasure (H := fun t r ↦ F t r ω) ?_ ?_
      · filter_upwards [hmem] with t ht
        have h1 := hd.slice ⟨s.2.trans ht.1.le, ht.2⟩
        refine continuous_iff_continuousAt.2 fun r ↦ tendsto_itoDriftND_zero
          (fun i ↦ ((h1.2.2.1 i).comp hYc).tendsto r)
          (fun i k ↦ ((h1.2.2.2 i k).comp hYc).tendsto r) ?_ ?_
        · exact (hbc.comp ((continuous_const.add continuous_id).prodMk hYc)).tendsto r
        · exact (hσc.comp ((continuous_const.add continuous_id).prodMk hYc)).tendsto r
      · have h2 : Tendsto (fun q : ℝ × ℝ≥0 ↦ Y x ω q.2) (𝓝[>] (s : ℝ) ×ˢ 𝓝 0) (𝓝 x) := by
          have h1 := (hYc.tendsto 0).comp (tendsto_snd (f := 𝓝[>] (s : ℝ)) (g := 𝓝 (0 : ℝ≥0)))
          rwa [hω] at h1
        have h3 : Tendsto (fun q : ℝ × ℝ≥0 ↦ s + q.2) (𝓝[>] (s : ℝ) ×ˢ 𝓝 0) (𝓝 s) := by
          simpa using (tendsto_const_nhds (x := s)).add
            (tendsto_snd (f := 𝓝[>] (s : ℝ)) (g := 𝓝 (0 : ℝ≥0)))
        have h4 : Tendsto (fun q : ℝ × ℝ≥0 ↦ (q.1, Y x ω q.2)) (𝓝[>] (s : ℝ) ×ˢ 𝓝 0)
            (𝓝[Icc 0 (T : ℝ) ×ˢ univ] ((s : ℝ), x)) :=
          tendsto_nhdsWithin_iff.2 ⟨((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp
            tendsto_fst).prodMk_nhds h2, (tendsto_fst.eventually hmem).mono fun q hq ↦
              ⟨⟨s.2.trans hq.1.le, hq.2⟩, mem_univ _⟩⟩
        have h5 : ((s : ℝ), x) ∈ Icc 0 (T : ℝ) ×ˢ (univ : Set (ι → ℝ)) :=
          ⟨⟨s.2, hs.le⟩, mem_univ _⟩
        exact tendsto_itoDriftND_zero (fun i ↦ (hd.continuousOn_space i _ h5).tendsto.comp h4)
          (fun i k ↦ (hd.continuousOn_space_space i k _ h5).tendsto.comp h4)
          ((hbc.tendsto (s, x)).comp (h3.prodMk_nhds h2))
          ((hσc.tendsto (s, x)).comp (h3.prodMk_nhds h2))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  rw [integral_const, probReal_univ, one_smul] at hlim
  refine hlim.neg.congr' ?_
  filter_upwards [hmem] with t ht
  have h1 := (hrep ht).2
  rw [hcoe ht] at h1
  rw [slope_def_field, h1, integral_const_mul]
  simp only [F]
  ring

omit [DecidableEq ι] in
private theorem continuousOn_itoDriftND_zero {U : Set (ℝ × (ι → ℝ))}
    (hx : ∀ i, ContinuousOn (w_x i) U) (hxx : ∀ i k, ContinuousOn (w_xx i k) U)
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ)) :
    ContinuousOn (fun p ↦ itoDriftND 0 w_x w_xx p (b p.1.toNNReal p.2) (σ p.1.toNNReal p.2)) U :=
  have h : Continuous fun p : ℝ × (ι → ℝ) ↦ (p.1.toNNReal, p.2) := by fun_prop
  fun p hp ↦ tendsto_itoDriftND_zero (fun i ↦ (hx i p hp).tendsto)
    (fun i k ↦ (hxx i k p hp).tendsto) (hbc.comp h).continuousAt.continuousWithinAt.tendsto
    (hσc.comp h).continuousAt.continuousWithinAt.tendsto

/-- **The derivative in time**, on the closed interval: two-sided for `0 < t < T`, from the right at
`t = 0` and from the left at `t = T`. It is `-(½ tr(σσᵀ w_xx) + b · w_x)`. -/
theorem hasDerivWithinAt_time
    (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C) (hc : IsLipschitzCoeff b σ)
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ))
    (hw : ∀ s : ℝ≥0, s ≤ T → ∀ x, w (s, x) = ∫ z, g z ∂transitionKernel hc s T x) {t : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) (x : ι → ℝ) :
    HasDerivWithinAt (fun t ↦ w (t, x))
      (-itoDriftND 0 w_x w_xx (t, x) (b t.toNNReal x) (σ t.toNNReal x)) (Icc 0 (T : ℝ)) t := by
  let φ (p : ℝ × (ι → ℝ)) : ℝ := itoDriftND 0 w_x w_xx p (b p.1.toNNReal p.2) (σ p.1.toNNReal p.2)
  have hφ : ContinuousOn (fun t ↦ -φ (t, x)) (Icc 0 (T : ℝ)) :=
    ((continuousOn_itoDriftND_zero hd.continuousOn_space hd.continuousOn_space_space hbc hσc).comp
      (Continuous.prodMk_left x).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩).neg
  let ψ : ℝ → ℝ := IccExtend (NNReal.coe_nonneg T) ((Icc 0 (T : ℝ)).domRestrict fun t ↦ -φ (t, x))
  have hψ : Continuous ψ := (continuousOn_iff_continuous_domRestrict.1 hφ).Icc_extend'
  have hψe {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) : ψ s = -φ (s, x) := IccExtend_of_mem _ _ hs
  have hI (s : ℝ) : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, ψ r) (ψ s) s :=
    (hψ.integral_hasStrictDerivAt 0 s).hasDerivAt
  obtain ⟨A, hA⟩ := hd.exists_lipschitzOnWith hc hw x
  have h1 := constant_of_has_deriv_right_zero (a := 0) (b := (T : ℝ))
    (f := fun s ↦ w (s, x) - ∫ r in (0 : ℝ)..s, ψ r)
    (hA.continuousOn.sub fun s _ ↦ (hI s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  · have h2 (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
        w (s, x) = (w (0, x) - ∫ r in (0 : ℝ)..0, ψ r) + ∫ r in (0 : ℝ)..s, ψ r := by
      rw [← h1 s hs, sub_add_cancel]
    refine HasDerivWithinAt.congr ?_ h2 (h2 t ht)
    simpa only [hψe ht] using ((hI t).const_add _).hasDerivWithinAt
  · have h2 := hd.hasDerivWithinAt_Ioi hc hbc hσc hw (s := s.toNNReal)
      (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs.1]; exact hs.2) x
    rw [Real.coe_toNNReal _ hs.1] at h2
    have h3 := h2.sub (hI s).hasDerivWithinAt
    rw [hψe (Ico_subset_Icc_self hs), sub_self] at h3
    exact hasDerivWithinAt_Ioi_iff_Ici.1 h3

/-- The derivative in time between the ends of the interval. -/
theorem hasDerivAt_time
    (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C) (hc : IsLipschitzCoeff b σ)
    (hbc : Continuous (Function.uncurry b)) (hσc : Continuous (Function.uncurry σ))
    (hw : ∀ s : ℝ≥0, s ≤ T → ∀ x, w (s, x) = ∫ z, g z ∂transitionKernel hc s T x) {t : ℝ}
    (ht : t ∈ Ioo 0 (T : ℝ)) (x : ι → ℝ) :
    HasDerivAt (fun t ↦ w (t, x)) (-itoDriftND 0 w_x w_xx (t, x) (b t.toNNReal x) (σ t.toNNReal x))
      t :=
  (hd.hasDerivWithinAt_time hc hbc hσc hw (Ioo_subset_Icc_self ht) x).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- **From the transition kernel to the backward equation.** Let the coefficients be Lipschitz and
continuous in time and state together. Let `w (s, x)`, for `s ≤ T`, be the mean of `g` at the time
`T` for the solution that is at `x` at the time `s`. If the partial derivatives of `w` in the space
variables of the orders one and two exist on `[0, T] × ℝ^ι`, are continuous there and bounded, then
`w` is `C^{1,2}`, and its derivative in time is `-(½ tr(σσᵀ w_xx) + b · w_x)`. Nothing is asked of
`w` in the time variable, and nothing of `g`, which is `w (T, ·)`.

The derivative in time is two-sided for `0 < t < T`. At `t = 0` and `t = T` the statement says that
the function given as `w_t` is continuous up to the ends (`HasC12On` asks for the time derivative in
the interior only); the one-sided derivatives there are `hasDerivWithinAt_time`. -/
theorem hasC12On_of_eq_integral_transitionKernel
    (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T : ℝ) ×ˢ univ) C)
    (hc : IsLipschitzCoeff b σ) (hbc : Continuous (Function.uncurry b))
    (hσc : Continuous (Function.uncurry σ))
    (hw : ∀ s : ℝ≥0, s ≤ T → ∀ x, w (s, x) = ∫ z, g z ∂transitionKernel hc s T x) :
    HasC12On w (fun p ↦ -itoDriftND 0 w_x w_xx p (b p.1.toNNReal p.2) (σ p.1.toNNReal p.2)) w_x w_xx
      (Icc 0 (T : ℝ) ×ˢ univ) where
  time p hp := by
    rw [interior_prod_eq, interior_Icc, interior_univ] at hp
    have h := hd.hasDerivAt_time hc hbc hσc hw hp.1 p.2
    have h1 : HasDerivAt (fun r : ℝ ↦ p.1 + r) 1 0 := (hasDerivAt_id 0).const_add _
    have h2 := HasDerivAt.comp (0 : ℝ) (h₂ := fun t ↦ w (t, p.2)) (by simpa using h) h1
    have h3 (r : ℝ) : p + r • ((1 : ℝ), (0 : ι → ℝ)) = (p.1 + r, p.2) := by ext <;> simp
    simpa only [HasLineDerivAt, h3, mul_one, Function.comp_def] using h2
  space := hd.space
  space_space := hd.space_space
  continuousOn := continuousOn_prod_of_continuousOn_lipschitzOnWith' _ (Fintype.card ι * C)
    (fun _ hs ↦ (hd.lipschitzWith hs).lipschitzOnWith) fun x _ ↦
      (hd.exists_lipschitzOnWith hc hw x).choose_spec.continuousOn
  continuousOn_time := (continuousOn_itoDriftND_zero hd.continuousOn_space
    hd.continuousOn_space_space hbc hσc).neg
  continuousOn_space := hd.continuousOn_space
  continuousOn_space_space := hd.continuousOn_space_space

/-- **The backward equation before the horizon.** Here the derivatives in space are bounded on
`[0, T'] × ℝ^ι` only, for some `T' ≤ T`, while `w (s, x)` is still the mean of `g` at the time `T`;
the function `g` is continuous and of polynomial growth. This is meant for a `g` with a kink, for
which the second derivatives of `w` need not have a bound up to the time `T`. -/
theorem hasC12On_of_eq_integral_transitionKernel_of_le {T' : ℝ≥0}
    (hd : HasBoundedSpaceDerivs w w_x w_xx (Icc 0 (T' : ℝ) ×ˢ univ) C)
    (hc : IsLipschitzCoeff b σ) (hbc : Continuous (Function.uncurry b))
    (hσc : Continuous (Function.uncurry σ)) (hg : Continuous g) {A : ℝ} {m : ℕ}
    (hA : ∀ z, |g z| ≤ A * (‖z‖ + 1) ^ m) (hT : T' ≤ T)
    (hw : ∀ s : ℝ≥0, s ≤ T' → ∀ x, w (s, x) = ∫ z, g z ∂transitionKernel hc s T x) :
    HasC12On w (fun p ↦ -itoDriftND 0 w_x w_xx p (b p.1.toNNReal p.2) (σ p.1.toNNReal p.2)) w_x w_xx
      (Icc 0 (T' : ℝ) ×ˢ univ) :=
  hd.hasC12On_of_eq_integral_transitionKernel (g := fun y ↦ w ((T' : ℝ), y)) hc hbc hσc
    fun s hs x ↦ by
      rw [hw s hs, ← integral_integral_transitionKernel hc hg hA hs hT]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (hw T' le_rfl y).symm)

end HasBoundedSpaceDerivs

end MathFinLib
