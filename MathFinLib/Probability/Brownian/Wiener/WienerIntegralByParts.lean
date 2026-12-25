/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralRiemannBridgeAdapted
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto

/-!
# The Wiener integral of a smooth kernel, by parts

For a Brownian motion `B` with continuous paths and a deterministic `C¹` kernel `g`, the Wiener
integral of `g` on `(0, t]` is, almost surely, the pathwise integration by parts

  `∫₀ᵗ g dB = g(t) B_t - ∫₀ᵗ g'(s) B_s ds`

(with `B_0 = 0`). The Riemann–Itô sums `∑ g(t_k)(B_{t_{k+1}} - B_{t_k})` converge in measure to the
Wiener integral (`tendstoInMeasure_riemannσ`) and, by Abel summation and the uniform continuity of
the path, pathwise to the right-hand side.

## Main definitions

* `MathFinLib.WienerByParts.kernelLp`: a continuous kernel as an element of `L²((0, t])`.

## Main results

* `MathFinLib.WienerByParts.tendsto_riemann_byParts`: the deterministic Abel summation, for a
  continuous path `β` and a `C¹` function `g`, the Riemann sums on the uniform partitions tend to
  `g(T) β(T) - g(0) β(0) - ∫₀ᵀ g' β`.
* `MathFinLib.WienerByParts.wienerIntegralLp_kernelLp_ae_eq`: the Wiener integral of `g` is almost
  surely `g(t) B_t - ∫₀ᵗ g'(s) B_s ds`.

## References

* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

Wiener integral, integration by parts, Riemann sums, deterministic integrand, MSC 60H05
-/

@[expose] public section

namespace MathFinLib.WienerByParts

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (ae_fst_mem_Ioc_trimMeasureT)
open ItoIntegralL2 ItoIntegralRiemannBridge WienerIntegralIto WienerIntegralL2
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)

/-- **Abel summation along the uniform partitions.** For a continuous path `β` and a `C¹` function
`g`, the Riemann sums `∑ g(t_k)(β(t_{k+1}) - β(t_k))` on the uniform partitions of `[0, T]` tend to
`g(T) β(T) - g(0) β(0) - ∫₀ᵀ g' β`. -/
theorem tendsto_riemann_byParts {β g g' : ℝ → ℝ} (hβ : Continuous β)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
        g (unifPart T n k) * (β (unifPart T n (k + 1)) - β (unifPart T n k))) atTop
      (𝓝 (g T * β T - g 0 * β 0 - ∫ s in (0 : ℝ)..(T : ℝ), g' s * β s)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'.continuousOn : ContinuousOn g' (Icc (0 : ℝ) T))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, T.coe_nonneg⟩)
  have hUC := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hβ.continuousOn :
      UniformContinuousOn β (Icc (0 : ℝ) T))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < 2 * ((T : ℝ) * C + 1) := by positivity
  obtain ⟨δ, hδ, hδβ⟩ := hUC (ε / (2 * ((T : ℝ) * C + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set e := ε / (2 * ((T : ℝ) * C + 1)) with he
  have he0 : 0 < e := by positivity
  set h := (T : ℝ) / n with hh
  have hh0 : 0 ≤ h := by positivity
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hnR]
    have hNn : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  set u : ℕ → ℝ := fun k ↦ (unifPart T n k : ℝ) with hu
  have hu0 : u 0 = 0 := by simp [hu]
  have hun : u n = T := by simp [hu, unifPart_self T hn0.ne']
  have hustep (k : ℕ) : u (k + 1) = u k + h := by
    have := unifPart_succ_sub T n k
    simp only [hu, hh]
    linarith
  have hmem (k : ℕ) (hk : k ≤ n) : u k ∈ Icc (0 : ℝ) T :=
    ⟨(unifPart T n k).coe_nonneg, by exact_mod_cast unifPart_le_T hk⟩
  have hle (k : ℕ) : u k ≤ u (k + 1) := by rw [hustep]; linarith
  have hgd (k : ℕ) : g (u (k + 1)) - g (u k) = ∫ s in u k..u (k + 1), g' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg x)
      (hg'.intervalIntegrable _ _)).symm
  have hint : ∫ s in (0 : ℝ)..T, g' s * β s =
      ∑ k ∈ Finset.range n, ∫ s in u k..u (k + 1), g' s * β s := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun s ↦ g' s * β s) (a := u) (n := n)
      (fun k _ ↦ (hg'.mul hβ).intervalIntegrable _ _)
    rw [hu0, hun] at this
    exact this.symm
  have htel : ∑ k ∈ Finset.range n, (g (u (k + 1)) * β (u (k + 1)) - g (u k) * β (u k)) =
      g T * β T - g 0 * β 0 := by
    have := Finset.sum_range_sub (fun k ↦ g (u k) * β (u k)) n
    simpa only [hu0, hun] using this
  -- the cell-by-cell error
  have hcell (k : ℕ) (hk : k < n) : |-(β (u k) * (g (u (k + 1)) - g (u k)) -
        ∫ s in u k..u (k + 1), g' s * β s) -
        (g (u (k + 1)) - g (u k)) * (β (u (k + 1)) - β (u k))| ≤ 2 * (C * e * h) := by
    have hk1 : u (k + 1) ∈ Icc (0 : ℝ) T := hmem (k + 1) hk
    have hk0 : u k ∈ Icc (0 : ℝ) T := hmem k hk.le
    have hsub : ∀ s ∈ Icc (u k) (u (k + 1)), s ∈ Icc (0 : ℝ) T := fun s hs ↦
      ⟨hk0.1.trans hs.1, hs.2.trans hk1.2⟩
    have hA : β (u k) * (g (u (k + 1)) - g (u k)) - ∫ s in u k..u (k + 1), g' s * β s =
        ∫ s in u k..u (k + 1), g' s * (β (u k) - β s) := by
      have h1 : IntervalIntegrable (fun s ↦ β (u k) * g' s) volume (u k) (u (k + 1)) :=
        (continuous_const.mul hg').intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun s ↦ g' s * β s) volume (u k) (u (k + 1)) :=
        (hg'.mul hβ).intervalIntegrable _ _
      rw [hgd k, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have habs : |u (k + 1) - u k| = h := by
      rw [hustep, add_sub_cancel_left, abs_of_nonneg hh0]
    have hAb : |β (u k) * (g (u (k + 1)) - g (u k)) - ∫ s in u k..u (k + 1), g' s * β s| ≤
        C * e * h := by
      rw [hA, ← Real.norm_eq_abs]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u k) (b := u (k + 1))
        (C := C * e) (f := fun s ↦ g' s * (β (u k) - β s)) (fun s hs ↦ by
          rw [Set.uIoc_of_le (hle k)] at hs
          have hs' := hsub s ⟨hs.1.le, hs.2⟩
          have hd : dist (β (u k)) (β s) < e := by
            apply hδβ _ hk0 _ hs'
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
            have := hs.2
            rw [hustep] at this
            linarith
          rw [norm_mul]
          exact mul_le_mul (hC s hs') (by rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hd.le)
            (norm_nonneg _) hC0)
      rwa [habs] at this
    have hΔg : |g (u (k + 1)) - g (u k)| ≤ C * h := by
      rw [hgd k, ← Real.norm_eq_abs]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u k) (b := u (k + 1))
        (C := C) (f := g') (fun s hs ↦ by
          rw [Set.uIoc_of_le (hle k)] at hs
          exact hC s (hsub s ⟨hs.1.le, hs.2⟩))
      rwa [habs] at this
    have hΔβ : |β (u (k + 1)) - β (u k)| ≤ e := by
      have := hδβ _ hk1 _ hk0 (by
        rw [Real.dist_eq, hustep, add_sub_cancel_left, abs_of_nonneg hh0]; exact hhδ)
      rw [Real.dist_eq] at this
      exact this.le
    calc _ ≤ |β (u k) * (g (u (k + 1)) - g (u k)) - ∫ s in u k..u (k + 1), g' s * β s| +
          |(g (u (k + 1)) - g (u k)) * (β (u (k + 1)) - β (u k))| := by
          exact (abs_sub _ _).trans_eq (by rw [abs_neg])
      _ ≤ C * e * h + C * h * e := by
          rw [abs_mul]
          exact add_le_add hAb (mul_le_mul hΔg hΔβ (abs_nonneg _) (by positivity))
      _ = 2 * (C * e * h) := by ring
  have hdiff : ∑ k ∈ Finset.range n, g (u k) * (β (u (k + 1)) - β (u k)) -
      (g T * β T - g 0 * β 0 - ∫ s in (0 : ℝ)..T, g' s * β s) =
      ∑ k ∈ Finset.range n, (-(β (u k) * (g (u (k + 1)) - g (u k)) -
        ∫ s in u k..u (k + 1), g' s * β s) -
        (g (u (k + 1)) - g (u k)) * (β (u (k + 1)) - β (u k))) := by
    rw [← htel, hint, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change dist (∑ k ∈ Finset.range n, g (u k) * (β (u (k + 1)) - β (u k))) _ < ε
  rw [Real.dist_eq, hdiff]
  calc _ ≤ ∑ k ∈ Finset.range n, 2 * (C * e * h) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk ↦ hcell k (Finset.mem_range.1 hk))
    _ = 2 * (C * e * T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]
        field_simp
    _ < ε := by
        rw [he, show 2 * (C * (ε / (2 * (↑T * C + 1))) * ↑T) =
          ε * (↑T * C) / (↑T * C + 1) by field_simp]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg T.coe_nonneg hC0]

/-- A continuous kernel is in `L²((0, t])`: it is bounded on the compact `[0, t]`. -/
theorem memLp_kernel {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn : ContinuousOn g (Icc (0 : ℝ) t))
  refine (memLp_top_of_bound hg.aestronglyMeasurable C ?_).mono_exponent le_top
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (ae_of_all _ fun u hu ↦ hC u ⟨hu.1.le, hu.2⟩)

/-- A continuous kernel `g` as an element of `L²((0, t])`, the deterministic integrand of the
Wiener integral `∫₀ᵗ g dB`. -/
noncomputable def kernelLp {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) :=
  (memLp_kernel hg t).toLp g

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The Wiener integral of a `C¹` kernel, by parts.** For a Brownian motion with continuous
paths and a `C¹` function `g`, almost surely
`∫₀ᵗ g dB = g(t) B_t - ∫₀ᵗ g'(s) B_s ds`, the integral on the right being pathwise. -/
theorem wienerIntegralLp_kernelLp_ae_eq (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) {g g' : ℝ → ℝ}
    (hgc : Continuous g) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') (t : ℝ≥0) :
    wienerIntegralLp B hB t (kernelLp hgc t) =ᵐ[μ]
      fun ω ↦ g t * B t ω - ∫ s in (0 : ℝ)..(t : ℝ), g' s * B s.toNNReal ω := by
  let θ (s : ℝ≥0) (_ : Ω) : ℝ := g (min (s : ℝ) t)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hgc.continuousOn : ContinuousOn g (Icc (0 : ℝ) t))
  have hadap (s : ℝ≥0) : StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (θ s) :=
    stronglyMeasurable_const
  have hcont (ω : Ω) : Continuous (fun s : ℝ≥0 ↦ θ s ω) :=
    hgc.comp (NNReal.continuous_coe.min continuous_const)
  have hbdd (s : ℝ≥0) (ω : Ω) : |θ s ω| ≤ C := by
    have := hC (min (s : ℝ) t) ⟨le_min s.coe_nonneg t.coe_nonneg, min_le_right _ _⟩
    simpa only [Real.norm_eq_abs] using this
  have hemb : detEmbed (μ := μ) t hBm (kernelLp hgc t) =
      processToLp (μ := μ) t hadap hcont hbdd := by
    refine Lp.ext ((coeFn_detEmbed (μ := μ) t hBm (memLp_kernel hgc t).coeFn_toLp).trans ?_)
    filter_upwards [processToLp_coeFn (μ := μ) t hadap hcont hbdd,
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) t (natFiltration hBm)] with z hz hzt
    rw [hz]
    exact congrArg g (min_eq_left (show (z.1 : ℝ) ≤ (t : ℝ) from hzt.2)).symm
  have hRS := tendstoInMeasure_riemannσ (hB.isFilteredPreBrownian hBm) hadap hcont hbdd t
  have hpath : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ riemannσ (B := B) θ t n ω) atTop
      (𝓝 (g t * B t ω - g 0 * B 0 ω - ∫ s in (0 : ℝ)..(t : ℝ), g' s * B s.toNNReal ω)) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hβ : Continuous fun x : ℝ ↦ B x.toNNReal ω := (hBc ω).comp continuous_real_toNNReal
    have h := tendsto_riemann_byParts hβ hg hg' t
    simp only [Real.toNNReal_coe, Real.toNNReal_zero] at h
    refine h.congr fun n ↦ ?_
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).symm
    have hkn : unifPart t n k ≤ t := unifPart_le_T (Finset.mem_range.1 hk).le
    simp only [θ, min_eq_left (show ((unifPart t n k : ℝ≥0) : ℝ) ≤ t from hkn)]
  have hmeas (n : ℕ) : AEStronglyMeasurable (riemannσ (B := B) θ t n) μ :=
    (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((hBm _).sub (hBm _))).aestronglyMeasurable
  have he := tendstoInMeasure_ae_unique hRS (tendstoInMeasure_of_tendsto_ae hmeas hpath)
  rw [wienerIntegralLp_eq_itoIntegralCLM hB t hBm]
  filter_upwards [he, hB.eval_zero_ae_eq_zero] with ω hω h0
  have hc : ((itoIntegralCLM (hB.isFilteredPreBrownian hBm) t).comp
      (detEmbed (μ := μ) t hBm).toContinuousLinearMap) (kernelLp hgc t) =
      itoIntegralCLM (hB.isFilteredPreBrownian hBm) t
          (processToLp (μ := μ) t hadap hcont hbdd) := by
    erw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hemb]
    rfl
  rw [hc]
  exact hω.trans (by rw [h0, mul_zero, sub_zero])

end MathFinLib.WienerByParts
