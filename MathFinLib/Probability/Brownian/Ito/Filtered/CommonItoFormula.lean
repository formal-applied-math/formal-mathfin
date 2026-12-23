/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Anoop R. Menon, axknxla
-/
module

public import Mathlib.Order.Interval.Set.Union
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonCovariationL2

/-!
# Itô's formula on the common filtration

For an `ι`-indexed continuous Itô process driven by a finite Brownian family `B : J → …` on a
common filtration `ℱ` (`IsBrownianFamily`),

  `Yⁱ_t = yⁱ(ω) + ∫₀ᵗ aⁱ ds + ∑ⱼ ∫₀ᵗ bⁱʲ dBⱼ`,

and a `C²` function `f` with bounded first and second derivatives and uniformly continuous
second derivative,

  `f(Y_T) = f(y(ω)) + ∫₀ᵀ (∑ᵢ ∂ᵢf(Y) aⁱ + ½ ∑ᵢₖ ∂ᵢₖf(Y) ∑ⱼ bⁱʲbᵏʲ) ds
      + ∑ᵢ ∑ⱼ ∫₀ᵀ ∂ᵢf(Y) bⁱʲ dBⱼ`   a.s.

The proof is by uniform partitions: telescoping, second-order Taylor expansion with a
uniform remainder, `L¹` convergence of the Riemann–Stieltjes and covariation sums
(`CommonRiemann`, `CommonCovariationL2`), pathwise convergence of the drift sums, and a
common almost surely convergent subsequence. The martingale part is the sum over the members
`j` of the continuous versions of the integrals (`itoFamilyMod`); in the covariation sums the
same member contributes its quadratic variation and two different members a vanishing
cross-variation (`tendsto_covariation_same_L2`, `tendsto_covariation_cross_L2`).

## Main definitions

* `pd2`
* `generator`: the generator `L f(z)` for the coefficients `a`, `A = (∑ⱼ bⁱʲ bᵏʲ)`.
* `ItoTest`
* `itoFamilyMod`
* `ItoProc`: a finite-dimensional state with a possibly random starting point.

## Main results

* `tendsto_rs_family`
* `tendsto_cov_family`
* `ito_formula`: Itô's formula at the terminal time, from a random start.

## Source

The two-driver formula is Granville Gu's. Its generalisation to a finite family of drivers
follows the formulation of Anoop R. Menon's finite-state Itô formula for many Brownian sources on
one filtration (`finiteRowIto_boundedGradient`, MindFormal commit `f21542b`, Apache-2.0): the
state is a vector, the martingale part is a sum over the sources, and the correction term is
`½ ∑ᵢₖ ∂ᵢₖf ∑ⱼ bⁱʲ bᵏʲ`. Changes: the formula is proved here on the filtered integral of this
stack (by uniform partitions) instead of his row integral and Stieltjes drift, and its
two-driver case, `J = Fin 2`, is an instance.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonL2
      MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonIntegral
  MathFinLib.FilteredIto.CommonProcess MathFinLib.FilteredIto.CommonProcessGeneral
        MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonLocality MathFinLib.FilteredIto.CommonStopping
        MathFinLib.FilteredIto.CommonRiemann MathFinLib.FilteredIto.CommonCovariation
open MathFinLib (unifPart)
open scoped NNReal ENNReal

local notation "leb" => MathFinLib.ItoIntegralL2.timeMeasure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### From `L¹` convergence to an almost surely convergent subsequence -/

lemma exists_subseq_ae_of_integral_abs {F : ℕ → Ω → ℝ} (hF : ∀ n, Integrable (F n) μ)
    (h : Tendsto (fun n ↦ ∫ ω, |F n ω| ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ, Tendsto (fun k ↦ F (ns k) ω) atTop (𝓝 0) := by
  have hm : TendstoInMeasure μ F atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have e : ∀ n, eLpNorm (F n - fun _ ↦ (0 : ℝ)) 1 μ = ENNReal.ofReal (∫ ω, |F n ω| ∂μ) := by
      intro n
      have h0 : (F n - fun _ ↦ (0 : ℝ)) = F n := by ext ω; simp
      rw [h0, eLpNorm_one_eq_lintegral_enorm (hF n).aestronglyMeasurable, ←
            ofReal_integral_norm_eq_lintegral_enorm (hF n)]
      simp only [Real.norm_eq_abs]
    simp_rw [e]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h
  exact hm.exists_seq_tendsto_ae

lemma exists_subseq_ae_of_integral_abs_fintype {κ : Type*} [Fintype κ] {F : κ → ℕ → Ω → ℝ}
    (hF : ∀ m n, Integrable (F m n) μ)
    (h : ∀ m, Tendsto (fun n ↦ ∫ ω, |F m n ω| ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂μ, ∀ m, Tendsto (fun k ↦ F m (ns k) ω) atTop (𝓝 0) := by
  have hEi : ∀ n, Integrable (fun ω ↦ ∑ m, |F m n ω|) μ := fun n =>
    integrable_finsetSum _ fun m _ => (hF m n).abs
  have hEl : Tendsto (fun n ↦ ∫ ω, |(∑ m, |F m n ω|)| ∂μ) atTop (𝓝 0) := by
    have e : ∀ n, ∫ ω, |(∑ m, |F m n ω|)| ∂μ = ∑ m, ∫ ω, |F m n ω| ∂μ := by
      intro n
      rw [← integral_finsetSum _ fun m _ => (hF m n).abs]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      exact abs_of_nonneg (Finset.sum_nonneg fun m _ => abs_nonneg _)
    simp_rw [e]
    simpa using tendsto_finsetSum (Finset.univ : Finset κ) fun m _ => h m
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_of_integral_abs hEi hEl
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with ω hω m
  refine squeeze_zero_norm (fun k => ?_) hω
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun m ↦ |F m (ns k) ω|) (fun m _ => abs_nonneg _)
    (Finset.mem_univ m)

/-! ### Grid increments of continuous paths -/

/-! ### Drift integrals over the grid -/

lemma integrableOn_of_continuousOn {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntegrableOn g (Set.Ioc 0 T) leb := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hm : AEStronglyMeasurable g (timeMeasureT T) :=
    (hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have : Integrable g (timeMeasureT T) :=
    Integrable.of_bound hm C (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      hC s (Set.Ioc_subset_Icc_self hs))
  exact this

lemma setIntegral_Ioc_sub {T x y : ℝ≥0} {a : ℝ≥0 → ℝ} (ha : IntegrableOn a (Set.Ioc 0 T) leb)
    (hxy : x ≤ y) (hyT : y ≤ T) :
    ∫ s in Set.Ioc 0 y, a s ∂leb - ∫ s in Set.Ioc 0 x, a s ∂leb
      = ∫ s in Set.Ioc x y, a s ∂leb := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ x) hxy, setIntegral_union
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (ha.mono_set (Set.Ioc_subset_Ioc le_rfl (hxy.trans hyT)))
    (ha.mono_set (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ x) hyT))]
  ring

lemma sum_grid_sub {T : ℝ≥0} {n : ℕ} (hn : 0 < n) (G : ℝ≥0 → ℝ) :
    ∑ j ∈ Finset.range n, (G (unifPart T n (j + 1)) - G (unifPart T n j)) = G T - G 0 := by
  rw [Finset.sum_range_sub (fun j ↦ G (unifPart T n j)), upart_self T hn, unifPart_zero]

lemma sum_abs_incr_le {T : ℝ≥0} {a : ℝ≥0 → ℝ} (ha : IntegrableOn a (Set.Ioc 0 T) leb) (n : ℕ) :
    ∑ j ∈ Finset.range n, |∫ s in Set.Ioc 0 (unifPart T n (j + 1)), a s ∂leb
      - ∫ s in Set.Ioc 0 (unifPart T n j), a s ∂leb| ≤ ∫ s in Set.Ioc 0 T, |a s| ∂leb := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact setIntegral_nonneg measurableSet_Ioc fun s _ => abs_nonneg _
  have key : ∀ j ∈ Finset.range n, |∫ s in Set.Ioc 0 (unifPart T n (j + 1)), a s ∂leb
      - ∫ s in Set.Ioc 0 (unifPart T n j), a s ∂leb|
        ≤ ∫ s in Set.Ioc 0 (unifPart T n (j + 1)), |a s| ∂leb
          - ∫ s in Set.Ioc 0 (unifPart T n j), |a s| ∂leb := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [setIntegral_Ioc_sub ha (upart_mono T n (Nat.le_succ j)) (unifPart_le_T hj'),
      setIntegral_Ioc_sub (Integrable.abs ha) (upart_mono T n (Nat.le_succ j)) (unifPart_le_T hj')]
    exact abs_integral_le_integral_abs
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_grid_sub hn (fun t ↦ ∫ s in Set.Ioc 0 t, |a s| ∂leb)]
  simp

/-- Pathwise Riemann sums of a continuous integrand against a drift integral. -/
lemma tendsto_drift_riemann {T : ℝ≥0} {g a : ℝ≥0 → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (ha : IntegrableOn a (Set.Ioc 0 T) leb) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, g (unifPart T n j) *
      (∫ s in Set.Ioc 0 (unifPart T n (j + 1)), a s ∂leb
        - ∫ s in Set.Ioc 0 (unifPart T n j), a s ∂leb))
      atTop (𝓝 (∫ s in Set.Ioc 0 T, g s * a s ∂leb)) := by
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hga : IntegrableOn (fun s ↦ g s * a s) (Set.Ioc 0 T) leb := by
    refine Integrable.bdd_mul (c := Cg) ha
      ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      hCg s (Set.Ioc_subset_Icc_self hs)
  set K := ∫ s in Set.Ioc 0 T, |a s| ∂leb with hK
  have hK0 : 0 ≤ K := setIntegral_nonneg measurableSet_Ioc fun s _ => abs_nonneg _
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (K + 1) := by positivity
  obtain ⟨δ, hδ, hδε⟩ := huc (ε / (K + 1)) hε'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (gt_mem_nhds hδ))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
  have hTn : (T : ℝ) / n < δ := hN n (le_of_max_le_left hn)
  have hcell : ∀ j ∈ Finset.range n,
      |g (unifPart T n j) * (∫ s in Set.Ioc 0 (unifPart T n (j + 1)), a s ∂leb
          - ∫ s in Set.Ioc 0 (unifPart T n j), a s ∂leb)
        - (∫ s in Set.Ioc 0 (unifPart T n (j + 1)), g s * a s ∂leb
          - ∫ s in Set.Ioc 0 (unifPart T n j), g s * a s ∂leb)|
      ≤ ε / (K + 1) * (∫ s in Set.Ioc 0 (unifPart T n (j + 1)), |a s| ∂leb
          - ∫ s in Set.Ioc 0 (unifPart T n j), |a s| ∂leb) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hle : unifPart T n j ≤ unifPart T n (j + 1) := upart_mono T n (Nat.le_succ j)
    have hT1 : unifPart T n (j + 1) ≤ T := unifPart_le_T hj'
    rw [setIntegral_Ioc_sub ha hle hT1, setIntegral_Ioc_sub hga hle hT1,
      setIntegral_Ioc_sub (Integrable.abs ha) hle hT1]
    have hsub : Set.Ioc (unifPart T n j) (unifPart T n (j + 1)) ⊆ Set.Ioc 0 T :=
      Set.Ioc_subset_Ioc zero_le hT1
    have ha' : IntegrableOn a (Set.Ioc (unifPart T n j) (unifPart T n (j + 1))) leb :=
      ha.mono_set hsub
    have hga' : IntegrableOn (fun s ↦ g s * a s)
        (Set.Ioc (unifPart T n j) (unifPart T n (j + 1))) leb := hga.mono_set hsub
    have e1 : g (unifPart T n j) * ∫ s in Set.Ioc (unifPart T n j) (unifPart T n (j + 1)), a s ∂leb
        - ∫ s in Set.Ioc (unifPart T n j) (unifPart T n (j + 1)), g s * a s ∂leb
        = ∫ s in Set.Ioc (unifPart T n j) (unifPart T n (j + 1)),
            (g (unifPart T n j) - g s) * a s ∂leb := by
      rw [← integral_const_mul, ← integral_sub (ha'.const_mul _) hga']
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      show g (unifPart T n j) * a s - g s * a s = (g (unifPart T n j) - g s) * a s
      ring
    have e2 : ε / (K + 1) * ∫ s in Set.Ioc (unifPart T n j) (unifPart T n (j + 1)), |a s| ∂leb
        = ∫ s in Set.Ioc (unifPart T n j) (unifPart T n (j + 1)), ε / (K + 1) * |a s| ∂leb :=
      (integral_const_mul _ _).symm
    rw [e1, e2]
    have hint1 : IntegrableOn (fun s ↦ |(g (unifPart T n j) - g s) * a s|)
        (Set.Ioc (unifPart T n j) (unifPart T n (j + 1))) leb := by
      have : IntegrableOn (fun s ↦ g (unifPart T n j) * a s - g s * a s)
          (Set.Ioc (unifPart T n j) (unifPart T n (j + 1))) leb := (ha'.const_mul _).sub hga'
      refine (Integrable.abs this).congr (Eventually.of_forall fun s => ?_)
      show |g (unifPart T n j) * a s - g s * a s| = |(g (unifPart T n j) - g s) * a s|
      rw [sub_mul]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on hint1
      ((Integrable.abs ha').const_mul _) measurableSet_Ioc fun s hs => ?_)
    have hsI : s ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self (hsub hs)
    have htI : unifPart T n j ∈ Set.Icc 0 T := ⟨zero_le, hle.trans hT1⟩
    have hd : dist (unifPart T n j) s < δ := by
      rw [NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
      have h2 : (s : ℝ) ≤ unifPart T n (j + 1) := NNReal.coe_le_coe.mpr hs.2
      rw [upart_succ, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast] at h2
      linarith
    have hgs := (hδε _ htI _ hsI hd).le
    rw [Real.dist_eq] at hgs
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hgs (abs_nonneg _)
  have hL : ∫ s in Set.Ioc 0 T, g s * a s ∂leb = ∑ j ∈ Finset.range n,
      (∫ s in Set.Ioc 0 (unifPart T n (j + 1)), g s * a s ∂leb
        - ∫ s in Set.Ioc 0 (unifPart T n j), g s * a s ∂leb) := by
    rw [sum_grid_sub hn1 (fun t ↦ ∫ s in Set.Ioc 0 t, g s * a s ∂leb)]
    simp
  have hKs : K = ∑ j ∈ Finset.range n,
      (∫ s in Set.Ioc 0 (unifPart T n (j + 1)), |a s| ∂leb
        - ∫ s in Set.Ioc 0 (unifPart T n j), |a s| ∂leb) := by
    rw [sum_grid_sub hn1 (fun t ↦ ∫ s in Set.Ioc 0 t, |a s| ∂leb)]
    simp [hK]
  rw [Real.dist_eq, hL, ← Finset.sum_sub_distrib]
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum hcell
    _ = ε / (K + 1) * K := by rw [← Finset.mul_sum, ← hKs]
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

/-- Pathwise: `∑ⱼ g(tⱼ) Δuⱼ ΔAⱼ → 0` for a bounded `g`, a continuous `u` and a drift `A`. -/
lemma tendsto_drift_cross {T : ℝ≥0} {g u a : ℝ≥0 → ℝ} {C : ℝ} (hgb : ∀ t, |g t| ≤ C)
    (hu : ContinuousOn u (Set.Icc 0 T)) (ha : IntegrableOn a (Set.Ioc 0 T) leb) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, g (unifPart T n j)
      * (u (unifPart T n (j + 1)) - u (unifPart T n j))
      * (∫ s in Set.Ioc 0 (unifPart T n (j + 1)), a s ∂leb
        - ∫ s in Set.Ioc 0 (unifPart T n j), a s ∂leb)) atTop (𝓝 0) := by
  set K := ∫ s in Set.Ioc 0 T, |a s| ∂leb
  have hK0 : 0 ≤ K := setIntegral_nonneg measurableSet_Ioc fun s _ => abs_nonneg _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgb 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / (C * K + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_abs_sub_unifPart_lt T hu hη)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsum := sum_abs_incr_le ha n
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, C * (ε / (C * K + 1))
          * |∫ s in Set.Ioc 0 (unifPart T n (j + 1)), a s ∂leb
            - ∫ s in Set.Ioc 0 (unifPart T n j), a s ∂leb| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hgb _)
          (hN n hn j (Finset.mem_range.mp hj)).le (abs_nonneg _) hC0) (abs_nonneg _)
    _ = C * (ε / (C * K + 1)) * ∑ j ∈ Finset.range n,
          |∫ s in Set.Ioc 0 (unifPart T n (j + 1)), a s ∂leb
            - ∫ s in Set.Ioc 0 (unifPart T n j), a s ∂leb| := by rw [Finset.mul_sum]
    _ ≤ C * (ε / (C * K + 1)) * K := by gcongr
    _ = ε * (C * K / (C * K + 1)) := by ring
    _ < ε := by
      refine mul_lt_of_lt_one_right hε ?_
      rw [div_lt_one (by positivity)]
      linarith

/-! ### Second-order Taylor expansion -/

lemma taylor_two_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (y h : E) {ε : ℝ}
    (hε : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (y + s • h) - fderiv ℝ (fderiv ℝ f) y‖ ≤ ε) :
    |f (y + h) - f y - fderiv ℝ f y h - (1 / 2) * fderiv ℝ (fderiv ℝ f) y h h|
      ≤ ε * ‖h‖ ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg (fderiv ℝ (fderiv ℝ f) (y + (0 : ℝ) • h)
    - fderiv ℝ (fderiv ℝ f) y)).trans (hε 0 ⟨le_rfl, zero_le_one⟩)
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right one_add_one_eq_two.le
  have hd2 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable one_ne_zero
  set D2 := fderiv ℝ (fderiv ℝ f) y with hD2
  set ψ : ℝ → ℝ := fun s ↦ f (y + s • h) - f y - s * fderiv ℝ f y h - s * s / 2 * D2 h h
    with hψdef
  set ψ' : ℝ → ℝ := fun s ↦ fderiv ℝ f (y + s • h) h - fderiv ℝ f y h - s * D2 h h
    with hψ'def
  set ψ'' : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ f) (y + s • h) h h - D2 h h with hψ''def
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ y + s • h) h s := by
    intro s
    have := ((hasDerivAt_id' s).smul_const h).const_add y
    simpa using this
  have hψ : ∀ s, HasDerivAt ψ (ψ' s) s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ f (y + s • h)) (fderiv ℝ f (y + s • h) h) s :=
      (hd1 (y + s • h)).hasFDerivAt.comp_hasDerivAt s (hpath s)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ f y h) (fderiv ℝ f y h) s := by
      simpa using (hasDerivAt_id' s).mul_const (fderiv ℝ f y h)
    have h3 : HasDerivAt (fun s : ℝ ↦ s * s / 2 * D2 h h) (s * D2 h h) s := by
      have hss : HasDerivAt (fun s : ℝ ↦ s * s) (1 * s + s * 1) s :=
        (hasDerivAt_id' s).mul (hasDerivAt_id' s)
      exact ((hss.div_const 2).mul_const (D2 h h)).congr_deriv (by ring)
    exact ((h1.sub_const (f y)).sub h2).sub h3
  have hψ' : ∀ s, HasDerivAt ψ' (ψ'' s) s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ f (y + s • h))
        (fderiv ℝ (fderiv ℝ f) (y + s • h) h) s :=
      (hd2 (y + s • h)).hasFDerivAt.comp_hasDerivAt s (hpath s)
    have h1' : HasDerivAt (fun s ↦ fderiv ℝ f (y + s • h) h)
        (fderiv ℝ (fderiv ℝ f) (y + s • h) h h) s := by
      have := h1.clm_apply (hasDerivAt_const s h)
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ ↦ s * D2 h h) (D2 h h) s := by
      simpa using (hasDerivAt_id' s).mul_const (D2 h h)
    exact (h1'.sub_const _).sub h2
  have hb2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ψ'' s‖ ≤ ε * ‖h‖ ^ 2 := by
    intro s hs
    have e : ψ'' s = (fderiv ℝ (fderiv ℝ f) (y + s • h) - D2) h h := by
      simp only [hψ''def, _root_.sub_apply]
    calc ‖ψ'' s‖ = ‖(fderiv ℝ (fderiv ℝ f) (y + s • h) - D2) h h‖ := by rw [e]
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (y + s • h) - D2‖ * ‖h‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ε * ‖h‖ * ‖h‖ := by gcongr; exact hε s hs
      _ = ε * ‖h‖ ^ 2 := by ring
  have hb1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ψ' s‖ ≤ ε * ‖h‖ ^ 2 := by
    intro s hs
    have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ') (f' := ψ'')
      (fun x _ => (hψ' x).hasDerivWithinAt) (fun x hx => hb2 x (Set.Ico_subset_Icc_self hx)) s hs
    have h0 : ψ' 0 = 0 := by simp [hψ'def]
    rw [h0, sub_zero] at key
    calc ‖ψ' s‖ ≤ ε * ‖h‖ ^ 2 * (s - 0) := key
      _ ≤ ε * ‖h‖ ^ 2 * 1 := by
          gcongr
          linarith [hs.2]
      _ = ε * ‖h‖ ^ 2 := mul_one _
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := ψ) (f' := ψ')
    (fun x _ => (hψ x).hasDerivWithinAt) (fun x hx => hb1 x (Set.Ico_subset_Icc_self hx))
  have h0 : ψ 0 = 0 := by simp [hψdef]
  have h1 : ψ 1 = f (y + h) - f y - fderiv ℝ f y h - (1 / 2) * D2 h h := by
    simp only [hψdef, one_smul, one_mul]
  rw [h0, sub_zero, h1, Real.norm_eq_abs] at key
  exact key

lemma taylor_two_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f)
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ y z : E, ‖y - z‖ < δ →
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y h : E, ‖h‖ < δ →
      |f (y + h) - f y - fderiv ℝ f y h - (1 / 2) * fderiv ℝ (fderiv ℝ f) y h h|
        ≤ ε * ‖h‖ ^ 2 := by
  obtain ⟨δ, hδ, hδε⟩ := huc ε hε
  refine ⟨δ, hδ, fun y h hh => taylor_two_bound hf y h fun s hs => ?_⟩
  have hd : ‖(y + s • h) - y‖ < δ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact hs.2
      _ < δ := by rwa [one_mul]
  exact (hδε _ _ hd).le

/-! ### Coordinates -/

lemma clm_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (ι → ℝ) →L[ℝ] F) (h : ι → ℝ) :
    L h = ∑ i, h i • L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  congr 1
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

lemma fderiv_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (y h : ι → ℝ) : fderiv ℝ f y h = ∑ i, h i * fderiv ℝ f y (Pi.single i 1) := by
  rw [clm_apply_eq_sum (fderiv ℝ f y) h]
  simp only [smul_eq_mul]

lemma fderiv2_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (y h : ι → ℝ) : fderiv ℝ (fderiv ℝ f) y h h
      = ∑ i, ∑ k, h i * h k * fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single k 1) := by
  rw [clm_apply_eq_sum (fderiv ℝ (fderiv ℝ f) y) h, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply,
    clm_apply_eq_sum (fderiv ℝ (fderiv ℝ f) y (Pi.single i 1)) h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul]
  ring

/-- Operator norm of a bilinear form on `ι → ℝ` (sup norm) is at most the sum of the absolute
values of its entries. -/
lemma opNorm_bilinear_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ i, ∑ k, |A (Pi.single i 1) (Pi.single k 1)| := by
  have hM : 0 ≤ ∑ i, ∑ k, |A (Pi.single i 1) (Pi.single k 1)| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg v)) fun w => ?_
  have hexp : A v w = ∑ i, ∑ k, v i * w k * A (Pi.single i 1) (Pi.single k 1) := by
    rw [clm_apply_eq_sum A v, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, clm_apply_eq_sum (A (Pi.single i 1)) w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hexp, Real.norm_eq_abs]
  calc |∑ i, ∑ k, v i * w k * A (Pi.single i 1) (Pi.single k 1)|
      ≤ ∑ i, ∑ k, |v i * w k * A (Pi.single i 1) (Pi.single k 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ k, ‖v‖ * ‖w‖ * |A (Pi.single i 1) (Pi.single k 1)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul]
        have hv : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
        have hw : |w k| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w k
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hv hw (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = (∑ i, ∑ k, |A (Pi.single i 1) (Pi.single k 1)|) * ‖v‖ * ‖w‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

lemma norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (h : ι → ℝ) : ‖h‖ ^ 2 ≤ ∑ i, h i ^ 2 := by
  have hs : ‖h‖ ≤ Real.sqrt (∑ i, h i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ h k ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i))
  calc ‖h‖ ^ 2 ≤ Real.sqrt (∑ i, h i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    _ = ∑ i, h i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-! ### Test functions and grid increments -/

/-- Increment of a path over the `j`-th cell of the uniform grid of `[0, T]` with `n` cells. -/
def gridIncr (T : ℝ≥0) (n j : ℕ) (g : ℝ≥0 → ℝ) : ℝ := g (unifPart T n (j + 1)) - g (unifPart T n j)

/-- The partial derivative `∂ᵢ f(y)`. -/
def pd {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) (y : ι → ℝ) : ℝ :=
  fderiv ℝ f y (Pi.single i 1)

/-- The second partial derivative `∂ᵢ∂ₖ f(y)`. -/
def pd2 {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i k : ι) (y : ι → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single k 1)

/-- The generator `∑ᵢ aⁱ ∂ᵢf + ½ ∑ᵢₖ Aⁱᵏ ∂ᵢₖf` of a diffusion with drift `a` and diffusion
matrix `A = (∑ⱼ bⁱʲ bᵏʲ)`, at the point `z`. -/
def generator {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (A : ι → ι → ℝ)
    (f : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, pd f i z * a i + (1 / 2) * ∑ i, ∑ k, pd2 f i k z * A i k

/-- Test functions for Itô's formula: `C²`, bounded first and second derivatives, uniformly
continuous second derivative. -/
structure ItoTest {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (C₁ C₂ : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  bdd1 : ∀ y, ‖fderiv ℝ f y‖ ≤ C₁
  bdd2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C₂
  unif : ∀ ε > 0, ∃ δ > 0, ∀ y z : ι → ℝ, ‖y - z‖ < δ →
    ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ < ε

section TestFunctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ}

lemma norm_single_le_one (i : ι) : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

lemma ItoTest.continuous_pd (hf : ItoTest f C₁ C₂) (i : ι) : Continuous (pd f i) :=
  (hf.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma ItoTest.continuous_pd2 (hf : ItoTest f C₁ C₂) (i k : ι) : Continuous (pd2 f i k) :=
  (((hf.contDiff.fderiv_right one_add_one_eq_two.le).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const

omit [DecidableEq ι] in
lemma ItoTest.nonneg₁ (hf : ItoTest f C₁ C₂) : 0 ≤ C₁ :=
  (norm_nonneg (fderiv ℝ f 0)).trans (hf.bdd1 0)

omit [DecidableEq ι] in
lemma ItoTest.nonneg₂ (hf : ItoTest f C₁ C₂) : 0 ≤ C₂ :=
  (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hf.bdd2 0)

lemma ItoTest.abs_pd_le (hf : ItoTest f C₁ C₂) (i : ι) (y : ι → ℝ) : |pd f i y| ≤ C₁ := by
  rw [← Real.norm_eq_abs, pd]
  calc ‖fderiv ℝ f y (Pi.single i 1)‖ ≤ ‖fderiv ℝ f y‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
        (fderiv ℝ f y).le_opNorm _
    _ ≤ C₁ * 1 := mul_le_mul (hf.bdd1 y) (norm_single_le_one i) (norm_nonneg _) hf.nonneg₁
    _ = C₁ := mul_one _

lemma ItoTest.abs_pd2_le (hf : ItoTest f C₁ C₂) (i k : ι) (y : ι → ℝ) : |pd2 f i k y| ≤ C₂ := by
  rw [← Real.norm_eq_abs, pd2]
  calc ‖fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single k 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖
          * ‖(Pi.single k (1 : ℝ) : ι → ℝ)‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ C₂ * 1 * 1 := mul_le_mul (mul_le_mul (hf.bdd2 y) (norm_single_le_one i) (norm_nonneg _)
          hf.nonneg₂) (norm_single_le_one k) (norm_nonneg _) (by have := hf.nonneg₂; positivity)
    _ = C₂ := by ring

end TestFunctions

/-! ### One-dimensional test functions -/

lemma norm_proj_unit_le : ‖(ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y ()

/-- A real `C²` function with bounded first and second derivatives and uniformly continuous
second derivative gives an Itô test function on `Unit → ℝ`. -/
theorem itoTest_unit {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {C₁ C₂ : ℝ}
    (h1 : ∀ x, |deriv g x| ≤ C₁) (h2 : ∀ x, |deriv (deriv g) x| ≤ C₂)
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| < δ →
      |deriv (deriv g) x - deriv (deriv g) y| < ε) :
    ItoTest (fun y : Unit → ℝ ↦ g (y ())) C₁ C₂ ∧
      (∀ i y, pd (fun y : Unit → ℝ ↦ g (y ())) i y = deriv g (y ())) ∧
      (∀ i k y, pd2 (fun y : Unit → ℝ ↦ g (y ())) i k y = deriv (deriv g) (y ())) := by
  set P : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj () with hP
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hd2 : Differentiable ℝ (deriv g) := hg1.differentiable one_ne_zero
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h1 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h2 0)
  have hF1 : ∀ y, fderiv ℝ (fun y : Unit → ℝ ↦ g (y ())) y = deriv g (y ()) • P := fun y =>
    ((hd1 (y ())).hasDerivAt.comp_hasFDerivAt y P.hasFDerivAt).fderiv
  have hFfun : fderiv ℝ (fun y : Unit → ℝ ↦ g (y ())) = fun y ↦ deriv g (y ()) • P :=
    funext hF1
  have hSR : ∀ d : ℝ, (d • P).smulRight P = d • P.smulRight P := fun d =>
    ContinuousLinearMap.ext fun h => ContinuousLinearMap.ext fun k => by
      simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
      ring
  have hF2 : ∀ y, fderiv ℝ (fderiv ℝ (fun y : Unit → ℝ ↦ g (y ()))) y
      = deriv (deriv g) (y ()) • P.smulRight P := by
    intro y
    rw [hFfun, ← hSR]
    exact (((hd2 (y ())).hasDerivAt.comp_hasFDerivAt y P.hasFDerivAt).smul_const P).fderiv
  have hPn : ‖P‖ ≤ 1 := norm_proj_unit_le
  have hPP : ‖P.smulRight P‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖P‖ * ‖P‖ ≤ 1 * 1 := mul_le_mul hPn hPn (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨⟨hg.comp P.contDiff, fun y => ?_, fun y => ?_, fun ε hε => ?_⟩, fun i y => ?_,
    fun i k y => ?_⟩
  · rw [hF1]
    calc ‖deriv g (y ()) • P‖ ≤ ‖deriv g (y ())‖ * ‖P‖ :=
          ContinuousLinearMap.opNorm_smul_le (deriv g (y ())) P
      _ ≤ C₁ * 1 := mul_le_mul (by rw [Real.norm_eq_abs]; exact h1 _) hPn P.opNorm_nonneg hC₁
      _ = C₁ := mul_one _
  · rw [hF2]
    calc ‖deriv (deriv g) (y ()) • P.smulRight P‖
        ≤ ‖deriv (deriv g) (y ())‖ * ‖P.smulRight P‖ :=
          ContinuousLinearMap.opNorm_smul_le (deriv (deriv g) (y ())) (P.smulRight P)
      _ ≤ C₂ * 1 := mul_le_mul (by rw [Real.norm_eq_abs]; exact h2 _) hPP
          (P.smulRight P).opNorm_nonneg hC₂
      _ = C₂ := mul_one _
  · obtain ⟨δ, hδ, hδε⟩ := hu ε hε
    refine ⟨δ, hδ, fun y z hyz => ?_⟩
    rw [hF2, hF2]
    have hc : |y () - z ()| < δ := by
      have : |(y - z) ()| ≤ ‖y - z‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ ()
      exact lt_of_le_of_lt this hyz
    calc ‖deriv (deriv g) (y ()) • P.smulRight P - deriv (deriv g) (z ()) • P.smulRight P‖
        = ‖(deriv (deriv g) (y ()) - deriv (deriv g) (z ())) • P.smulRight P‖ :=
          congrArg norm (sub_smul (deriv (deriv g) (y ())) (deriv (deriv g) (z ()))
            (P.smulRight P)).symm
      _ ≤ ‖deriv (deriv g) (y ()) - deriv (deriv g) (z ())‖ * ‖P.smulRight P‖ :=
          ContinuousLinearMap.opNorm_smul_le (deriv (deriv g) (y ()) - deriv (deriv g) (z ()))
            (P.smulRight P)
      _ ≤ ‖deriv (deriv g) (y ()) - deriv (deriv g) (z ())‖ * 1 :=
          mul_le_mul_of_nonneg_left hPP (norm_nonneg _)
      _ < ε := by rw [mul_one, Real.norm_eq_abs]; exact hδε _ _ hc
  · cases i
    simp [pd, hF1, hP]
  · cases i; cases k
    simp [pd2, hF2, hP]

/-- Reorganisation of the telescoped Taylor sums. -/
lemma sum_reorg {ι : Type*} [Fintype ι] (n : ℕ) (P1 P2 : ι → ℕ → ℝ)
    (Z1 Z2 Z3 : ι → ι → ℕ → ℝ) (R : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, (∑ i, P1 i j + ∑ i, P2 i j
        + (1 / 2) * ∑ i, ∑ k, (Z1 i k j + Z2 i k j + Z3 i k j) + R j)
      = ∑ i, ∑ j ∈ Finset.range n, P1 i j + ∑ i, ∑ j ∈ Finset.range n, P2 i j
        + (1 / 2) * ∑ i, ∑ k, (∑ j ∈ Finset.range n, Z1 i k j
          + ∑ j ∈ Finset.range n, Z2 i k j + ∑ j ∈ Finset.range n, Z3 i k j)
        + ∑ j ∈ Finset.range n, R j := by
  have h1 : ∑ j ∈ Finset.range n, ∑ i, P1 i j = ∑ i, ∑ j ∈ Finset.range n, P1 i j :=
    Finset.sum_comm
  have h2 : ∑ j ∈ Finset.range n, ∑ i, P2 i j = ∑ i, ∑ j ∈ Finset.range n, P2 i j :=
    Finset.sum_comm
  have h3 : ∑ j ∈ Finset.range n, ∑ i, ∑ k, (Z1 i k j + Z2 i k j + Z3 i k j)
      = ∑ i, ∑ k, (∑ j ∈ Finset.range n, Z1 i k j + ∑ j ∈ Finset.range n, Z2 i k j
          + ∑ j ∈ Finset.range n, Z3 i k j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h1, h2, h3]

/-! ### Deterministic assembly -/

/-- **Pathwise assembly of Itô's formula.** For a fixed path, given the limits of the
Riemann–Stieltjes sums and of the martingale covariation sums along a subsequence of uniform
partitions, the Taylor expansion of `f(Y_T) − f(y)` yields Itô's formula. -/
theorem ito_assembly {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {y : ι → ℝ} {Y : ℝ≥0 → ι → ℝ} {M a : ι → ℝ≥0 → ℝ}
    (hYeq : ∀ i, ∀ t ≤ T, Y t i = y i + ∫ s in Set.Ioc 0 t, a i s ∂leb + M i t)
    (ha : ∀ i, ContinuousOn (a i) (Set.Icc 0 T))
    (hM : ∀ i, ContinuousOn (M i) (Set.Icc 0 T))
    (hYc : ∀ i, ContinuousOn (fun t ↦ Y t i) (Set.Icc 0 T))
    (hM0 : ∀ i, M i 0 = 0)
    {ns : ℕ → ℕ} (hns : StrictMono ns) {IR : ι → ℝ} {LQ : ι → ι → ℝ} {LQ1 : ι → ℝ}
    (hRS : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j)) *
        gridIncr T (ns m) j (M i)) atTop (𝓝 (IR i)))
    (hQ : ∀ i k, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        pd2 f i k (Y (unifPart T (ns m) j))
          * gridIncr T (ns m) j (M i)
          * gridIncr T (ns m) j (M k)) atTop (𝓝 (LQ i k)))
    (hQ1 : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        gridIncr T (ns m) j (M i)
          * gridIncr T (ns m) j (M i)) atTop (𝓝 (LQ1 i))) :
    f (Y T) = f y + ∑ i, ∫ s in Set.Ioc 0 T, pd f i (Y s) * a i s ∂leb
      + ∑ i, IR i + (1 / 2) * ∑ i, ∑ k, LQ i k := by
  have haI : ∀ i, IntegrableOn (a i) (Set.Ioc 0 T) leb := fun i =>
    integrableOn_of_continuousOn (ha i)
  have hYcv : ContinuousOn Y (Set.Icc 0 T) := continuousOn_pi.mpr hYc
  -- increments of the coordinates
  have hdec : ∀ n j, j < n → ∀ i, gridIncr T n j (fun t ↦ Y t i)
      = gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
        + gridIncr T n j (M i) := by
    intro n j hj i
    simp only [gridIncr]
    rw [hYeq i _ (unifPart_le_T (Nat.succ_le_of_lt hj)), hYeq i _ (unifPart_le_T hj.le)]
    ring
  have hY0 : Y 0 = y := by
    funext i
    rw [hYeq i 0 zero_le, hM0]
    simp
  -- the per-cell Taylor identity
  have hstep : ∀ n j, j < n → f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j)) =
      ∑ i, pd f i (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
      + ∑ i, pd f i (Y (unifPart T n j)) * gridIncr T n j (M i)
      + (1 / 2) * ∑ i, ∑ k, (pd2 f i k (Y (unifPart T n j))
            * gridIncr T n j (M i)
            * gridIncr T n j (M k)
          + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ Y t k)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (M i)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb))
      + (f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j))
          - fderiv ℝ f (Y (unifPart T n j)) (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
          - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))) := by
    intro n j hj
    have hd : ∀ i, (Y (unifPart T n (j + 1)) - Y (unifPart T n j)) i
        = gridIncr T n j (fun t ↦ Y t i) := fun i => rfl
    have e1 : fderiv ℝ f (Y (unifPart T n j)) (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
        = ∑ i, pd f i (Y (unifPart T n j))
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + ∑ i, pd f i (Y (unifPart T n j)) * gridIncr T n j (M i) := by
      rw [fderiv_apply_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd i, hdec n j hj i]
      simp only [pd]
      ring
    have e2 : fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j))
          (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
          (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
        = ∑ i, ∑ k, (pd2 f i k (Y (unifPart T n j))
              * gridIncr T n j (M i)
              * gridIncr T n j (M k)
            + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ Y t k)
              * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
            + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (M i)
              * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb)) := by
      rw [fderiv2_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [hd]
      have hi := hdec n j hj i
      have hk := hdec n j hj k
      simp only [pd2]
      linear_combination (gridIncr T n j (fun t ↦ Y t k)
          * fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j)) (Pi.single i 1) (Pi.single k 1)) * hi
        + (fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j)) (Pi.single i 1) (Pi.single k 1)
          * gridIncr T n j (M i)) * hk
    rw [e1, e2]
    ring
  -- the telescoped identity
  have hid : ∀ n, 0 < n → f (Y T) - f y =
      ∑ i, ∑ j ∈ Finset.range n, pd f i (Y (unifPart T n j))
          * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
      + ∑ i, ∑ j ∈ Finset.range n, pd f i (Y (unifPart T n j))
          * gridIncr T n j (M i)
      + (1 / 2) * ∑ i, ∑ k, (∑ j ∈ Finset.range n, pd2 f i k (Y (unifPart T n j))
            * gridIncr T n j (M i)
            * gridIncr T n j (M k)
          + ∑ j ∈ Finset.range n, pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ Y t k)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + ∑ j ∈ Finset.range n, pd2 f i k (Y (unifPart T n j))
            * gridIncr T n j (M i)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb))
      + ∑ j ∈ Finset.range n, (f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j))
          - fderiv ℝ f (Y (unifPart T n j)) (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
          - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))) := by
    intro n hn
    have htel : f (Y T) - f y
        = ∑ j ∈ Finset.range n, (f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j))) := by
      rw [Finset.sum_range_sub (fun j ↦ f (Y (unifPart T n j))), upart_self T hn,
        unifPart_zero, hY0]
    rw [htel, Finset.sum_congr rfl fun j hj => hstep n j (Finset.mem_range.mp hj)]
    exact sum_reorg n _ _ _ _ _ _
  -- pathwise drift limits
  have hDA : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j))
      * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)) atTop
      (𝓝 (∫ s in Set.Ioc 0 T, pd f i (Y s) * a i s ∂leb)) := fun i =>
    (tendsto_drift_riemann (g := fun s ↦ pd f i (Y s))
      ((hf.continuous_pd i).comp_continuousOn hYcv) (haI i)).comp hns.tendsto_atTop
  have hE1 : ∀ i k, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      pd2 f i k (Y (unifPart T (ns m) j)) * gridIncr T (ns m) j (fun t ↦ Y t k)
        * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)) atTop (𝓝 0) :=
    fun i k => (tendsto_drift_cross (g := fun s ↦ pd2 f i k (Y s))
      (fun t => hf.abs_pd2_le i k (Y t)) (hYc k) (haI i)).comp hns.tendsto_atTop
  have hE2 : ∀ i k, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      pd2 f i k (Y (unifPart T (ns m) j)) * gridIncr T (ns m) j (M i)
        * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb)) atTop (𝓝 0) :=
    fun i k => (tendsto_drift_cross (g := fun s ↦ pd2 f i k (Y s))
      (fun t => hf.abs_pd2_le i k (Y t)) (hM i) (haI k)).comp hns.tendsto_atTop
  -- the squared increments converge along the subsequence
  have hSQ : Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2) atTop (𝓝 (∑ i, LQ1 i)) := by
    have hi1 : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2) atTop (𝓝 (LQ1 i)) := by
      intro i
      have h1 := (tendsto_drift_cross (g := fun _ ↦ (1 : ℝ)) (C := 1) (fun _ => by simp)
        (hYc i) (haI i)).comp hns.tendsto_atTop
      have h2 := (tendsto_drift_cross (g := fun _ ↦ (1 : ℝ)) (C := 1) (fun _ => by simp)
        (hM i) (haI i)).comp hns.tendsto_atTop
      have := ((hQ1 i).add h1).add h2
      rw [add_zero, add_zero] at this
      refine this.congr fun m => ?_
      simp only [Function.comp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi := hdec (ns m) j (Finset.mem_range.mp hj) i
      simp only [gridIncr, Pi.add_apply] at hi ⊢
      linear_combination (-(Y (unifPart T (ns m) (j + 1)) i - Y (unifPart T (ns m) j) i
        + (M i (unifPart T (ns m) (j + 1)) - M i (unifPart T (ns m) j)))) * hi
    refine (tendsto_finsetSum Finset.univ fun i _ => hi1 i).congr fun m => ?_
    exact Finset.sum_comm
  -- the Taylor remainders vanish along the subsequence
  have hrem : Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      (f (Y (unifPart T (ns m) (j + 1))) - f (Y (unifPart T (ns m) j))
        - fderiv ℝ f (Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
        - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j)))) atTop (𝓝 0) := by
    set K := |∑ i, LQ1 i| + 1 with hKdef
    have hK : 0 < K := by positivity
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      (hSQ.eventually (gt_mem_nhds (lt_add_one (∑ i, LQ1 i))))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδR⟩ := taylor_two_uniform hf.contDiff hf.unif
      (ε := ε / (2 * K)) (by positivity)
    have hsmall : ∀ᶠ n in atTop, ∀ i, ∀ j < n, |gridIncr T n j (fun t ↦ Y t i)| < δ :=
      Filter.eventually_all.mpr fun i => eventually_abs_sub_unifPart_lt T (hYc i) hδ
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hns.tendsto_atTop.eventually hsmall)
    refine ⟨max M₀ M₁, fun m hm => ?_⟩
    have hsm := hM₁ m (le_of_max_le_right hm)
    have hsq := hM₀ m (le_of_max_le_left hm)
    rw [Real.dist_eq, sub_zero]
    have hSQK : ∑ j ∈ Finset.range (ns m), ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2 ≤ K := by
      have := le_abs_self (∑ i, LQ1 i)
      exact hsq.le.trans (by linarith)
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (ns m),
            ε / (2 * K) * ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hnorm : ‖Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j)‖ < δ :=
            (pi_norm_lt_iff hδ).mpr fun i => by
              rw [Real.norm_eq_abs]; exact hsm i j (Finset.mem_range.mp hj)
          have key := hδR (Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j)) hnorm
          have e : Y (unifPart T (ns m) j) + (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns
                m) j))
              = Y (unifPart T (ns m) (j + 1)) := by abel
          rw [e] at key
          exact key.trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq _) (by positivity))
      _ = ε / (2 * K) * ∑ j ∈ Finset.range (ns m),
            ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ε / (2 * K) * K := by gcongr
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  -- combine
  have hL := (((tendsto_finsetSum Finset.univ fun i _ => hDA i).add
      (tendsto_finsetSum Finset.univ fun i _ => hRS i)).add
      ((tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun k _ =>
        ((hQ i k).add (hE1 i k)).add (hE2 i k)).const_mul (1 / 2))).add hrem
  simp only [add_zero] at hL
  have hconst : Tendsto (fun m ↦ ∑ i, ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j))
          * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
      + ∑ i, ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j))
          * gridIncr T (ns m) j (M i)
      + (1 / 2) * ∑ i, ∑ k, (∑ j ∈ Finset.range (ns m), pd2 f i k (Y (unifPart T (ns m) j))
            * gridIncr T (ns m) j (M i)
            * gridIncr T (ns m) j (M k)
          + ∑ j ∈ Finset.range (ns m), pd2 f i k (Y (unifPart T (ns m) j))
            * gridIncr T (ns m) j (fun t ↦ Y t k)
            * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + ∑ j ∈ Finset.range (ns m), pd2 f i k (Y (unifPart T (ns m) j))
            * gridIncr T (ns m) j (M i)
            * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb))
      + ∑ j ∈ Finset.range (ns m), (f (Y (unifPart T (ns m) (j + 1))) - f (Y (unifPart T (ns m) j))
          - fderiv ℝ f (Y (unifPart T (ns m) j))
              (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
          - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T (ns m) j))
              (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
              (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))))
      atTop (𝓝 (f (Y T) - f y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hid (ns m) (lt_of_lt_of_le hm (hns.id_le m))
  have huniq := tendsto_nhds_unique hconst hL
  linarith

/-! ### Itô processes driven by a Brownian family -/

section Probabilistic

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}

lemma itoContinuousMod_zero_ae (hW : IsFilteredPreBrownian W ℱ μ) (T : ℝ≥0)
    (hWc : ∀ ω, Continuous fun u : ℝ≥0 ↦ W u ω) (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, itoContinuousMod T hW.measurable_eval φ 0 ω = 0 := by
  have h1 := itoContinuousMod_modification hW T hW.measurable_eval hWc φ (zero_le : (0 : ℝ≥0) ≤ T)
  rw [CommonProcessGeneral.itoProcessCLM_zero_time hW T φ] at h1
  filter_upwards [h1, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω e1 e2
  rw [e1, e2, Pi.zero_apply]

omit [IsProbabilityMeasure μ] in
lemma goodProcess_comp {ι : Type*} [Fintype ι] {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ}
    (hY : ∀ i, ContProcess ℱ μ T (Y i)) {g : (ι → ℝ) → ℝ} (hg : Continuous g) {C : ℝ}
    (hgb : ∀ y, |g y| ≤ C) : GoodProcess ℱ μ T (fun t ω ↦ g (fun i ↦ Y i t ω)) C where
  adapted t := by
    have hm : ∀ i, Measurable[ℱ t] (Y i t) := fun i => (hY i).adapted t
    letI : MeasurableSpace Ω := ℱ t
    exact hg.measurable.comp (measurable_pi_lambda hm)
  pred := by
    have hm : ∀ i, Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ Y i p.1 p.2) :=
      fun i => (hY i).pred
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.measurable.comp (measurable_pi_lambda hm)
  bdd _ _ := hgb _
  cont := by
    have h := ae_all_iff.mpr fun i => (hY i).cont
    filter_upwards [h] with ω hω
    exact hg.comp_continuousOn (continuousOn_pi.mpr hω)
  nonneg := (abs_nonneg _).trans (hgb 0)

omit [IsProbabilityMeasure μ] in
lemma goodProcess_one (T : ℝ≥0) : GoodProcess ℱ μ T (fun _ _ ↦ (1 : ℝ)) 1 where
  adapted _ := measurable_const
  pred := measurable_const
  bdd _ _ := by simp
  cont := Eventually.of_forall fun _ => continuousOn_const
  nonneg := zero_le_one

omit [IsProbabilityMeasure μ] in
lemma goodProcess_pd {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    {Y : ι → ℝ≥0 → Ω → ℝ} (hY : ∀ i, ContProcess ℱ μ T (Y i)) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ}
    (hf : ItoTest f C₁ C₂) (i : ι) :
    GoodProcess ℱ μ T (fun t ω ↦ pd f i (fun l ↦ Y l t ω)) C₁ :=
  goodProcess_comp hY (hf.continuous_pd i) (hf.abs_pd_le i)

omit [IsProbabilityMeasure μ] in
lemma goodProcess_pd2 {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    {Y : ι → ℝ≥0 → Ω → ℝ} (hY : ∀ i, ContProcess ℱ μ T (Y i)) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ}
    (hf : ItoTest f C₁ C₂) (i k : ι) :
    GoodProcess ℱ μ T (fun t ω ↦ pd2 f i k (fun l ↦ Y l t ω)) C₂ :=
  goodProcess_comp hY (hf.continuous_pd2 i k) (hf.abs_pd2_le i k)

/-- The martingale part of an Itô process driven by a Brownian family: the continuous versions
of the integrals `∫₀ᵗ φⱼ dBⱼ`, summed over the members `j`. -/
def itoFamilyMod (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, itoContinuousMod T (hB.filtered j).measurable_eval (φ j) t ω

/-- On two members the martingale part is the sum of the two continuous Itô integrals. -/
lemma itoFamilyMod_pair {B Z : ℝ≥0 → Ω → ℝ} (hP : IsBrownianFamily ![B, Z] ℱ μ) (T : ℝ≥0)
    (φ : Fin 2 → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (t : ℝ≥0) (ω : Ω) :
    itoFamilyMod hP T φ t ω = itoContinuousMod T hP.left.measurable_eval (φ 0) t ω
      + itoContinuousMod T hP.right.measurable_eval (φ 1) t ω :=
  Fin.sum_univ_two _

lemma gridIncr_itoFamilyMod (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (n j : ℕ)
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (ω : Ω) :
    gridIncr T n j (fun t ↦ itoFamilyMod hB T φ t ω) =
      ∑ m, (itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n (j + 1)) ω
        - itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n j) ω) := by
  simp only [gridIncr, itoFamilyMod, Finset.sum_sub_distrib]

lemma itoFamilyMod_continuousOn (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0)
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ itoFamilyMod hB T φ t ω) (Set.Icc 0 T) := by
  filter_upwards [ae_all_iff.mpr fun m ↦ itoContinuousMod_continuousOn (hB.filtered m) T
    (hB.filtered m).measurable_eval (hBc m) (φ m)] with ω h
  exact continuousOn_finsetSum _ fun m _ ↦ h m

lemma itoFamilyMod_zero_ae (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0)
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, itoFamilyMod hB T φ 0 ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun m ↦ itoContinuousMod_zero_ae (hB.filtered m) T (hBc m)
    (φ m)] with ω h
  exact Finset.sum_eq_zero fun m _ ↦ h m

/-- A continuous Itô process started from `y i ω` on the supplied filtration. The process
starts at `y` almost surely when the drivers have continuous paths, so `y` has a time-zero
measurable version (`ItoProc.initial_ae`). Each diffusion coefficient represents its
corresponding predictable `L²` kernel. -/
structure ItoProc {ι : Type*} (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (Y : ι → ℝ≥0 → Ω → ℝ) (y : ι → Ω → ℝ) (a : ι → ℝ≥0 → Ω → ℝ)
    (b : ι → J → ℝ≥0 → Ω → ℝ) (φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) : Prop where
  proc : ∀ i, ContProcess ℱ μ T (Y i)
  drift : ∀ᵐ ω ∂μ, ∀ i, ContinuousOn (fun t ↦ a i t ω) (Set.Icc 0 T)
  diff : ∀ i j, ContProcess ℱ μ T (b i j)
  ker : ∀ i j, ⇑(φ i j) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ b i j p.1 p.2
  eq : ∀ᵐ ω ∂μ, ∀ i, ∀ t ≤ T, Y i t ω = y i ω + ∫ s in Set.Ioc 0 t, a i s ω ∂leb
    + itoFamilyMod hB T (φ i) t ω

/-- The starting point has the adapted time-zero value of the state as a version. -/
theorem ItoProc.initial_ae {ι : Type*} {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (i : ι) : Y i 0 =ᵐ[μ] y i := by
  filter_upwards [hY.eq, itoFamilyMod_zero_ae hB hBc T (φ i)] with ω hEq hZero
  rw [hEq i 0 zero_le, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, hZero, add_zero,
    add_zero]

/-- Time integrals of `w h₁ h₂` are integrable. -/
lemma integrable_timeIntegral_mul (T : ℝ≥0) {w h₁ h₂ : ℝ≥0 → Ω → ℝ} {C₀ : ℝ}
    (hw : GoodProcess ℱ μ T w C₀) {φ₁ φ₂ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hφ₁ : ⇑φ₁ =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ h₁ p.1 p.2)
    (hφ₂ : ⇑φ₂ =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ h₂ p.1 p.2) :
    Integrable (fun ω ↦ ∫ s, w s ω * h₁ s ω * h₂ s ω ∂(timeMeasureT T)) μ := by
  have hH : Integrable (fun p : ℝ≥0 × Ω ↦ h₁ p.1 p.2 * h₂ p.1 p.2)
      ((timeMeasureT T).prod μ) := by
    have h1 : Integrable (fun p ↦ φ₁ p * φ₂ p) (trimMeasureT (μ := μ) T ℱ) :=
      (Lp.memLp φ₁).integrable_mul (Lp.memLp φ₂)
    have h2 : Integrable (fun p : ℝ≥0 × Ω ↦ h₁ p.1 p.2 * h₂ p.1 p.2)
        (trimMeasureT (μ := μ) T ℱ) := by
      refine h1.congr ?_
      filter_upwards [hφ₁, hφ₂] with p e1 e2
      rw [e1, e2]
    exact integrable_of_integrable_trim ℱ.predictable_le_prod h2
  have hI : Integrable (fun p : ℝ≥0 × Ω ↦ w p.1 p.2 * h₁ p.1 p.2 * h₂ p.1 p.2)
      ((timeMeasureT T).prod μ) := by
    refine (hH.bdd_mul (c := C₀) (hw.pred.mono ℱ.predictable_le_prod le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hw.bdd _ _)).congr
      (Eventually.of_forall fun p => ?_)
    show w p.1 p.2 * (h₁ p.1 p.2 * h₂ p.1 p.2) = _
    ring
  exact hI.integral_prod_right

/-- Riemann–Stieltjes sums are square integrable. -/
lemma memLp_rs (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun u : ℝ≥0 ↦ W u ω) (T
      : ℝ≥0)
    (n : ℕ) {w : ℝ≥0 → Ω → ℝ} {C : ℝ} (hw : GoodProcess ℱ μ T w C)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    MemLp (fun ω ↦ ∑ j ∈ Finset.range n, w (unifPart T n j) ω
      * (itoContinuousMod T hW.measurable_eval φ (unifPart T n (j + 1)) ω
        - itoContinuousMod T hW.measurable_eval φ (unifPart T n j) ω)) 2 μ := by
  refine memLp_finsetSum _ fun j hj => ?_
  have hX := memLp_incrM hW hWc T (Finset.mem_range.mp hj) φ
  refine MemLp.mono (hX.const_mul C)
    (((hw.adapted _).mono (ℱ.le _) le_rfl).aestronglyMeasurable.mul hX.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hw.bdd _ _).trans (le_abs_self C)) (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
lemma integral_abs_sum_le {κ : Type*} (s : Finset κ) {F : κ → Ω → ℝ}
    (hF : ∀ m ∈ s, Integrable (F m) μ) :
    ∫ ω, |∑ m ∈ s, F m ω| ∂μ ≤ ∑ m ∈ s, ∫ ω, |F m ω| ∂μ := by
  rw [← integral_finsetSum _ fun m hm ↦ (hF m hm).abs]
  exact integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg _)
    (integrable_finsetSum _ fun m hm ↦ (hF m hm).abs)
    (Eventually.of_forall fun ω ↦ Finset.abs_sum_le_sum_abs _ _)

omit [IsProbabilityMeasure μ] in
/-- A sequence that is almost surely a finite sum of sequences tending to `0` in `L¹` is
integrable and tends to `0` in `L¹`. -/
lemma tendsto_integral_abs_of_sum {κ : Type*} [Fintype κ] {E : κ → ℕ → Ω → ℝ}
    {G : ℕ → Ω → ℝ} (hE : ∀ p n, Integrable (E p n) μ)
    (hlim : ∀ p, Tendsto (fun n ↦ ∫ ω, |E p n ω| ∂μ) atTop (𝓝 0))
    (hG : ∀ n, ∀ᵐ ω ∂μ, G n ω = ∑ p, E p n ω) :
    (∀ n, Integrable (G n) μ) ∧ Tendsto (fun n ↦ ∫ ω, |G n ω| ∂μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ ∑ p, ∫ ω, |E p n ω| ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun p _ ↦ hlim p
  refine ⟨fun n ↦ (integrable_finsetSum _ fun p _ ↦ hE p n).congr
      ((hG n).mono fun ω h ↦ h.symm), ?_⟩
  refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ abs_nonneg _) (fun n ↦ ?_) hsum
  calc ∫ ω, |G n ω| ∂μ = ∫ ω, |∑ p, E p n ω| ∂μ :=
        integral_congr_ae ((hG n).mono fun ω h ↦ by simp only [h])
    _ ≤ ∑ p, ∫ ω, |E p n ω| ∂μ := integral_abs_sum_le Finset.univ fun p _ ↦ hE p n

omit [IsProbabilityMeasure μ] in
/-- The double sum `∑ⱼ w ⬝ (∑ₘ aₘ)(∑ₘ' bₘ')` read as the sum over pairs of members, minus the
diagonal limits. -/
lemma sum_range_cov_decomp {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) (w : ℕ → ℝ)
    (a b : κ → ℕ → ℝ) (L : κ → ℝ) :
    ∑ j ∈ Finset.range n, w j * (∑ m, a m j) * (∑ m', b m' j) - ∑ m, L m
      = ∑ p : κ × κ, ((∑ j ∈ Finset.range n, w j * a p.1 j * b p.2 j)
          - if p.1 = p.2 then L p.1 else 0) := by
  have h1 : ∑ j ∈ Finset.range n, w j * (∑ m, a m j) * (∑ m', b m' j)
      = ∑ m, ∑ m', ∑ j ∈ Finset.range n, w j * a m j * b m' j := by
    calc _ = ∑ j ∈ Finset.range n, ∑ m, ∑ m', w j * a m j * b m' j :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ m, ∑ j ∈ Finset.range n, ∑ m', w j * a m j * b m' j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  have h2 (m : κ) : ∑ m', (if m = m' then L m else 0) = L m := by simp
  rw [h1, Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib, h2]

omit [IsProbabilityMeasure μ] in
/-- The Riemann–Stieltjes sum against `∑ₘ aₘ`, minus the sum of the limits, is the sum over the
members of the single-member differences. -/
lemma sum_range_rs_decomp {κ : Type*} [Fintype κ] (n : ℕ) (w : ℕ → ℝ) (a : κ → ℕ → ℝ)
    (I : κ → ℝ) :
    ∑ j ∈ Finset.range n, w j * (∑ m, a m j) - ∑ m, I m
      = ∑ m, ((∑ j ∈ Finset.range n, w j * a m j) - I m) := by
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Riemann–Stieltjes sums against the martingale part `∑ⱼ ∫ φⱼ dBⱼ` converge in `L¹`. -/
theorem tendsto_rs_family (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0) {w : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hw : GoodProcess ℱ μ T w C) (φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    (∀ n, Integrable (fun ω ↦ ∑ j ∈ Finset.range n, w (unifPart T n j) ω
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T φ t ω)
        - ∑ m, itoIntegralCLMT (hB.filtered m) T (mulKernel T hw.pred hw.bdd (φ m)) ω) μ) ∧
    Tendsto (fun n ↦ ∫ ω, |∑ j ∈ Finset.range n, w (unifPart T n j) ω
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T φ t ω)
        - ∑ m, itoIntegralCLMT (hB.filtered m) T (mulKernel T hw.pred hw.bdd (φ m)) ω| ∂μ)
      atTop (𝓝 0) := by
  have mE : ∀ (m : J) n, MemLp (fun ω ↦ ∑ j ∈ Finset.range n, w (unifPart T n j) ω
      * (itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n (j + 1)) ω
        - itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n j) ω)
      - itoIntegralCLMT (hB.filtered m) T (mulKernel T hw.pred hw.bdd (φ m)) ω) 2 μ :=
    fun m n ↦ (memLp_rs (hB.filtered m) (hBc m) T n hw (φ m)).sub (Lp.memLp _)
  refine tendsto_integral_abs_of_sum (μ := μ) (κ := J)
    (E := fun m n ω ↦ ∑ j ∈ Finset.range n, w (unifPart T n j) ω
      * (itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n (j + 1)) ω
        - itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n j) ω)
      - itoIntegralCLMT (hB.filtered m) T (mulKernel T hw.pred hw.bdd (φ m)) ω)
    (fun m n ↦ (mE m n).integrable one_le_two) (fun m ↦ ?_) (fun n ↦ ?_)
  · have h2 := tendsto_riemannStieltjes (hB.filtered m) T (hB.filtered m).measurable_eval
      (hBc m) hw.adapted hw.pred hw.bdd hw.cont (φ m)
    refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ abs_nonneg _)
      (fun n ↦ MathFinLib.integral_abs_le_sqrt_integral_sq (mE m n)) ?_
    simpa using h2.sqrt
  · refine Eventually.of_forall fun ω ↦ ?_
    simp only [gridIncr_itoFamilyMod]
    exact sum_range_rs_decomp n (fun j ↦ w (unifPart T n j) ω)
      (fun m j ↦ itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n (j + 1)) ω
        - itoContinuousMod T (hB.filtered m).measurable_eval (φ m) (unifPart T n j) ω)
      (fun m ↦ itoIntegralCLMT (hB.filtered m) T (mulKernel T hw.pred hw.bdd (φ m)) ω)

/-- Martingale covariation sums for the martingale parts `∑ₘ ∫ φ₁ₘ dBₘ`, `∑ₘ ∫ φ₂ₘ dBₘ` converge
in `L¹` to `∫ w ∑ₘ b₁ₘ b₂ₘ ds`: the same member contributes its quadratic variation
(`tendsto_covariation_same_L2`), two different members have vanishing covariation
(`tendsto_covariation_cross_L2`). -/
theorem tendsto_cov_family [DecidableEq J] (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0) {w : ℝ≥0 → Ω → ℝ} {C₀ : ℝ}
    (hw : GoodProcess ℱ μ T w C₀) {b₁ b₂ : J → ℝ≥0 → Ω → ℝ}
    (hb₁ : ∀ m, ContProcess ℱ μ T (b₁ m)) (hb₂ : ∀ m, ContProcess ℱ μ T (b₂ m))
    {φ₁ φ₂ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hφ₁ : ∀ m, ⇑(φ₁ m) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ b₁ m p.1 p.2)
    (hφ₂ : ∀ m, ⇑(φ₂ m) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ b₂ m p.1 p.2) :
    (∀ n, Integrable (fun ω ↦ ∑ j ∈ Finset.range n, w (unifPart T n j) ω
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T φ₁ t ω)
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T φ₂ t ω)
        - ∫ s, w s ω * ∑ m, b₁ m s ω * b₂ m s ω ∂(timeMeasureT T)) μ) ∧
    Tendsto (fun n ↦ ∫ ω, |∑ j ∈ Finset.range n, w (unifPart T n j) ω
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T φ₁ t ω)
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T φ₂ t ω)
        - ∫ s, w s ω * ∑ m, b₁ m s ω * b₂ m s ω ∂(timeMeasureT T)| ∂μ) atTop (𝓝 0) := by
  have hwm : ∀ t, Measurable (w t) := fun t ↦ (hw.adapted t).mono (ℱ.le t) le_rfl
  have iL : ∀ m, Integrable
      (fun ω ↦ ∫ s, w s ω * b₁ m s ω * b₂ m s ω ∂(timeMeasureT T)) μ :=
    fun m ↦ integrable_timeIntegral_mul T hw (hφ₁ m) (hφ₂ m)
  have hLsum : ∀ᵐ ω ∂μ, ∫ s, w s ω * ∑ m, b₁ m s ω * b₂ m s ω ∂(timeMeasureT T)
      = ∑ m, ∫ s, w s ω * b₁ m s ω * b₂ m s ω ∂(timeMeasureT T) := by
    filter_upwards [hw.cont, ae_all_iff.mpr fun m ↦ (hb₁ m).cont,
      ae_all_iff.mpr fun m ↦ (hb₂ m).cont] with ω h0 h1 h2
    have hi : ∀ m, Integrable (fun s ↦ w s ω * b₁ m s ω * b₂ m s ω) (timeMeasureT T) :=
      fun m ↦ integrableOn_of_continuousOn ((h0.mul (h1 m)).mul (h2 m))
    rw [← integral_finsetSum _ fun m _ ↦ hi m]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    show w s ω * ∑ m, b₁ m s ω * b₂ m s ω = ∑ m, w s ω * b₁ m s ω * b₂ m s ω
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
  refine tendsto_integral_abs_of_sum (μ := μ) (κ := J × J)
    (E := fun p n ω ↦ (∑ j ∈ Finset.range n, w (unifPart T n j) ω
        * (itoContinuousMod T (hB.filtered p.1).measurable_eval (φ₁ p.1) (unifPart T n (j + 1)) ω
          - itoContinuousMod T (hB.filtered p.1).measurable_eval (φ₁ p.1) (unifPart T n j) ω)
        * (itoContinuousMod T (hB.filtered p.2).measurable_eval (φ₂ p.2) (unifPart T n (j + 1)) ω
          - itoContinuousMod T (hB.filtered p.2).measurable_eval (φ₂ p.2) (unifPart T n j) ω))
        - if p.1 = p.2 then ∫ s, w s ω * b₁ p.1 s ω * b₂ p.1 s ω ∂(timeMeasureT T) else 0)
    (fun p n ↦ ?_) (fun p ↦ ?_) (fun n ↦ ?_)
  · refine (integrable_frozenBilinear (hB.filtered p.1) (hBc p.1) (hB.filtered p.2) (hBc p.2)
      T n hwm hw.bdd (φ₁ p.1) (φ₂ p.2)).sub ?_
    by_cases h : p.1 = p.2
    · simp only [if_pos h]
      exact iL _
    · simp only [if_neg h]
      exact integrable_zero _ _ _
  · obtain ⟨m, m'⟩ := p
    by_cases h : m = m'
    · subst h
      refine (tendsto_covariation_same_L2 (hB.filtered m) (hBc m) T hw (hb₁ m) (hb₂ m)
        (hφ₁ m) (hφ₂ m)).congr fun n ↦ ?_
      simp
    · refine (tendsto_covariation_cross_L2 (hB.pair h) (hBc m) (hBc m') T hw (hb₁ m) (hb₂ m')
        (hφ₁ m) (hφ₂ m')).congr fun n ↦ ?_
      simp [h]
  · filter_upwards [hLsum] with ω hL
    rw [hL]
    simp only [gridIncr_itoFamilyMod]
    exact sum_range_cov_decomp n (fun j ↦ w (unifPart T n j) ω)
      (fun m j ↦ itoContinuousMod T (hB.filtered m).measurable_eval (φ₁ m) (unifPart T n (j + 1)) ω
        - itoContinuousMod T (hB.filtered m).measurable_eval (φ₁ m) (unifPart T n j) ω)
      (fun m j ↦ itoContinuousMod T (hB.filtered m).measurable_eval (φ₂ m) (unifPart T n (j + 1)) ω
        - itoContinuousMod T (hB.filtered m).measurable_eval (φ₂ m) (unifPart T n j) ω)
      (fun m ↦ ∫ s, w s ω * b₁ m s ω * b₂ m s ω ∂(timeMeasureT T))

end Probabilistic

section Main

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}

/-- **Itô's formula for a finite-dimensional state driven by a Brownian family** (terminal time `T`,
with a possibly random start). For an
`ι`-indexed continuous Itô process `Y` driven by the Brownian family `B` and a test function `f`,
almost surely

  `f(Y_T) = f(y(ω)) + ∫₀ᵀ (∑ᵢ ∂ᵢf(Y) aⁱ + ½ ∑ᵢₖ ∂ᵢₖf(Y) ∑ⱼ bⁱʲ bᵏʲ) ds
      + ∑ᵢ ∑ⱼ ∫₀ᵀ ∂ᵢf(Y) bⁱʲ dBⱼ`. -/
theorem ito_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂) :
    ∀ᵐ ω ∂μ, f (fun i ↦ Y i T ω) = f (fun i ↦ y i ω)
      + ∫ s in Set.Ioc 0 T, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, itoIntegralCLMT (hB.filtered m) T (mulKernel T (goodProcess_pd hY.proc hf i).pred
          (goodProcess_pd hY.proc hf i).bdd (φ i m)) ω := by
  classical
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_of_integral_abs_fintype (μ := μ)
    (κ := ι ⊕ (ι × ι) ⊕ ι)
    (F := Sum.elim (fun i n ω ↦ ∑ j ∈ Finset.range n, pd f i (fun l ↦ Y l (unifPart T n j) ω)
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T (φ i) t ω)
        - ∑ m, itoIntegralCLMT (hB.filtered m) T (mulKernel T (goodProcess_pd hY.proc hf i).pred
          (goodProcess_pd hY.proc hf i).bdd (φ i m)) ω)
      (Sum.elim (fun ik n ω ↦ ∑ j ∈ Finset.range n,
          pd2 f ik.1 ik.2 (fun l ↦ Y l (unifPart T n j) ω)
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T (φ ik.1) t ω)
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T (φ ik.2) t ω)
        - ∫ s, pd2 f ik.1 ik.2 (fun l ↦ Y l s ω) * ∑ m, b ik.1 m s ω * b ik.2 m s ω
            ∂(timeMeasureT T))
      (fun i n ω ↦ ∑ j ∈ Finset.range n, 1
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T (φ i) t ω)
        * gridIncr T n j (fun t ↦ itoFamilyMod hB T (φ i) t ω)
        - ∫ s, 1 * ∑ m, b i m s ω * b i m s ω ∂(timeMeasureT T))))
    (by
      rintro (i | ik | i) n
      · exact (tendsto_rs_family hB hBc T (goodProcess_pd hY.proc hf i) (φ i)).1 n
      · exact (tendsto_cov_family hB hBc T (goodProcess_pd2 hY.proc hf ik.1 ik.2)
          (hY.diff ik.1) (hY.diff ik.2) (hY.ker ik.1) (hY.ker ik.2)).1 n
      · exact (tendsto_cov_family hB hBc T (goodProcess_one T)
          (hY.diff i) (hY.diff i) (hY.ker i) (hY.ker i)).1 n)
    (by
      rintro (i | ik | i)
      · exact (tendsto_rs_family hB hBc T (goodProcess_pd hY.proc hf i) (φ i)).2
      · exact (tendsto_cov_family hB hBc T (goodProcess_pd2 hY.proc hf ik.1 ik.2)
          (hY.diff ik.1) (hY.diff ik.2) (hY.ker ik.1) (hY.ker ik.2)).2
      · exact (tendsto_cov_family hB hBc T (goodProcess_one T)
          (hY.diff i) (hY.diff i) (hY.ker i) (hY.ker i)).2)
  have hcM : ∀ᵐ ω ∂μ, ∀ i, ContinuousOn (fun t ↦ itoFamilyMod hB T (φ i) t ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i ↦ itoFamilyMod_continuousOn hB hBc T (φ i)
  have h0M : ∀ᵐ ω ∂μ, ∀ i, itoFamilyMod hB T (φ i) 0 ω = 0 :=
    ae_all_iff.mpr fun i ↦ itoFamilyMod_zero_ae hB hBc T (φ i)
  have hYc : ∀ᵐ ω ∂μ, ∀ i, ContinuousOn (fun t ↦ Y i t ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i ↦ (hY.proc i).cont
  have hbc : ∀ᵐ ω ∂μ, ∀ i m, ContinuousOn (fun t ↦ b i m t ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun m ↦ (hY.diff i m).cont
  filter_upwards [hY.eq, hY.drift, hcM, h0M, hYc, hbc, hae]
    with ω hωeq hωa hωM hω0M hωY hωb hωF
  have hRS : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        pd f i (fun l ↦ Y l (unifPart T (ns m) j) ω)
        * gridIncr T (ns m) j (fun t ↦ itoFamilyMod hB T (φ i) t ω)) atTop
      (𝓝 (∑ m, itoIntegralCLMT (hB.filtered m) T (mulKernel T (goodProcess_pd hY.proc hf i).pred
          (goodProcess_pd hY.proc hf i).bdd (φ i m)) ω)) := fun i ↦
    tendsto_sub_nhds_zero_iff.mp (hωF (Sum.inl i))
  have hQ : ∀ i k, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        pd2 f i k (fun l ↦ Y l (unifPart T (ns m) j) ω)
        * gridIncr T (ns m) j (fun t ↦ itoFamilyMod hB T (φ i) t ω)
        * gridIncr T (ns m) j (fun t ↦ itoFamilyMod hB T (φ k) t ω)) atTop
      (𝓝 (∫ s, pd2 f i k (fun l ↦ Y l s ω) * ∑ m, b i m s ω * b k m s ω
            ∂(timeMeasureT T))) := fun i k ↦
    tendsto_sub_nhds_zero_iff.mp (hωF (Sum.inr (Sum.inl (i, k))))
  have hQ1 : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        gridIncr T (ns m) j (fun t ↦ itoFamilyMod hB T (φ i) t ω)
        * gridIncr T (ns m) j (fun t ↦ itoFamilyMod hB T (φ i) t ω)) atTop
      (𝓝 (∫ s, 1 * ∑ m, b i m s ω * b i m s ω ∂(timeMeasureT T))) := by
    intro i
    refine (tendsto_sub_nhds_zero_iff.mp (hωF (Sum.inr (Sum.inr i)))).congr fun m ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_mul]
  have key := ito_assembly (T := T) hf (y := fun i ↦ y i ω) (Y := fun t l ↦ Y l t ω)
    (M := fun i t ↦ itoFamilyMod hB T (φ i) t ω) (a := fun i s ↦ a i s ω)
    hωeq hωa hωM hωY hω0M hns hRS hQ hQ1
  have hYv : ContinuousOn (fun t l ↦ Y l t ω) (Set.Icc 0 T) := continuousOn_pi.mpr hωY
  have hPi : ∀ i, IntegrableOn (fun s ↦ pd f i (fun l ↦ Y l s ω) * a i s ω) (Set.Ioc 0 T) leb :=
    fun i ↦ integrableOn_of_continuousOn (((hf.continuous_pd i).comp_continuousOn hYv).mul (hωa i))
  have hQi : ∀ i k, IntegrableOn (fun s ↦ pd2 f i k (fun l ↦ Y l s ω)
      * ∑ m, b i m s ω * b k m s ω) (Set.Ioc 0 T) leb := fun i k ↦
    integrableOn_of_continuousOn (((hf.continuous_pd2 i k).comp_continuousOn hYv).mul
      (continuousOn_finsetSum _ fun m _ ↦ (hωb i m).mul (hωb k m)))
  have hint : ∫ s in Set.Ioc 0 T, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
        + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
            * ∑ m, b i m s ω * b k m s ω) ∂leb
      = ∑ i, ∫ s in Set.Ioc 0 T, pd f i (fun l ↦ Y l s ω) * a i s ω ∂leb
        + (1 / 2) * ∑ i, ∑ k, ∫ s in Set.Ioc 0 T, pd2 f i k (fun l ↦ Y l s ω)
            * ∑ m, b i m s ω * b k m s ω ∂leb := by
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ hPi i)
      ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hQi i k).const_mul _),
      integral_finsetSum _ fun i _ ↦ hPi i, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hQi i k]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun k _ ↦ hQi i k
  rw [hint]
  simp only [timeMeasureT] at key
  linear_combination key

end Main

end CommonIto
end MathFinLib.FilteredIto
