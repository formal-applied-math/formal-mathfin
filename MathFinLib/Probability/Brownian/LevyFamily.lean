/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedMartingale
import MathFinLib.Probability.Brownian.LevyCharacterization
import MathFinLib.Probability.Dependence.IndepPast
import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale
public import BrownianMotion.StochasticIntegral.LocalMartingale
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-!
# Lévy's characterisation for a family of local martingales

Continuous local martingales `M j` from zero, on any index type, with brackets
`⟨M i, M j⟩ t = δ_ij t` are a Brownian family for their filtration: each is a Brownian motion, the
paths are independent, and the vector of all increments after `s` is independent of the past at `s`.
The converse holds too, so the brackets characterise a Brownian family among the continuous adapted
families from zero.

The proof uses the scalar theorem (`LevyCharacterization.isFilteredPreBrownian_of_localMartingale`)
for the unit combinations `∑ j ∈ S, a j * M j`. A random vector is independent of a σ-algebra when
each of its linear functionals is (`indep_comap_of_forall_dual`), so the increments of the vector
`(M j)_{j ∈ S}` are independent of the past. Hence so is the restarted path
(`indep_comap_restart`), and the vector is a Gaussian process, whose uncorrelated members are
independent.

## Main results

* `isBrownianFamily_of_localMartingale`: Lévy's characterisation for a family.
* `isBrownianFamily_iff_isLocalMartingale`: the same as an equivalence.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.16

## Tags

Lévy characterization, Brownian motion, continuous local martingale, quadratic covariation,
Gaussian process, MSC 60J65, MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

section Levy

variable [IsProbabilityMeasure P] {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
  (hadapt : ∀ j, StronglyAdapted 𝓕 (M j)) (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
  (hzero : ∀ j ω, M j 0 ω = 0) (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
  (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
  (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P)
include hadapt hcont hzero hM hsq hcross

/-- A combination of the members with unit coefficient vector is a Brownian motion of the
filtration. -/
theorem isFilteredPreBrownian_sum [Fintype J] {a : J → ℝ} (ha : ∑ j, a j ^ 2 = 1) :
    IsFilteredPreBrownian (fun t ω ↦ ∑ j, a j * M j t ω) 𝓕 P := by
  classical
  refine LevyCharacterization.isFilteredPreBrownian_of_localMartingale (fun t ↦ ?_)
    (fun ω ↦ continuous_finsetSum _ fun j _ ↦ (hcont j ω).const_mul (a j))
    (fun ω ↦ by simp [hzero]) (isLocalMartingale_linearCombination _ (fun j _ ↦ hM j) a) ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hadapt j t).const_mul (a j)
  · have hX (p : J × J) : IsLocalMartingale
        (fun t ω ↦ M p.1 t ω * M p.2 t ω - if p.1 = p.2 then (t : ℝ) else 0) 𝓕 P := by
      by_cases hp : p.1 = p.2
      · simpa only [hp, ite_true, ← sq] using hsq p.2
      · simpa only [hp, ite_false, sub_zero] using hcross p.1 p.2 hp
    have h := isLocalMartingale_linearCombination Finset.univ (fun p _ ↦ hX p)
      fun p : J × J ↦ a p.1 * a p.2
    convert h using 3 with t ω
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← sq, ← Finset.sum_mul, ha, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- A combination of the members is a multiple of a Brownian motion of the filtration, and the
factor is the Euclidean norm of the coefficients. -/
theorem exists_isFilteredPreBrownian_sum_eq [Fintype J] {a : J → ℝ} (ha : a ≠ 0) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsFilteredPreBrownian B 𝓕 P ∧
      ∀ t ω, ∑ j, a j * M j t ω = √(∑ j, a j ^ 2) * B t ω := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h0 : 0 < ∑ j, a j ^ 2 := Finset.sum_pos' (fun j _ ↦ sq_nonneg (a j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hc : √(∑ j, a j ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  refine ⟨_, isFilteredPreBrownian_sum hadapt hcont hzero hM hsq hcross
    (a := fun j ↦ a j / √(∑ j, a j ^ 2)) ?_, fun t ω ↦ ?_⟩
  · simp only [div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt h0.le, div_self h0.ne']
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hc]

/-- The value of a combination of the members at a time is a normal variable whose variance is the
squared norm of the coefficients times the time. -/
theorem hasGaussianLaw_sum [Fintype J] (a : J → ℝ) (t : ℝ≥0) :
    HasGaussianLaw (fun ω ↦ ∑ j, a j * M j t ω) P ∧
      Var[fun ω ↦ ∑ j, a j * M j t ω; P] = (∑ j, a j ^ 2) * t := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact ⟨⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]; infer_instance⟩,
      by simp [variance_eq_integral]⟩
  · obtain ⟨B, hB, he⟩ := exists_isFilteredPreBrownian_sum_eq hadapt hcont hzero hM hsq hcross ha
    simp only [he]
    refine ⟨(hB.isGaussianProcess.hasGaussianLaw_eval t).fun_smul _, ?_⟩
    rw [variance_const_mul, (hB.hasLaw_eval t).variance_eq, variance_id_gaussianReal,
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j))]

/-- The increments of any combination of the members are independent of the past. -/
theorem indep_sum_increment [Fintype J] (a : J → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ ∑ j, a j * (M j t ω - M j s ω)) inferInstance)
      (𝓕 s) P := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, MeasurableSpace.comap_const]
    exact indep_bot_left _
  · obtain ⟨B, hB, he⟩ := exists_isFilteredPreBrownian_sum_eq hadapt hcont hzero hM hsq hcross ha
    refine indep_of_indep_of_le_left (hB.indep s t hst) ?_
    have he' : (fun ω ↦ ∑ j, a j * (M j t ω - M j s ω))
        = (fun x ↦ √(∑ j, a j ^ 2) * x) ∘ (B t - B s) := by
      funext ω
      simp only [mul_sub, Finset.sum_sub_distrib, he, Function.comp_apply, Pi.sub_apply]
    rw [he', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const_mul _).comap_le

/-- The vector of the members of a finite family has increments independent of the past. -/
theorem indep_vector_increment [Finite J] {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap ((fun ω j ↦ M j t ω) - fun ω j ↦ M j s ω) inferInstance)
      (𝓕 s) P := by
  classical
  have := Fintype.ofFinite J
  have hm (j : J) (t : ℝ≥0) : Measurable (M j t) := ((hadapt j t).mono (𝓕.le t)).measurable
  refine indep_comap_of_forall_dual
    ((Measurable.of_eval fun j ↦ hm j t).sub (Measurable.of_eval fun j ↦ hm j s)) (𝓕.le s)
    fun L ↦ ?_
  convert indep_sum_increment hadapt hcont hzero hM hsq hcross
    (fun j ↦ L fun i ↦ if j = i then 1 else 0) hst using 2
  funext ω
  exact (L.toLinearMap.pi_apply_eq_sum_univ _).trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

/-- Lévy's characterisation for a finite family. -/
theorem isBrownianFamily_of_finite [Finite J] : IsBrownianFamily M 𝓕 P := by
  classical
  have := Fintype.ofFinite J
  have hm (j : J) (t : ℝ≥0) : Measurable (M j t) := ((hadapt j t).mono (𝓕.le t)).measurable
  have hB (j : J) : IsFilteredPreBrownian (M j) 𝓕 P :=
    LevyCharacterization.isFilteredPreBrownian_of_localMartingale (hadapt j) (hcont j)
      (hzero j) (hM j) (hsq j)
  let X : ℝ≥0 → Ω → J → ℝ := fun t ω j ↦ M j t ω
  have hX (t : ℝ≥0) : Measurable[𝓕 t] (X t) :=
    @Measurable.of_eval _ _ _ (𝓕 t) _ _ fun j ↦ (hadapt j t).measurable
  have hind (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P :=
    indep_vector_increment hadapt hcont hzero hM hsq hcross hst
  refine ⟨fun j ↦ (hB j).toIsPreBrownianReal, hadapt, ?_, fun s ↦ ?_⟩
  · -- the vector is a Gaussian process, and its members are uncorrelated
    have hincr : HasIndepIncrements X P := hasIndepIncrements_of_indep_past 𝓕 hX hind
    have hlaw (t : ℝ≥0) : HasGaussianLaw (X t) P := by
      have hXt : AEMeasurable (X t) P := ((hX t).mono (𝓕.le t) le_rfl).aemeasurable
      refine ⟨hXt, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hXt,
        show L ∘ X t = fun ω ↦ ∑ j, (L fun i ↦ if j = i then 1 else 0) * M j t ω from
          funext fun ω ↦ (L.toLinearMap.pi_apply_eq_sum_univ _).trans
            (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)]
      exact (hasGaussianLaw_sum hadapt hcont hzero hM hsq hcross _ t).1.isGaussian_map
    have hG : IsGaussianProcess X P := hincr.isGaussianProcess hlaw
      (ae_of_all _ fun ω ↦ funext fun j ↦ hzero j ω)
    have hG' : IsGaussianProcess (fun (p : (_ : J) × ℝ≥0) ω ↦ M p.1 p.2 ω) P :=
      hG.of_isGaussianProcess fun p ↦
        ⟨{p.2}, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) p.1).comp
          (.proj (R := ℝ) (φ := fun _ : ({p.2} : Finset ℝ≥0) ↦ J → ℝ) ⟨p.2, by simp⟩),
          fun ω ↦ rfl⟩
    have hL2 (j : J) (t : ℝ≥0) : MemLp (M j t) 2 P :=
      ((hB j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    -- the covariance at one time comes from the variance of the sum
    have hsame (i j : J) (hij : i ≠ j) (t : ℝ≥0) : cov[M i t, M j t; P] = 0 := by
      have ha : ∑ k, ((if k = i then 1 else 0) + if k = j then (1 : ℝ) else 0) ^ 2 = 2 := by
        simp [add_sq, Finset.sum_add_distrib, hij.symm, one_add_one_eq_two]
      have h := (hasGaussianLaw_sum hadapt hcont hzero hM hsq hcross
        (fun k ↦ (if k = i then 1 else 0) + if k = j then 1 else 0) t).2
      rw [ha] at h
      simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at h
      rw [variance_fun_add (hL2 i t) (hL2 j t)] at h
      have hv (j : J) : Var[M j t; P] = t := by
        rw [((hB j).hasLaw_eval t).variance_eq, variance_id_gaussianReal]
      rw [hv, hv] at h
      linarith
    have hle (i j : J) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) : cov[M i s, M j t; P] = 0 := by
      have hd : IndepFun (M i s) (M j t - M j s) P := by
        rw [IndepFun_iff_Indep]
        exact (indep_of_indep_of_le_right ((hB j).indep s t hst)
          (hadapt i s).measurable.comap_le).symm
      rw [show M j t = M j s + (M j t - M j s) by abel,
        covariance_add_right (hL2 i s) (hL2 j s) ((hL2 j t).sub (hL2 j s)), hsame i j hij,
        hd.covariance_eq_zero (hL2 i s) ((hL2 j t).sub (hL2 j s)), add_zero]
    refine hG'.iIndepFun_of_covariance_eq_zero (fun j t ↦ (hm j t).aemeasurable)
      fun i j hij s t ↦ ?_
    rcases le_total s t with hst | hst
    · exact hle i j hij s t hst
    · rw [covariance_comm]
      exact hle j i hij.symm t s hst
  · have h := indep_comap_restart hX hind s
    refine (indep_of_indep_of_le_left h ?_).symm
    have : (fun ω j u ↦ M j (s + u) ω - M j s ω)
        = (fun (f : ℝ≥0 → J → ℝ) j u ↦ f u j) ∘ fun ω u ↦ X (s + u) ω - X s ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.comap_le ?_)
    fun_prop

/-- **Lévy's characterisation for a family.** Continuous adapted local martingales from zero, on any
index type, such that `M j ² - t` and, for `i ≠ j`, `M i * M j` are local martingales, that is with
brackets `⟨M i, M j⟩ t = δ_ij t`, are a Brownian family for the filtration. No condition is put on
the null sets of the filtration. -/
theorem isBrownianFamily_of_localMartingale : IsBrownianFamily M 𝓕 P := by
  classical
  have hfin (S : Finset J) : IsBrownianFamily (fun j : S ↦ M j) 𝓕 P :=
    isBrownianFamily_of_finite (fun j ↦ hadapt j) (fun j ↦ hcont j) (fun j ↦ hzero j)
      (fun j ↦ hM j) (fun j ↦ hsq j) fun i j hij ↦ hcross i j fun h ↦ hij (Subtype.ext h)
  have hm (j : J) (t : ℝ≥0) : Measurable (M j t) := ((hadapt j t).mono (𝓕.le t)).measurable
  refine ⟨fun j ↦ ?_, hadapt, ?_, fun s ↦ ?_⟩
  · exact (LevyCharacterization.isFilteredPreBrownian_of_localMartingale (hadapt j) (hcont j)
      (hzero j) (hM j) (hsq j)).toIsPreBrownianReal
  · exact iIndepFun_iff_finset.2 fun S ↦ (hfin S).paths_independent
  · let m : J → MeasurableSpace Ω := fun j ↦
      MeasurableSpace.comap (fun ω u ↦ M j (s + u) ω - M j s ω) inferInstance
    have hsup : MeasurableSpace.comap (fun ω j u ↦ M j (s + u) ω - M j s ω) inferInstance
        = ⨆ S : Finset J, ⨆ j ∈ S, m j := by
      rw [← iSup_eq_iSup_finset, show (inferInstance : MeasurableSpace (J → ℝ≥0 → ℝ))
        = MeasurableSpace.pi from rfl, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]
      rfl
    have hmle (j : J) : m j ≤ mΩ :=
      (Measurable.of_eval fun u ↦ (hm j _).sub (hm j _)).comap_le
    have hmS (S : Finset J) : Indep (⨆ j ∈ S, m j) (𝓕 s) P :=
      indep_of_indep_of_le_left ((hfin S).future_independent s).symm (iSup₂_le fun j hj ↦
        MeasurableSpace.comap_le_comap_pi (X := fun _ : S ↦ ℝ≥0 → ℝ)
          (g := fun j ω u ↦ M j (s + u) ω - M j s ω) ⟨j, hj⟩)
    have hmono : Monotone fun S : Finset J ↦ ⨆ j ∈ S, m j := fun _ _ hST ↦
      biSup_mono fun _ hj ↦ Finset.mem_of_subset hST hj
    rw [hsup]
    exact (indep_iSup_of_monotone hmS (fun S ↦ iSup₂_le fun j _ ↦ hmle j) (𝓕.le s) hmono).symm

omit hM hsq hcross in
/-- **Lévy's characterisation for a family, as an equivalence.** A family of continuous adapted
processes from zero is a Brownian family if and only if its members are local martingales with
brackets `⟨M i, M j⟩ t = δ_ij t`. -/
theorem isBrownianFamily_iff_isLocalMartingale :
    IsBrownianFamily M 𝓕 P ↔ (∀ j, IsLocalMartingale (M j) 𝓕 P) ∧
      (∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P) ∧
      ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P := by
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩, fun h ↦
    isBrownianFamily_of_localMartingale hadapt hcont hzero h.1 h.2.1 h.2.2⟩
  · have := h.filtered j
    exact Martingale.IsLocalMartingale (IsPreBrownianReal.isMartingale (M j) 𝓕 P)
      fun ω ↦ (hcont j ω).isCadlag
  · have := h.filtered j
    exact Martingale.IsLocalMartingale
      (IsFilteredPreBrownian.squareSubTime_isMartingale (X := M j)) fun ω ↦
      (((hcont j ω).pow 2).sub NNReal.continuous_coe).isCadlag
  · exact Martingale.IsLocalMartingale (h.martingale_mul hij)
      fun ω ↦ ((hcont i ω).mul (hcont j ω)).isCadlag

end Levy

end MathFinLib
