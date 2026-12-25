/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Jumps.PoissonRandomMeasureLaplace
public import MathFinLib.Probability.Jumps.PoissonThinning
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Process.Basic

/-!
# Poisson random measures exist

For every σ-finite measure `m` on a measurable space `S` there is a Poisson random measure of
intensity `m` (`exists_isPoissonRandomMeasure`). In particular, for every σ-finite `ν` there is a
random measure of jumps on `[0, ∞) × E` of intensity `dt ν(dx)` (`exists_poissonRandomMeasure`), the
object against which the compensated integrals of the library are built.

* **Finite intensity.** For `m = Λ ρ` with a probability measure `ρ` take a Poisson number `K` of
  mean `Λ` and independent points `Y 0, Y 1, …` of law `ρ`, and let `N` have the points
  `Y 0, …, Y (K - 1)` (`isPoissonRandomMeasure_sum_dirac`). The number of points in `B` is a Poisson
  count split by a mark. The numbers of points in several sets disjoint from `D` are the sum of a
  vector-valued function of the point which is zero on `D`, so they are independent of the number of
  points in `D` (`indepFun_sum_range_poisson`).
* **Superposition.** The sum of countably many independent Poisson random measures is one, and the
  intensities add (`IsPoissonRandomMeasure.sum`). For one set this is the law of a countable sum of
  independent Poisson variables, a limit of finite sums (`hasLaw_tsum_poissonMeasureENN`), and the
  sum is infinite if the means have an infinite sum.
* A σ-finite measure is a countable sum of finite measures.

## Main results

* `IsPoissonRandomMeasure.of_sigmaFinite`: for a σ-finite intensity it is enough to know the counts
  on sets of finite intensity.
* `IsPoissonRandomMeasure.sum`: superposition.
* `isPoissonRandomMeasure_sum_dirac`: a Poisson number of independent points.
* `exists_isPoissonRandomMeasure`, `exists_poissonRandomMeasure`: existence.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Theorem 3.3,
  Proposition 3.5 and Theorem 3.6
* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §2.3

## Tags

Poisson random measure, existence, superposition theorem, mixed binomial process, σ-finite
intensity, Lévy measure, MSC 60G55, MSC 60G57
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]

/-! ### Superposition -/

namespace IsPoissonRandomMeasure

variable {N : Ω → Measure S} {m : Measure S} {P : Measure Ω}

/-- **For a σ-finite intensity the sets of finite intensity suffice.** Let the number of points in
each measurable set `B` be measurable, with the Poisson law of mean `m B` if `m B` is finite, and
let the numbers of points in the sets disjoint from `D` be jointly independent of the number in `D`.
Then `N` is a Poisson random measure of intensity `m`: it follows that a set of infinite intensity
has almost surely infinitely many points. -/
theorem of_sigmaFinite [SigmaFinite m]
    (hm : ∀ {B : Set S}, MeasurableSet B → Measurable fun ω ↦ N ω B)
    (hlaw : ∀ {B : Set S}, MeasurableSet B → m B ≠ ⊤ →
      P.map (fun ω ↦ N ω B) = poissonMeasureENN (m B).toNNReal)
    (hind : ∀ {D : Set S}, MeasurableSet D →
      Indep (⨆ C ∈ {C : Set S | Disjoint C D ∧ MeasurableSet C},
          MeasurableSpace.comap (fun ω ↦ N ω C) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ N ω D) inferInstance) P) :
    IsPoissonRandomMeasure N m P where
  measurable_eval := hm
  poisson_law := hlaw
  indep_of_disjoint_region := hind
  ae_eq_top {B} hB htop := by
    have h1 (n : ℕ) : MeasurableSet (B ∩ spanningSets m n) :=
      hB.inter (measurableSet_spanningSets m n)
    have h2 (n : ℕ) : m (B ∩ spanningSets m n) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top m n)).ne
    refine ae_eq_top_of_hasLaw_poissonMeasureENN_le (l := atTop)
      (Z := fun n ω ↦ N ω (B ∩ spanningSets m n)) (fun n ↦ ⟨(hm (h1 n)).aemeasurable,
        hlaw (h1 n) (h2 n)⟩) (fun n ω ↦ measure_mono inter_subset_left) ?_
    rw [← ENNReal.tendsto_coe_nhds_top]
    simp only [ENNReal.coe_toNNReal (h2 _)]
    have h3 := tendsto_measure_iUnion_atTop (μ := m) (s := fun n ↦ B ∩ spanningSets m n)
      fun i j hij ↦ inter_subset_inter_right B (monotone_spanningSets m hij)
    rwa [← inter_iUnion, iUnion_spanningSets, inter_univ, htop] at h3

/-- **Superposition.** The sum of countably many independent Poisson random measures is a Poisson
random measure, and the intensities add. -/
theorem sum {ι : Type*} [Countable ι] {N : ι → Ω → Measure S} {m : ι → Measure S}
    (hN : ∀ i, IsPoissonRandomMeasure (N i) (m i) P) (hind : iIndepFun N P) :
    IsPoissonRandomMeasure (fun ω ↦ Measure.sum fun i ↦ N i ω) (Measure.sum m) P where
  measurable_eval hB := by
    simp only [Measure.sum_apply _ hB]
    exact .tsum fun i ↦ (hN i).measurable_eval hB
  poisson_law {B} hB hfin := by
    have hBind : iIndepFun (fun i ω ↦ N i ω B) P :=
      hind.comp (fun _ μ ↦ μ B) fun _ ↦ Measure.measurable_coe hB
    simp only [Measure.sum_apply _ hB] at hfin ⊢
    have h1 (i : ι) : m i B ≠ ⊤ := ne_top_of_tsum_ne_top hfin i
    have h2 : ∀ i, ((m i B).toNNReal : ℝ≥0∞) = m i B := fun i ↦ ENNReal.coe_toNNReal (h1 i)
    have h3 : Summable fun i ↦ (m i B).toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [h2] using hfin)
    rw [(hasLaw_tsum_poissonMeasureENN (fun i ↦ (hN i).hasLaw hB (h1 i)) hBind h3).map_eq]
    congr 1
    rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal hfin, ENNReal.coe_tsum h3]
    exact tsum_congr h2
  ae_eq_top {B} hB htop := by
    have hBind : iIndepFun (fun i ω ↦ N i ω B) P :=
      hind.comp (fun _ μ ↦ μ B) fun _ ↦ Measure.measurable_coe hB
    simp only [Measure.sum_apply _ hB] at htop ⊢
    by_cases h : ∃ i, m i B = ⊤
    · obtain ⟨i, hi⟩ := h
      exact ((hN i).ae_eq_top hB hi).mono fun ω hω ↦ tsum_eq_top_of_eq_top ⟨i, hω⟩
    push Not at h
    refine ae_eq_top_of_hasLaw_poissonMeasureENN_le (l := atTop)
      (hasLaw_finsetSum_poissonMeasureENN (fun i ↦ (hN i).hasLaw hB (h i)) hBind)
      (fun F ω ↦ sum_le_tsum F) ?_
    rw [← ENNReal.tendsto_coe_nhds_top, ← htop]
    simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_toNNReal (h _)]
    exact CompleteLattice.summable.hasSum
  indep_of_disjoint_region {D} hD := by
    have := hind.isProbabilityMeasure
    let a (i : ι) : MeasurableSpace Ω := ⨆ C ∈ {C : Set S | Disjoint C D ∧ MeasurableSet C},
      MeasurableSpace.comap (fun ω ↦ N i ω C) inferInstance
    let b (i : ι) : MeasurableSpace Ω := MeasurableSpace.comap (fun ω ↦ N i ω D) inferInstance
    have hle (i : ι) {C : Set S} (hC : MeasurableSet C) :
        MeasurableSpace.comap (fun ω ↦ N i ω C) inferInstance
          ≤ MeasurableSpace.comap (N i) inferInstance :=
      ((Measure.measurable_coe hC).comp (comap_measurable (N i))).comap_le
    have ha (i : ι) : a i ≤ MeasurableSpace.comap (N i) inferInstance :=
      iSup₂_le fun C hC ↦ hle i hC.2
    have hle' (i : ι) := (hN i).measurable.comap_le
    have hab : iIndep (fun i ↦ a i ⊔ b i) P := (iIndep_iff _ _).2 fun F f hf ↦
      ((iIndepFun_iff_iIndep _ _ _).1 hind).meas_biInter fun i hi ↦
        sup_le (ha i) (hle i hD) _ (hf i hi)
    -- a sum is measurable for each σ-algebra for which all summands are
    have hsum {𝒜 : MeasurableSpace Ω} {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable[𝒜] (f i)) :
        Measurable[𝒜] fun ω ↦ ∑' i, f i ω := .tsum hf
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (indep_iSup_iSup_of_iIndep
      (fun i ↦ (ha i).trans (hle' i)) (fun i ↦ (hle i hD).trans (hle' i)) hab
        fun i ↦ (hN i).indep_of_disjoint_region hD) ?_) (iSup₂_le fun C hC ↦ ?_)
    · simp only [Measure.sum_apply _ hD]
      exact (hsum (𝒜 := ⨆ i, b i) fun i ↦
        (comap_measurable _).mono (le_iSup b i) le_rfl).comap_le
    · simp only [Measure.sum_apply _ hC.2]
      exact (hsum (𝒜 := ⨆ i, a i) fun i ↦
        (comap_measurable _).mono ((le_iSup₂_of_le C hC le_rfl).trans (le_iSup a i))
          le_rfl).comap_le

end IsPoissonRandomMeasure

/-! ### Existence -/

open PoissonThinning in
/-- **A Poisson number of independent points.** Let `K` have the Poisson law of parameter `Λ` and
let the points `Y 0, Y 1, …` be independent with one law `ρ` and independent of `K`. Then the first
`K` points are a Poisson random measure of intensity `Λ ρ`. -/
theorem isPoissonRandomMeasure_sum_dirac {P : Measure Ω} {K : Ω → ℕ} {Y : ℕ → Ω → S} {Λ : ℝ≥0}
    (hKm : Measurable K) (hK : HasLaw K (poissonMeasure Λ) P) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hid : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hKY : IndepFun K (fun ω i ↦ Y i ω) P) :
    IsPoissonRandomMeasure (fun ω ↦ ∑ i ∈ Finset.range (K ω), Measure.dirac (Y i ω))
      (Λ • P.map (Y 0)) P := by
  classical
  have := hind.isProbabilityMeasure
  have h1 {B : Set S} (hB : MeasurableSet B) (ω : Ω) :
      (∑ i ∈ Finset.range (K ω), Measure.dirac (Y i ω)) B = (marksIn Y B (K ω) ω : ℝ≥0∞) := by
    simp [marksIn, sum_apply, Measure.dirac_apply' _ hB, indicator_apply]
  have h2 {B : Set S} (hB : MeasurableSet B) : Measurable fun ω ↦ marksIn Y B (K ω) ω :=
    (measurable_marksIn_uncurry hB).comp (hKm.prodMk (measurable_pi_iff.2 hY))
  have hm {B : Set S} (hB : MeasurableSet B) :
      Measurable fun ω ↦ (∑ i ∈ Finset.range (K ω), Measure.dirac (Y i ω)) B := by
    simp only [h1 hB]
    exact measurable_from_nat.comp (h2 hB)
  refine ⟨hm, fun {B} hB _ ↦ ?_, fun {B} _ htop ↦ absurd htop (measure_ne_top _ B),
    fun {D} hD ↦ ?_⟩
  · have h3 : (P.map fun ω ↦ marksIn Y B (K ω) ω)
        = poissonMeasure ((P (Y 0 ⁻¹' B)).toNNReal * Λ) :=
      (thinned_streams_of_iid_marks hB hK hY hind hid hKY).1
    simp only [h1 hB]
    change P.map ((fun n : ℕ ↦ (n : ℝ≥0∞)) ∘ fun ω ↦ marksIn Y B (K ω) ω) = _
    rw [← Measure.map_map (by fun_prop) (h2 hB), h3, poissonMeasureENN]
    congr 2
    rw [smul_apply, Measure.map_apply (hY 0) hB]
    simp [mul_comm, ENNReal.smul_def]
  · -- the counts of sets disjoint from `D` are sums of a function of the point that is zero on `D`
    let T := {C : Set S // Disjoint C D ∧ MeasurableSet C}
    let N (ω : Ω) : Measure S := ∑ i ∈ Finset.range (K ω), Measure.dirac (Y i ω)
    have h3 : IndepFun (fun ω (C : T) ↦ N ω C) (fun ω ↦ N ω D) P := by
      refine IndepFun.process_indepFun (fun C ↦ hm C.2.2) (hm hD) fun J ↦ ?_
      have h4 := indepFun_sum_range_poisson
        (g := fun y (C : J) ↦ (C.1.1 : Set S).indicator (1 : S → ℝ) y)
        (h := D.indicator (1 : S → ℝ))
        (measurable_pi_iff.2 fun C ↦ measurable_one.indicator C.1.2.2)
        (measurable_one.indicator hD) (fun y ↦ ?_) hK hY hind hid hKY
      · have h5 {B : Set S} (hB : MeasurableSet B) (ω : Ω) :
            N ω B = ENNReal.ofReal (∑ i ∈ Finset.range (K ω), B.indicator 1 (Y i ω)) := by
          rw [show N ω B = _ from h1 hB ω]
          simp [marksIn, indicator_apply]
        have h6 := h4.comp (φ := fun x (C : J) ↦ ENNReal.ofReal (x C)) (ψ := ENNReal.ofReal)
          (by fun_prop) (by fun_prop)
        convert h6 using 1
        · ext ω C
          simp [h5 C.1.2.2]
        · ext ω
          simp [h5 hD]
      · by_cases hy : y ∈ D
        · exact .inl (funext fun C ↦ indicator_of_notMem (disjoint_right.1 C.1.2.1 hy) _)
        · exact .inr (indicator_of_notMem hy _)
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi] at h3
    rw [iSup_subtype']
    exact h3

universe u

/-- **A Poisson random measure of finite intensity exists.** -/
private lemma exists_isPoissonRandomMeasure_of_isFiniteMeasure {S : Type u} [MeasurableSpace S]
    (m : Measure S) [IsFiniteMeasure m] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure S), IsPoissonRandomMeasure N m P := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨PUnit, inferInstance, .dirac .unit, inferInstance, fun _ ↦ 0, ?_⟩
    refine ⟨fun _ ↦ by fun_prop, fun _ _ ↦ ?_, fun _ h ↦ by simp at h, fun _ ↦ ?_⟩
    · simp [poissonMeasureENN, poissonMeasure_zero,
        Measure.map_dirac' (f := fun n : ℕ ↦ (n : ℝ≥0∞)) (by fun_prop)]
    · simp only [FunLike.coe_zero, Pi.zero_apply, MeasurableSpace.comap_const]
      exact indep_bot_right _
  have : NeZero m := ⟨hm⟩
  set ρ : Measure S := (m univ)⁻¹ • m
  let Q : Measure (ℕ × (ℕ → S)) :=
    (poissonMeasure (m univ).toNNReal).prod (Measure.infinitePi fun _ ↦ ρ)
  have hK : HasLaw Prod.fst (poissonMeasure (m univ).toNNReal) Q := measurePreserving_fst.hasLaw
  have hY : HasLaw Prod.snd (Measure.infinitePi fun _ : ℕ ↦ ρ) Q := measurePreserving_snd.hasLaw
  have hYi (i : ℕ) : HasLaw (fun ω : ℕ × (ℕ → S) ↦ ω.2 i) ρ Q :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) i).hasLaw.comp hY
  have hYm (i : ℕ) : Measurable fun ω : ℕ × (ℕ → S) ↦ ω.2 i := by fun_prop
  have h := isPoissonRandomMeasure_sum_dirac measurable_fst hK hYm
    ((iIndepFun_iff_map_fun_eq_infinitePi_map hYm).2
      (hY.map_eq.trans (congrArg _ (funext fun i ↦ (hYi i).map_eq.symm))))
    (fun i ↦ (hYi i).identDistrib (hYi 0)) (indepFun_prod measurable_id measurable_id)
  suffices h1 : (m univ).toNNReal • Q.map (fun ω ↦ ω.2 0) = m from
    ⟨ℕ × (ℕ → S), inferInstance, Q, inferInstance, _, h1 ▸ h⟩
  rw [(hYi 0).map_eq, ENNReal.smul_def, ENNReal.coe_toNNReal (measure_ne_top _ _), smul_smul,
    ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _), one_smul]

/-- **Poisson random measures exist**: for every σ-finite measure `m` on a measurable space there is
a Poisson random measure of intensity `m`. The same is true for a countable sum of finite
measures. -/
theorem exists_isPoissonRandomMeasure {S : Type u} [MeasurableSpace S] (m : Measure S)
    [SFinite m] : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (N : Ω → Measure S), IsPoissonRandomMeasure N m P := by
  choose Ω mΩ P hP N hN using fun n ↦
    exists_isPoissonRandomMeasure_of_isFiniteMeasure (sfiniteSeq m n)
  have h := IsPoissonRandomMeasure.sum
    (fun n ↦ (hN n).comp_measurePreserving (measurePreserving_eval_infinitePi P n))
    (iIndepFun_infinitePi fun n ↦ (hN n).measurable)
  rw [sum_sfiniteSeq] at h
  exact ⟨∀ n, Ω n, inferInstance, Measure.infinitePi P, inferInstance, _, h⟩

/-- **A Poisson random measure of jumps exists** for every σ-finite mark intensity `ν`: there are a
probability space and on it a Poisson random measure on `[0, ∞) × E` of intensity `dt ν(dx)`. -/
theorem exists_poissonRandomMeasure {E : Type u} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (PoissonRandomMeasure P ν) := by
  obtain ⟨Ω, mΩ, P, hP, N, hN⟩ := exists_isPoissonRandomMeasure (referenceIntensity ν)
  exact ⟨Ω, mΩ, P, hP, ⟨⟨N, hN⟩⟩⟩

end MathFinLib
