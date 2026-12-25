/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Jumps.CompoundPoissonLaw
public import MathFinLib.Probability.Jumps.PoissonArrivals

/-!
# A Poisson process with independent marks

A Poisson process `N` comes with independent marks `Y 0, Y 1, …` of one law, independent of `N`: the
`i`-th event has the mark `Y i`. This file has the two facts from which the splitting of `N` by
the marks follows (`Probability/Jumps/PoissonThinning`).

* **One date.** Let `g k` be functions of the mark such that for each mark at most one `g k` is not
  zero. Then the sums `∑_{i < N} g k (Y i)` over a Poisson number of marks are independent
  (`iIndepFun_sum_range_poisson`). The characteristic function of such a sum at `L` is
  `exp (Λ 𝔼[e^{iL(g(Y))} − 1])` (`charFunDual_sum_range_poisson`), and `e^{i∑ₖ xₖ} − 1` is the sum
  of the `e^{ixₖ} − 1` if at most one `xₖ` is not zero.
* **All dates.** The past at time `s` consists of the path of `N` up to `s` and the first `N s`
  marks (`IsPoissonProcess.markFiltration`). The number of events in `(s, t]` with the marks after
  the first `N s` is independent of it, and has the law of a Poisson count with new independent
  marks (`IsPoissonProcess.hasLaw_indep_marks_restart`), although the index `N s` from which one
  reads the marks is random.

The step from dates to processes is `iIndep_iSup_of_increments`
(`Probability/Dependence/IndepPast`): if the increments of several processes over each period are
independent of each other, and together independent of the past, then the processes are independent.

## Main definitions

* `IsPoissonProcess.markFiltration`: what the path of the count up to `s` and the first `N s` marks
  tell.

## Main results

* `charFunDual_sum_range_poisson`, `iIndepFun_sum_range_poisson`, `indepFun_sum_range_poisson`: the
  sums over a Poisson number of marks.
* `IsPoissonProcess.hasLaw_indep_marks_restart`, `IsPoissonProcess.iIndepFun_marks_restart`: the
  marks after the first `N s` are new.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Theorem 5.8
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 3.3.10

## Tags

marked Poisson process, independent marks, Poisson splitting, independent increments,
characteristic function, MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

/-! ### Sums over a Poisson number of marks -/

section OneDate

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}
  {N : Ω → ℕ} {Y : ℕ → Ω → α} {Λ : ℝ≥0}

/-- The sum of a function of the first `n` marks is measurable in `n` and the marks together. -/
lemma measurable_sum_range_marks {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {g : α → E} (hg : Measurable g) :
    Measurable fun p : ℕ × (ℕ → α) ↦ ∑ i ∈ Finset.range p.1, g (p.2 i) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  change Measurable fun y : ℕ → α ↦ ∑ i ∈ Finset.range n, g (y i)
  exact Finset.measurable_fun_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)

/-- **The characteristic function of a sum over a Poisson number of marks.** Let `N` have the
Poisson law of parameter `Λ`, and let the marks `Y 0, Y 1, …` be independent with one law and
independent of `N`. Then `∑_{i < N} g (Y i)`, with values in a Banach space, has the characteristic
function `exp (Λ 𝔼[e^{iL(g(Y 0))} − 1])` at the functional `L`. -/
theorem charFunDual_sum_range_poisson {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {g : α → E} (hg : Measurable g)
    (hN : HasLaw N (poissonMeasure Λ) μ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hNY : IndepFun N (fun ω i ↦ Y i ω) μ)
    (L : StrongDual ℝ E) :
    charFunDual (μ.map fun ω ↦ ∑ i ∈ Finset.range (N ω), g (Y i ω)) L
      = Complex.exp (Λ * ∫ ω, (Complex.exp (L (g (Y 0 ω)) * Complex.I) - 1) ∂μ) := by
  have := hind.isProbabilityMeasure
  have hYm : Measurable fun ω i ↦ Y i ω := measurable_pi_iff.2 hY
  have hLg : Measurable (L ∘ g) := L.continuous.measurable.comp hg
  have hS : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range (N ω), g (Y i ω)) μ :=
    (measurable_sum_range_marks hg).comp_aemeasurable (hN.aemeasurable.prodMk hYm.aemeasurable)
  have h1 : IsCompoundPoisson μ Λ N fun i ↦ (L ∘ g) ∘ Y i :=
    ⟨hN, hind.comp _ fun _ ↦ hLg, fun i ↦ (hid i).comp hLg,
      hNY.comp (φ := id) (ψ := fun (y : ℕ → α) i ↦ (L ∘ g) (y i)) measurable_id
        (measurable_pi_iff.2 fun i ↦ hLg.comp (measurable_pi_apply i))⟩
  have h2 : (fun ω ↦ L (∑ i ∈ Finset.range (N ω), g (Y i ω)))
      = compoundSum N fun i ↦ (L ∘ g) ∘ Y i := by
    ext ω
    simp [compoundSum]
  have h3 : Integrable (fun ω ↦ Complex.exp (L (g (Y 0 ω)) * Complex.I)) μ :=
    .of_bound (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (hLg.comp (hY 0))).mul_const _)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable
    L.continuous.measurable.aemeasurable hS, Function.comp_def, h2, h1.hasLaw_compoundSum.map_eq]
  have : IsProbabilityMeasure (μ.map ((L ∘ g) ∘ Y 0)) := inferInstance
  rw [charFun_compoundPoissonMeasure, integral_sub h3 (integrable_const _), charFun_apply_real,
    integral_map (hLg.comp (hY 0)).aemeasurable (by fun_prop)]
  simp

/-- **Sums over a Poisson number of marks with disjoint supports are independent.** Let `N` have a
Poisson law, let the marks `Y 0, Y 1, …` be independent with one law and independent of `N`, and let
`g k` be measurable functions of the mark with values in Banach spaces, such that for each mark at
most one `g k` is not zero. Then the sums `∑_{i < N} g k (Y i)` are independent. -/
theorem iIndepFun_sum_range_poisson {κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, NormedSpace ℝ (E k)] [∀ k, CompleteSpace (E k)] [∀ k, MeasurableSpace (E k)]
    [∀ k, BorelSpace (E k)] [∀ k, SecondCountableTopology (E k)] {g : ∀ k, α → E k}
    (hg : ∀ k, Measurable (g k)) (hdisj : ∀ y k l, g k y ≠ 0 → g l y ≠ 0 → k = l)
    (hN : HasLaw N (poissonMeasure Λ) μ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hNY : IndepFun N (fun ω i ↦ Y i ω) μ) :
    iIndepFun (fun k ω ↦ ∑ i ∈ Finset.range (N ω), g k (Y i ω)) μ := by
  classical
  have := hind.isProbabilityMeasure
  refine iIndepFun_iff_finset.2 fun S ↦ ?_
  have hS (k : S) : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range (N ω), g k (Y i ω)) μ :=
    (measurable_sum_range_marks (hg k)).comp_aemeasurable
      (hN.aemeasurable.prodMk (measurable_pi_iff.2 hY).aemeasurable)
  refine (iIndepFun_iff_charFunDual_pi hS).2 fun L ↦ ?_
  -- all sums together are a sum over the marks in the product space
  have hG : Measurable fun y ↦ (fun k : S ↦ g k y) := measurable_pi_iff.2 fun k ↦ hg k
  have h1 : (fun ω ↦ (fun k : S ↦ ∑ i ∈ Finset.range (N ω), g k (Y i ω)))
      = fun ω ↦ ∑ i ∈ Finset.range (N ω), (fun k : S ↦ g k (Y i ω)) := by
    ext ω k
    simp
  have h2 (k : S) := charFunDual_sum_range_poisson (hg k) hN hY hind hid hNY
    (L.comp (.single ℝ (fun k : S ↦ E k) k))
  have hint (k : S) : Integrable (fun ω ↦
      Complex.exp ((L.comp (.single ℝ (fun k : S ↦ E k) k)) (g k (Y 0 ω)) * Complex.I) - 1) μ := by
    refine .sub (.of_bound (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((L.comp (.single ℝ (fun k : S ↦ E k) k)).continuous.measurable.comp
        ((hg k).comp (hY 0)))).mul_const _)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)) (integrable_const _)
  change charFunDual (μ.map fun ω ↦ (fun k : S ↦ ∑ i ∈ Finset.range (N ω), g k (Y i ω))) L
    = ∏ k : S, charFunDual (μ.map fun ω ↦ ∑ i ∈ Finset.range (N ω), g k (Y i ω)) _
  rw [h1, charFunDual_sum_range_poisson hG hN hY hind hid hNY L, Finset.prod_congr rfl
    fun k _ ↦ h2 k, ← Complex.exp_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun k _ ↦ hint k]
  congr 3
  ext ω
  -- at most one term is not zero
  have h3 : L (fun k : S ↦ g k (Y 0 ω))
      = ∑ k : S, (L.comp (.single ℝ (fun k : S ↦ E k) k)) (g k (Y 0 ω)) :=
    (ContinuousLinearMap.sum_comp_single ℝ _ L _).symm
  rw [h3]
  by_cases h4 : ∃ k : S, g k (Y 0 ω) ≠ 0
  · obtain ⟨k, hk⟩ := h4
    have h5 (l : S) (hl : l ≠ k) : g l (Y 0 ω) = 0 := by
      by_contra h
      exact hl (Subtype.ext (hdisj _ _ _ h hk))
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by rw [h5 l hl, map_zero]) (by simp),
      Finset.sum_eq_single k (fun l _ hl ↦ by rw [h5 l hl, map_zero]; simp) (by simp)]
  · push Not at h4
    simp [h4]

/-- **Two sums over a Poisson number of marks with disjoint supports are independent.** Let `N` have
a Poisson law, let the marks `Y 0, Y 1, …` be independent with one law and independent of `N`, and
let `g` and `h` be measurable functions of the mark with values in Banach spaces, such that for each
mark one of the two is zero. Then `∑_{i < N} g (Y i)` and `∑_{i < N} h (Y i)` are independent. -/
theorem indepFun_sum_range_poisson {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {g : α → E} {h : α → F} (hg : Measurable g) (hh : Measurable h)
    (hdisj : ∀ y, g y = 0 ∨ h y = 0) (hN : HasLaw N (poissonMeasure Λ) μ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hNY : IndepFun N (fun ω i ↦ Y i ω) μ) :
    IndepFun (fun ω ↦ ∑ i ∈ Finset.range (N ω), g (Y i ω))
      (fun ω ↦ ∑ i ∈ Finset.range (N ω), h (Y i ω)) μ := by
  have h1 := (iIndepFun_sum_range_poisson (κ := Bool) (E := fun _ ↦ E × F)
    (g := fun k y ↦ bif k then (g y, 0) else (0, h y))
    (fun k ↦ by cases k; exacts [measurable_const.prodMk hh, hg.prodMk measurable_const])
    (fun y k l hk hl ↦ ?_) hN hY hind hid hNY).indepFun (i := true) (j := false) (by simp)
  · convert h1.comp measurable_fst measurable_snd using 1 <;>
    · ext ω
      simp [Prod.fst_sum, Prod.snd_sum]
  · rcases hdisj y with h2 | h2 <;> cases k <;> cases l <;> simp_all

end OneDate

/-! ### The past of a marked Poisson process -/

section Past

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}
  {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → α} {r : ℝ≥0}

namespace IsPoissonProcess

/-- What the path of the count up to time `s` and the first `n` marks tell. -/
@[instance_reducible]
noncomputable def pastWithMarks (hN : IsPoissonProcess N r μ) (Y : ℕ → Ω → α) (s : ℝ≥0) (n : ℕ) :
    MeasurableSpace Ω :=
  hN.filtration s ⊔ ⨆ i ∈ Iio n, MeasurableSpace.comap (Y i) inferInstance

lemma filtration_le_pastWithMarks (hN : IsPoissonProcess N r μ) (s : ℝ≥0) (n : ℕ) :
    hN.filtration s ≤ hN.pastWithMarks Y s n :=
  le_sup_left

lemma pastWithMarks_mono (hN : IsPoissonProcess N r μ) {s t : ℝ≥0} (hst : s ≤ t) {m n : ℕ}
    (hmn : m ≤ n) : hN.pastWithMarks Y s m ≤ hN.pastWithMarks Y t n :=
  sup_le_sup (hN.filtration.mono hst) (biSup_mono fun _ hi ↦ lt_of_lt_of_le hi hmn)

lemma measurable_pastWithMarks (hN : IsPoissonProcess N r μ) {s : ℝ≥0} {i n : ℕ} (hi : i < n) :
    Measurable[hN.pastWithMarks Y s n] (Y i) :=
  (comap_measurable (Y i)).mono ((le_iSup₂ (f := fun i (_ : i ∈ Iio n) ↦
    MeasurableSpace.comap (Y i) inferInstance) i hi).trans le_sup_right) le_rfl

/-- **The past of a marked Poisson process**: the path of the count up to `s` and the first `N s`
marks. An event is in the past if on each event `{N s = n}` it is known from the path up to `s` and
the first `n` marks. -/
noncomputable def markFiltration (hN : IsPoissonProcess N r μ) (hY : ∀ i, Measurable (Y i)) :
    Filtration ℝ≥0 mΩ where
  seq s :=
    { MeasurableSet' A := ∀ n, MeasurableSet[hN.pastWithMarks Y s n] (A ∩ N s ⁻¹' {n})
      measurableSet_empty n := by simp
      measurableSet_compl A hA n := by
        have h1 : MeasurableSet[hN.pastWithMarks Y s n] (N s ⁻¹' {n}) :=
          hN.filtration_le_pastWithMarks s n _ (hN.measurableSet_count_eq le_rfl n)
        have h2 : Aᶜ ∩ N s ⁻¹' {n} = N s ⁻¹' {n} \ (A ∩ N s ⁻¹' {n}) := by
          ext ω
          simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
          tauto
        rw [h2]
        exact h1.diff (hA n)
      measurableSet_iUnion f hf n := by
        rw [iUnion_inter]
        exact .iUnion fun i ↦ hf i n }
  mono' s t hst A hA n := by
    have h1 : A ∩ N t ⁻¹' {n} = ⋃ m ∈ Iic n, (A ∩ N s ⁻¹' {m}) ∩ N t ⁻¹' {n} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_Iic, exists_prop]
      refine ⟨fun ⟨h2, h3⟩ ↦ ⟨N s ω, h3 ▸ hN.mono ω hst, ⟨h2, rfl⟩, h3⟩, ?_⟩
      rintro ⟨m, -, ⟨h2, -⟩, h3⟩
      exact ⟨h2, h3⟩
    rw [h1]
    refine .biUnion (to_countable _) fun m hm ↦ (hN.pastWithMarks_mono hst hm _ (hA m)).inter ?_
    exact hN.filtration_le_pastWithMarks t n _ (hN.measurableSet_count_eq le_rfl n)
  le' s A hA := by
    have h1 : A = ⋃ n, A ∩ N s ⁻¹' {n} := by
      ext ω
      simp
    rw [h1]
    exact .iUnion fun n ↦ sup_le (hN.filtration.le s)
      (iSup₂_le fun i _ ↦ (hY i).comap_le) _ (hA n)

/-- A random variable is known at time `s` if on each event `{N s = n}` it is a function of the path
up to `s` and the first `n` marks. -/
lemma measurable_markFiltration (hN : IsPoissonProcess N r μ) (hY : ∀ i, Measurable (Y i))
    {β : Type*} [MeasurableSpace β] {s : ℝ≥0} {f : Ω → β} {g : ℕ → Ω → β}
    (hg : ∀ n, Measurable[hN.pastWithMarks Y s n] (g n)) (hf : ∀ ω, f ω = g (N s ω) ω) :
    Measurable[hN.markFiltration hY s] f := by
  intro B hB n
  have h1 : f ⁻¹' B ∩ N s ⁻¹' {n} = g n ⁻¹' B ∩ N s ⁻¹' {n} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hf]
    exact and_congr_left fun h ↦ by rw [h]
  rw [h1]
  exact (hg n hB).inter (hN.filtration_le_pastWithMarks s n _ (hN.measurableSet_count_eq le_rfl n))

/-- **The marks after the first `N s` are new.** Let `N` be a Poisson process of rate `r` and let
the marks `Y 0, Y 1, …` be independent with one law and independent of `N`. For `s ≤ t`, the number
of events in `(s, t]` with the marks `Y (N s), Y (N s + 1), …` is independent of the path of `N` up
to `s` and the first `N s` marks. It has the law of a Poisson count of parameter `r (t − s)` with
independent marks of the same law. -/
theorem hasLaw_indep_marks_restart (hN : IsPoissonProcess N r μ) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ Y i ω) μ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ (N t ω - N s ω, fun i ↦ Y (N s ω + i) ω))
        ((poissonMeasure (r * (t - s))).prod (Measure.infinitePi fun _ : ℕ ↦ μ.map (Y 0))) μ ∧
      Indep (MeasurableSpace.comap (fun ω ↦ (N t ω - N s ω, fun i ↦ Y (N s ω + i) ω))
        inferInstance) (hN.markFiltration hY s) μ := by
  have := hind.isProbabilityMeasure
  have hinc : Measurable fun ω ↦ N t ω - N s ω := (hN.measurable t).sub (hN.measurable s)
  refine hasLaw_and_indep_of_random_index ((hN.markFiltration hY).le s) (K := N s)
    (Y := fun n ω ↦ (N t ω - N s ω, fun i ↦ Y (n + i) ω)) (ℋ := hN.pastWithMarks Y s) ?_
    (fun n A hA ↦ hA n) (fun n ↦ hinc.prodMk (measurable_pi_iff.2 fun i ↦ hY (n + i)))
    (fun n ↦ ?_) fun n ↦ ?_
  · exact hN.measurable_markFiltration hY (g := fun _ ↦ N s)
      (fun n ↦ (hN.measurable_filtration le_rfl).mono le_sup_left le_rfl) fun _ ↦ rfl
  · have h1 : HasLaw (fun ω i ↦ Y (n + i) ω) (Measure.infinitePi fun _ : ℕ ↦ μ.map (Y 0)) μ := by
      refine ⟨(measurable_pi_iff.2 fun i ↦ hY (n + i)).aemeasurable, ?_⟩
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ hY (n + i)).1
        (hind.precomp (add_right_injective n))]
      exact congrArg _ (funext fun i ↦ (hid (n + i)).map_eq)
    exact (hNY.comp (φ := fun f : ℝ≥0 → ℕ ↦ f t - f s) (ψ := fun (f : ℕ → α) i ↦ f (n + i))
      (by fun_prop) (by fun_prop)).hasLaw_prod ⟨hinc.aemeasurable, hN.map_increment hst⟩ h1
  · -- the count and the marks each have a future independent of their past
    set aN := MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance
    set aY := ⨆ i ∈ Ici n, MeasurableSpace.comap (Y i) inferInstance
    have hYn := indep_iSup_of_disjoint (fun i ↦ (hY i).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).1 hind) (S := Ici n) (T := Iio n)
      (disjoint_left.2 fun i (hi : n ≤ i) hi' ↦ hi.not_gt hi')
    have hYp (i : ℕ) : MeasurableSpace.comap (Y i) inferInstance
        ≤ MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance :=
      ((measurable_pi_apply i).comp (comap_measurable fun ω i ↦ Y i ω)).comap_le
    have hNp (u : ℝ≥0) :
        Measurable[MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance] (N u) :=
      (measurable_pi_apply u).comp (comap_measurable fun ω t ↦ N t ω)
    have h1 : Indep (aN ⊔ aY) (hN.pastWithMarks Y s n) μ := by
      refine indep_sup_sup_of_indep hinc.comap_le (iSup₂_le fun i _ ↦ (hY i).comap_le)
        (hN.filtration.le s) (iSup₂_le fun i _ ↦ (hY i).comap_le) (hN.indep_increment hst) hYn ?_
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hNY (sup_le
        (iSup₂_le fun i _ ↦ hYp i) (iSup₂_le fun i _ ↦ hYp i))) (sup_le
        ((hNp t).sub (hNp s)).comap_le (iSup₂_le fun u _ ↦
          ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hNp u)).comap_le))
    refine indep_of_indep_of_le_left h1 (Measurable.comap_le ?_)
    refine ((comap_measurable _).mono le_sup_left le_rfl).prodMk (@Measurable.of_eval _ _ _
      (aN ⊔ aY) _ _ fun i ↦ (comap_measurable (Y (n + i))).mono ?_ le_rfl)
    exact (le_iSup₂ (f := fun i (_ : i ∈ Ici n) ↦ MeasurableSpace.comap (Y i) inferInstance)
      (n + i) (Nat.le_add_right n i)).trans le_sup_right

/-- **After a fixed time the marks are independent marks again**: for a Poisson process `N` and
independent marks `Y 0, Y 1, …` of one law which are independent of `N`, the marks
`Y (N s), Y (N s + 1), …` are independent, have the same law, and are independent of the number of
events in `(s, t]`. -/
theorem iIndepFun_marks_restart (hN : IsPoissonProcess N r μ) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ Y i ω) μ) {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun i ω ↦ Y (N s ω + i) ω) μ ∧
      (∀ i, HasLaw (fun ω ↦ Y (N s ω + i) ω) (μ.map (Y 0)) μ) ∧
      IndepFun (fun ω ↦ N t ω - N s ω) (fun ω i ↦ Y (N s ω + i) ω) μ := by
  have := hind.isProbabilityMeasure
  have h := (hN.hasLaw_indep_marks_restart hY hind hid hNY hst).1
  have h1 : HasLaw (fun ω i ↦ Y (N s ω + i) ω) (Measure.infinitePi fun _ : ℕ ↦ μ.map (Y 0)) μ :=
    measurePreserving_snd.hasLaw.comp h
  have h2 (i : ℕ) : HasLaw (fun ω ↦ Y (N s ω + i) ω) (μ.map (Y 0)) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ.map (Y 0)) i).hasLaw.comp h1
  have hm (i : ℕ) : Measurable fun ω ↦ Y (N s ω + i) ω :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ Y (p.1 + i) p.2)
      fun n ↦ hY (n + i)).comp ((hN.measurable s).prodMk measurable_id)
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hm).2 ?_, h2,
    (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.hasLaw.comp h) h1).2 h⟩
  exact h1.map_eq.trans (congrArg _ (funext fun i ↦ (h2 i).map_eq.symm))

end IsPoissonProcess

end Past

end MathFinLib
