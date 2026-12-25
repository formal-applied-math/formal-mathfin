/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.CompactConvergence
import MathFinLib.Probability.Brownian.PathFiltration

/-!
# Convergence in law of continuous processes

A process with continuous paths in a separable normed space `E` is a random variable in
`C(ℝ≥0, E)`, with the topology of uniform convergence on compact time intervals. This file gives
criteria for convergence in distribution in that space, for processes `X n` on probability spaces
which may change with `n`, and the linear interpolation of a random walk as such a process.

The criterion `tendstoInDistribution_continuousMap_iff` asks for convergence of the laws of the
values at finitely many times and for a bound on the oscillation of the paths which is uniform for
large `n`. It is proved without compactness of sets of measures: the path is interpolated between
finitely many times, for the interpolated paths the convergence follows from that of the values, and
the bound on the oscillation controls the error (`tendstoInDistribution_of_approx`). For processes
with independent increments the second condition is checked on blocks
(`tendstoInDistribution_continuousMap_of_blocks`).

## Main definitions

* `interpolatedWalk r x`: the path which does the steps `x 0, x 1, …` at the rate of `r` steps per
  unit of time, linear between the steps.
* `stepWeight s j`: the part of step `j` which is done at time `s`, at the rate `1`.
* `gridPath m z`: the path which is linear between the values `z i` at the times `i / m`.
* `oscillationSet E T δ ε`: the paths which vary by at least `ε` between two times of `[0, T]` at
  distance at most `δ`.

## Main results

* `tendstoInDistribution_of_approx`: the approximation theorem for convergence in distribution.
* `tendstoInDistribution_add_const_of_tendsto`: addition of convergent constants.
* `tendstoInDistribution_iff_forall_inner`, `tendstoInDistribution_pi_iff_forall_sum`: the
  Cramér–Wold device for random vectors on changing probability spaces, with inner products and in
  coordinates.
* `aemeasurable_continuousMap_iff`: a random continuous function is measurable up to a null set if
  and only if its values are.
* `exists_le_interpolatedWalk_iff`: the interpolated walk reaches a level if and only if a partial
  sum does.
* `tendsto_measure_exists_ge`: convergence of the probability to reach a level.
* `tendstoInDistribution_continuousMap_iff`: the criterion.
* `tendstoInDistribution_continuousMap_of_blocks`: the sufficient condition on blocks.

## References

* [P. Billingsley, *Convergence of Probability Measures*][Billingsley1999]

## Tags

convergence in distribution, weak convergence, path space, modulus of continuity, random walk,
Cramér–Wold device, MSC 60B10, MSC 60F05, MSC 60F17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Uniformity

namespace MathFinLib

/-! ### The approximation theorem -/

/-- **The approximation theorem for convergence in distribution.** Let `X i` be random variables in
a uniform space `E` whose uniformity is countably generated, for example a metric space. Suppose
that there are approximations `Y j i` with the following properties: for each `j`, `Y j i` converges
to `W j` in distribution along `i`; `W j` converges to `Z` in distribution along `j`; and for each
entourage `V` and each `η > 0` there are arbitrarily large `j` such that eventually in `i` the pair
`(Y j i, X i)` is outside `V` with probability at most `η`. Then `X i` converges to `Z` in
distribution. All the variables may live on different probability spaces.

Mathlib's `tendstoInDistribution_of_tendstoInMeasure_sub` is the case of one approximation, on the
same probability space as `X`, in a seminormed group. -/
theorem tendstoInDistribution_of_approx {E ι κ : Type*} [UniformSpace E]
    [(𝓤 E).IsCountablyGenerated] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    [l.IsCountablyGenerated] {k : Filter κ} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Ω'' : κ → Type*}
    {mΩ'' : ∀ j, MeasurableSpace (Ω'' j)} {P'' : ∀ j, Measure (Ω'' j)}
    [∀ j, IsProbabilityMeasure (P'' j)] {X : ∀ i, Ω i → E} {Y : κ → ∀ i, Ω i → E}
    {W : ∀ j, Ω'' j → E} {Z : Ω' → E} (hX : ∀ i, AEMeasurable (X i) (P i))
    (hY : ∀ j, TendstoInDistribution (Y j) l (W j) P (P'' j))
    (hW : TendstoInDistribution W k Z P'' P')
    (h : ∀ V ∈ 𝓤 E, ∀ η > 0, ∃ᶠ j in k, ∀ᶠ i in l, P i {ω | (Y j i ω, X i ω) ∉ V} ≤ η) :
    TendstoInDistribution X l Z P P' := by
  let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
  have hZ := hW.aemeasurable_limit
  refine ⟨hX, hZ, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F ⟨C, hC⟩ ⟨L, hL⟩
  have hF : Continuous F := hL.continuous
  let G : BoundedContinuousFunction E ℝ := .mkOfBound ⟨F, hF⟩ C hC
  have hWt := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hW.forall_aemeasurable hZ).1 hW G
  suffices Tendsto (fun i ↦ ∫ ω, F (X i ω) ∂P i) l (𝓝 (∫ ω, F (Z ω) ∂P')) by
    simpa only [ProbabilityMeasure.coe_mk, integral_map (hX _) hF.aestronglyMeasurable,
      integral_map hZ hF.aestronglyMeasurable] using this
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by positivity
  set V : Set (E × E) := {p | dist (F p.1) (F p.2) < ε / 4} with hV
  have hVu : V ∈ 𝓤 E := hL.uniformContinuous (Metric.dist_mem_uniformity hε4)
  obtain ⟨η, hη, hηC⟩ : ∃ η : ℝ≥0, 0 < η ∧ |C| * η ≤ ε / 4 := by
    refine ⟨Real.toNNReal (ε / 4 / (|C| + 1)), Real.toNNReal_pos.2 (by positivity), ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  obtain ⟨j, hj1, hj2⟩ := ((h V hVu η (by exact_mod_cast hη)).and_eventually
    (Metric.tendsto_nhds.1 hWt (ε / 4) hε4)).exists
  have hYm := (hY j).forall_aemeasurable
  have hYt := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hYm
    (hY j).aemeasurable_limit).1 (hY j) G
  filter_upwards [hj1, Metric.tendsto_nhds.1 hYt (ε / 4) hε4] with i hi1 hi2
  have h1 : dist (∫ ω, F (X i ω) ∂P i) (∫ ω, F (Y j i ω) ∂P i) ≤ ε / 4 + ε / 4 := by
    have hb {T : Ω i → E} (hT : AEMeasurable T (P i)) : Integrable (fun ω ↦ F (T ω)) (P i) :=
      (G.integrable ((P i).map T)).comp_aemeasurable hT
    have hs : NullMeasurableSet {ω | ε / 4 ≤ dist (F (Y j i ω)) (F (X i ω))} (P i) :=
      nullMeasurableSet_le aemeasurable_const
        ((hF.measurable.comp_aemeasurable (hYm i)).dist (hF.measurable.comp_aemeasurable (hX i)))
    rw [dist_eq_norm, ← integral_sub (hb (hX i)) (hb (hYm i))]
    calc _ ≤ ∫ ω, (ε / 4 + {ω | ε / 4 ≤ dist (F (Y j i ω)) (F (X i ω))}.indicator
            (fun _ ↦ |C|) ω) ∂P i := by
          refine norm_integral_le_of_norm_le ((integrable_const _).add
            ((integrable_const _).indicator₀ hs)) (.of_forall fun ω ↦ ?_)
          rw [← dist_eq_norm, dist_comm]
          rcases lt_or_ge (dist (F (Y j i ω)) (F (X i ω))) (ε / 4) with h2 | h2
          · exact h2.le.trans (le_add_of_nonneg_right
              (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg C) _))
          · rw [Set.indicator_of_mem (by simpa using h2)]
            exact ((hC _ _).trans (le_abs_self C)).trans (le_add_of_nonneg_left hε4.le)
      _ = ε / 4 + |C| * (P i).real {ω | ε / 4 ≤ dist (F (Y j i ω)) (F (X i ω))} := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator₀ hs),
            integral_indicator₀ hs]
          simp [mul_comm]
      _ ≤ ε / 4 + ε / 4 := by
          refine add_le_add le_rfl (le_trans ?_ hηC)
          gcongr
          refine ENNReal.toReal_le_of_le_ofReal η.2 ((measure_mono fun ω hω ↦ ?_).trans
            (hi1.trans_eq (ENNReal.ofReal_coe_nnreal).symm))
          simpa [hV] using hω
  have h2 : dist (∫ ω, F (Y j i ω) ∂P i) (∫ ω, F (W j ω) ∂P'' j) < ε / 4 := hi2
  have h3 : dist (∫ ω, F (W j ω) ∂P'' j) (∫ ω, F (Z ω) ∂P') < ε / 4 := hj2
  linarith [dist_triangle (∫ ω, F (X i ω) ∂P i) (∫ ω, F (Y j i ω) ∂P i) (∫ ω, F (Z ω) ∂P'),
    dist_triangle (∫ ω, F (Y j i ω) ∂P i) (∫ ω, F (W j ω) ∂P'' j) (∫ ω, F (Z ω) ∂P')]

/-- **Addition of convergent constants.** If `X i` converges to `Z` in distribution and the
constants `c i` converge to `a`, then `X i + c i` converges to `Z + a` in distribution. The
variables `X i` may live on different probability spaces; on one space this is Mathlib's
`TendstoInDistribution.add_of_tendstoInMeasure_const`. -/
theorem tendstoInDistribution_add_const_of_tendsto {E ι : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [FirstCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ∀ i, Ω i → E}
    {Z : Ω' → E} (h : TendstoInDistribution X l Z P P') {c : ι → E} {a : E}
    (hc : Tendsto c l (𝓝 a)) :
    TendstoInDistribution (fun i ω ↦ X i ω + c i) l (fun ω ↦ Z ω + a) P P' := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  have := isUniformAddGroup_of_addCommGroup (G := E)
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine tendstoInDistribution_of_approx (k := (⊤ : Filter Unit)) (Y := fun _ i ω ↦ X i ω + a)
    (W := fun _ ω ↦ Z ω + a) (P'' := fun _ ↦ P')
    (fun i ↦ (continuous_add_const (c i)).measurable.comp_aemeasurable (h.forall_aemeasurable i))
    (fun _ ↦ h.continuous_comp (continuous_add_const a))
    (tendstoInDistribution_of_ae_tendsto
      (fun _ ↦ (continuous_add_const a).measurable.comp_aemeasurable h.aemeasurable_limit)
      ((continuous_add_const a).measurable.comp_aemeasurable h.aemeasurable_limit)
      (.of_forall fun _ ↦ tendsto_const_nhds)) fun V hV η _ ↦ ?_
  rw [uniformity_eq_comap_nhds_zero E] at hV
  obtain ⟨U, hU, hUV⟩ := hV
  have h1 : Tendsto (fun i ↦ c i - a) l (𝓝 0) := by simpa using hc.sub_const a
  refine Eventually.frequently (.of_forall fun _ ↦ ?_)
  filter_upwards [h1 hU] with i hi
  have h2 : {ω | (X i ω + a, X i ω + c i) ∉ V} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hω (hUV ?_)
    simpa using hi
  rw [h2, measure_empty]
  exact zero_le

/-! ### The Cramér–Wold device for rows -/

/-- **The Cramér–Wold device on changing probability spaces.** Random vectors in a
finite-dimensional inner product space converge in distribution if and only if their inner products
with each fixed vector do. In Mathlib's `tendstoInDistribution_iff_tendstoInDistribution_inner` all
`X n` live on one probability space; here the space may change with `n`, as it does for the rows of
a triangular array. -/
theorem tendstoInDistribution_iff_forall_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ n, Ω n → E} {Z : Ω' → E} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔ ∀ t : E,
      TendstoInDistribution (fun n ω ↦ inner ℝ (X n ω) t) atTop (fun ω ↦ inner ℝ (Z ω) t) P P' := by
  refine ⟨fun h t ↦ h.continuous_comp (continuous_id.inner continuous_const), fun h ↦ ?_⟩
  refine .of_tendsto_charFun hX hZ fun t ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one hZ]
  refine ((h t).tendsto_charFun 1).congr fun n ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one (hX n)]

/-- **The Cramér–Wold device in coordinates.** Random vectors with finitely many real components, on
probability spaces which may change with `n`, converge in distribution if and only if each linear
combination of the components does. -/
theorem tendstoInDistribution_pi_iff_forall_sum {ι : Type*} [Fintype ι] {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ι → ℝ} {Z : Ω' → ι → ℝ} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔ ∀ a : ι → ℝ,
      TendstoInDistribution (fun n ω ↦ ∑ i, a i * X n ω i) atTop (fun ω ↦ ∑ i, a i * Z ω i)
        P P' := by
  refine ⟨fun h a ↦ h.continuous_comp
    (g := fun x : ι → ℝ ↦ ∑ i, a i * x i) (by fun_prop), fun h ↦ ?_⟩
  have h1 : TendstoInDistribution (fun n ω ↦ WithLp.toLp 2 (X n ω)) atTop
      (fun ω ↦ WithLp.toLp 2 (Z ω)) P P' :=
    (tendstoInDistribution_iff_forall_inner (fun n ↦ by fun_prop) (by fun_prop)).2 fun t ↦ by
      simpa [PiLp.inner_apply] using h t.ofLp
  exact h1.continuous_comp (g := WithLp.ofLp) (by fun_prop)

/-! ### Measurability of random paths -/

/-- **Measurability of random paths.** Let `X` be a locally compact space with a countable base and
`E` a Polish space. A map into the space of continuous functions from `X` to `E` is measurable up to
a null set if and only if each of its values is. It is the almost-everywhere form of Mathlib's
`ContinuousMap.measurable_iff_eval`. -/
theorem aemeasurable_continuousMap_iff {X E α : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → C(X, E)} : AEMeasurable f μ ↔ ∀ x, AEMeasurable (fun a ↦ f a x) μ := by
  refine ⟨fun h x ↦ (continuous_eval_const x).measurable.comp_aemeasurable h, fun h ↦ ?_⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have := hDc.to_subtype
  have h1 : MeasurableEmbedding fun (w : C(X, E)) (x : D) ↦ w x := by
    refine Measurable.measurableEmbedding
      (measurable_pi_iff.2 fun x ↦ (continuous_eval_const (x : X)).measurable) fun w w' hw ↦ ?_
    exact DFunLike.coe_injective (w.continuous.ext_on hDd w'.continuous
      fun x hx ↦ congrFun hw ⟨x, hx⟩)
  exact h1.aemeasurable_comp_iff.1 (aemeasurable_pi_iff.2 fun x ↦ h x)

/-! ### Interpolated random walks -/

/-- The part of step `j` which is done at time `s` when the steps take unit time one after the
other: `0` until `j`, then `s - j`, and `1` from `j + 1` on. -/
noncomputable def stepWeight (s : ℝ≥0) (j : ℕ) : ℝ := (min (s - j) 1 : ℝ≥0)

theorem stepWeight_nonneg (s : ℝ≥0) (j : ℕ) : 0 ≤ stepWeight s j := NNReal.coe_nonneg _

theorem stepWeight_le_one (s : ℝ≥0) (j : ℕ) : stepWeight s j ≤ 1 := by
  exact_mod_cast min_le_right (s - (j : ℝ≥0)) 1

theorem stepWeight_mono (j : ℕ) : Monotone fun s ↦ stepWeight s j := fun _ _ h ↦
  NNReal.coe_le_coe.2 (min_le_min (tsub_le_tsub_right h _) le_rfl)

theorem stepWeight_eq_zero {s : ℝ≥0} {j : ℕ} (h : s ≤ j) : stepWeight s j = 0 := by
  simp [stepWeight, tsub_eq_zero_of_le h]

theorem stepWeight_eq_one {s : ℝ≥0} {j : ℕ} (h : j + 1 ≤ s) : stepWeight s j = 1 := by
  simp [stepWeight, min_eq_right (le_tsub_of_add_le_left h)]

@[fun_prop]
theorem continuous_stepWeight (j : ℕ) : Continuous fun s ↦ stepWeight s j := by
  unfold stepWeight
  fun_prop

/-- The part of the current step which is done. -/
theorem stepWeight_floor (s : ℝ≥0) : stepWeight s ⌊s⌋₊ = s - ⌊s⌋₊ := by
  have h1 : ((⌊s⌋₊ : ℕ) : ℝ≥0) ≤ s := Nat.floor_le zero_le
  have h2 : s - (⌊s⌋₊ : ℝ≥0) ≤ 1 := tsub_le_iff_left.2 (Nat.lt_floor_add_one s).le
  rw [stepWeight, min_eq_left h2, NNReal.coe_sub h1]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The position at time `s` as a sum of weighted steps, over any range which contains the steps
begun before `s`. -/
theorem sum_stepWeight_smul (x : ℕ → E) {s : ℝ≥0} {N : ℕ} (h : s ≤ N) :
    ∑ j ∈ Finset.range N, stepWeight s j • x j
      = ∑ j ∈ Finset.range ⌊s⌋₊, x j + ((s : ℝ) - ⌊s⌋₊) • x ⌊s⌋₊ := by
  have h1 {M : ℕ} (hM : N ≤ M) : ∑ j ∈ Finset.range N, stepWeight s j • x j
      = ∑ j ∈ Finset.range M, stepWeight s j • x j := by
    refine Finset.sum_subset (Finset.range_mono hM) fun j _ hj ↦ ?_
    rw [stepWeight_eq_zero (h.trans (by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hj))),
      zero_smul]
  have h2 : ⌊s⌋₊ ≤ N := Nat.floor_le_of_le h
  rw [h1 (Nat.le_succ N), ← stepWeight_floor, ← Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ h2)) fun j _ hj ↦ ?_, Finset.sum_range_succ]
  · congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [stepWeight_eq_one, one_smul]
    exact (by exact_mod_cast Finset.mem_range.1 hj : ((j : ℝ≥0) + 1) ≤ ⌊s⌋₊).trans
      (Nat.floor_le zero_le)
  · have h3 : ⌊s⌋₊ + 1 ≤ j := not_lt.1 (Finset.mem_range.not.1 hj)
    rw [stepWeight_eq_zero ((Nat.lt_floor_add_one s).le.trans (by exact_mod_cast h3)), zero_smul]

/-- **The interpolated walk.** The path which starts at zero and does the steps `x 0, x 1, …` one
after the other at the rate of `r` steps per unit of time, each at constant speed: at time `k / r`
it is at `x 0 + … + x (k - 1)`, and between these times it is linear. -/
noncomputable def interpolatedWalk (r : ℝ≥0) (x : ℕ → E) : C(ℝ≥0, E) where
  toFun t := ∑ j ∈ Finset.range ⌊r * t⌋₊, x j + ((r * t : ℝ) - ⌊r * t⌋₊) • x ⌊r * t⌋₊
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    have h1 : Continuous fun u : ℝ≥0 ↦
        ∑ j ∈ Finset.range (⌊r * t⌋₊ + 1), stepWeight (r * u) j • x j := by fun_prop
    refine h1.continuousAt.congr ?_
    have h2 : ∀ᶠ u in 𝓝 t, r * u < (⌊r * t⌋₊ + 1 : ℕ) :=
      (continuous_const_mul r).continuousAt.eventually_lt_const
        (by exact_mod_cast Nat.lt_floor_add_one (r * t))
    filter_upwards [h2] with u hu
    rw [sum_stepWeight_smul x hu.le]
    simp

/-- The interpolated walk as a sum of weighted steps, over any range which contains the steps begun
before time `t`. -/
theorem interpolatedWalk_apply_eq_sum (x : ℕ → E) {r t : ℝ≥0} {N : ℕ} (h : r * t ≤ N) :
    interpolatedWalk r x t = ∑ j ∈ Finset.range N, stepWeight (r * t) j • x j := by
  rw [sum_stepWeight_smul x h]
  simp [interpolatedWalk]

theorem interpolatedWalk_apply (r : ℝ≥0) (x : ℕ → E) (t : ℝ≥0) :
    interpolatedWalk r x t
      = ∑ j ∈ Finset.range ⌊r * t⌋₊, x j + ((r * t : ℝ) - ⌊r * t⌋₊) • x ⌊r * t⌋₊ := rfl

@[simp] theorem interpolatedWalk_zero (r : ℝ≥0) (x : ℕ → E) : interpolatedWalk r x 0 = 0 := by
  simp [interpolatedWalk_apply]

/-- At time `k / r` the walk has done exactly the first `k` steps. -/
theorem interpolatedWalk_natCast_div {r : ℝ≥0} (hr : r ≠ 0) (x : ℕ → E) (k : ℕ) :
    interpolatedWalk r x (k / r) = ∑ j ∈ Finset.range k, x j := by
  have h : r * (k / r) = k := mul_div_cancel₀ _ hr
  rw [interpolatedWalk_apply, ← NNReal.coe_mul, h]
  simp

theorem interpolatedWalk_add (r : ℝ≥0) (x y : ℕ → E) :
    interpolatedWalk r (fun k ↦ x k + y k) = interpolatedWalk r x + interpolatedWalk r y := by
  ext t
  simp only [ContinuousMap.add_apply, interpolatedWalk_apply, Finset.sum_add_distrib, smul_add]
  abel

/-- A linear image of the interpolated walk is the walk with the images of the steps. -/
theorem _root_.ContinuousLinearMap.map_interpolatedWalk {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) (r : ℝ≥0) (x : ℕ → E) (t : ℝ≥0) :
    L (interpolatedWalk r x t) = interpolatedWalk r (fun k ↦ L (x k)) t := by
  simp [interpolatedWalk_apply]

/-- The walk with equal steps `c` is a straight line. -/
theorem interpolatedWalk_const (r : ℝ≥0) (c : E) (t : ℝ≥0) :
    interpolatedWalk r (fun _ ↦ c) t = ((r : ℝ) * t) • c := by
  rw [interpolatedWalk_apply, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    ← add_smul]
  congr 1
  ring

/-- **The maximum of the interpolated walk is attained at a step.** The interpolated walk reaches
the level `a` up to the time `n / r` of the step `n` if and only if one of the first `n` partial
sums, the empty sum included, does. -/
theorem exists_le_interpolatedWalk_iff {r : ℝ≥0} (hr : r ≠ 0) (x : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    (∃ t ≤ n / r, a ≤ interpolatedWalk r x t) ↔ ∃ k ≤ n, a ≤ ∑ j ∈ Finset.range k, x j := by
  constructor
  · rintro ⟨t, ht, hat⟩
    have h1 : r * t ≤ n := (le_div_iff₀' (pos_iff_ne_zero.2 hr)).1 ht
    have h2 : ⌊r * t⌋₊ ≤ n := Nat.floor_le_of_le h1
    by_contra! h3
    have h4 := h3 _ h2
    refine hat.not_gt ?_
    rw [interpolatedWalk_apply, smul_eq_mul, ← NNReal.coe_mul]
    have h5 : (0 : ℝ) ≤ (r * t : ℝ≥0) - ⌊r * t⌋₊ :=
      sub_nonneg.2 (by exact_mod_cast Nat.floor_le (zero_le (a := r * t)))
    have h6 : ((r * t : ℝ≥0) : ℝ) - ⌊r * t⌋₊ ≤ 1 := by
      have : ((r * t : ℝ≥0) : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
      linarith
    rcases h5.eq_or_lt with h7 | h7
    · rwa [← h7, zero_mul, add_zero]
    · have h8 : ⌊r * t⌋₊ + 1 ≤ n := by
        have : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) < n :=
          (sub_pos.1 h7).trans_le (by exact_mod_cast h1)
        exact_mod_cast this
      have h9 := h3 _ h8
      rw [Finset.sum_range_succ] at h9
      nlinarith [mul_pos h7 (sub_pos.2 h9), mul_nonneg (sub_nonneg.2 h6) (sub_pos.2 h4).le]
  · rintro ⟨k, hk, hak⟩
    exact ⟨k / r, by gcongr, hak.trans_eq (interpolatedWalk_natCast_div hr x k).symm⟩

/-- The interpolated walk with random steps is a random path. -/
theorem aemeasurable_interpolatedWalk {Ω : Type*} [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {x : ℕ → Ω → E} (r : ℝ≥0)
    (hx : ∀ k, AEMeasurable (x k) P) : AEMeasurable (fun ω ↦ interpolatedWalk r (x · ω)) P := by
  refine aemeasurable_continuousMap_iff.2 fun t ↦ ?_
  simp_rw [interpolatedWalk_apply]
  fun_prop

/-! ### Interpolation on a grid -/

/-- The path which takes the value `z i` at the time `i / m` for `i ≤ m²`, is linear between these
times and constant after the time `m`. It is `z 0` plus the interpolated walk with the increments of
`z` as its steps; the finite sum over the grid shows that it is continuous in `z`. -/
noncomputable def gridPath (m : ℕ) (z : Fin (m * m + 1) → E) : C(ℝ≥0, E) where
  toFun t := z 0 + ∑ j : Fin (m * m), stepWeight (m * t) j • (z j.succ - z j.castSucc)
  continuous_toFun := by fun_prop

private theorem continuous_gridPath (m : ℕ) :
    Continuous (gridPath m : (Fin (m * m + 1) → E) → C(ℝ≥0, E)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [gridPath, ContinuousMap.coe_mk, Function.uncurry_def]
  fun_prop

/-- If a path varies by less than `ε` on time intervals of length `1 / m` before `T + 1`, then the
interpolation on the grid of mesh `1 / m` is at distance less than `ε` from the path up to `T`. -/
theorem dist_gridPath_lt {w : C(ℝ≥0, E)} {m : ℕ} {T : ℝ≥0} {ε : ℝ} (hm : T + 1 ≤ m)
    (hw : ∀ s ≤ T + 1, ∀ t ≤ T + 1, dist s t ≤ 1 / m → dist (w s) (w t) < ε) {t : ℝ≥0}
    (ht : t ≤ T) :
    dist (gridPath m (fun i ↦ w ((i : ℕ) / m)) t) (w t) < ε := by
  have hm1 : (1 : ℝ≥0) ≤ m := le_add_self.trans hm
  have hm0 : (0 : ℝ≥0) < m := zero_lt_one.trans_le hm1
  set i := ⌊(m : ℝ≥0) * t⌋₊ with hi
  have hi1 : (i : ℝ≥0) ≤ m * t := Nat.floor_le zero_le
  have hi2 : (m : ℝ≥0) * t < i + 1 := Nat.lt_floor_add_one _
  have hN : (m : ℝ≥0) * t ≤ (m * m : ℕ) := by
    push_cast
    gcongr
    exact (ht.trans le_self_add).trans hm
  -- the value of the interpolation
  have h1 : gridPath m (fun i ↦ w ((i : ℕ) / m)) t
      = w (i / m) + ((m * t : ℝ) - i) • (w ((i + 1) / m) - w (i / m)) := by
    have h2 := sum_stepWeight_smul (fun j : ℕ ↦ w (((j + 1 : ℕ) : ℝ≥0) / m) - w ((j : ℝ≥0) / m)) hN
    rw [Finset.sum_range, Finset.sum_range_sub fun j : ℕ ↦ w ((j : ℝ≥0) / m)] at h2
    simp only [gridPath, ContinuousMap.coe_mk, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
    rw [h2, ← hi]
    push_cast
    abel
  have hθ0 : (0 : ℝ) ≤ m * t - i := sub_nonneg.2 (by exact_mod_cast hi1)
  have hθ1 : (m * t : ℝ) - i ≤ 1 := sub_le_iff_le_add'.2 (by exact_mod_cast hi2.le)
  have h3 : (i : ℝ≥0) / m ≤ t := (div_le_iff₀' hm0).2 hi1
  have h4 : t ≤ (i + 1 : ℝ≥0) / m := (le_div_iff₀' hm0).2 hi2.le
  have h5 : ((i : ℝ≥0) + 1) / m = i / m + 1 / m := add_div _ _ _
  have h6 : (1 : ℝ≥0) / m ≤ 1 := div_le_one_of_le₀ hm1 zero_le
  have h7 : dist (w (i / m)) (w t) < ε := by
    refine hw _ (h3.trans (ht.trans le_self_add)) _ (ht.trans le_self_add) ?_
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h3)),
      sub_le_iff_le_add']
    exact_mod_cast h4.trans_eq h5
  have h8 : dist (w ((i + 1) / m)) (w t) < ε := by
    refine hw _ (h5.trans_le (add_le_add (h3.trans ht) h6)) _ (ht.trans le_self_add) ?_
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h4)), sub_le_iff_le_add']
    exact_mod_cast h5.trans_le (add_le_add h3 le_rfl)
  rw [h1]
  have h9 := (convex_ball (w t) ε) (Metric.mem_ball.2 h7) (Metric.mem_ball.2 h8)
    (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel _ _)
  rw [Metric.mem_ball] at h9
  convert h9 using 2
  module

/-! ### Probabilities of events under convergence in distribution -/

/-- One half of the portmanteau theorem for random variables: if `X i` converges to `Z` in
distribution and `Z` is in the closed set `F` with probability less than `c`, then so is `X i`,
eventually in `i`. -/
theorem eventually_measure_lt_of_isClosed {S : Type*} [TopologicalSpace S]
    [HasOuterApproxClosed S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ i, Ω i → S} {Z : Ω' → S}
    (h : TendstoInDistribution X l Z P P') {F : Set S}
    (hF : IsClosed F) {c : ℝ≥0∞} (hc : P' {ω | Z ω ∈ F} < c) :
    ∀ᶠ i in l, P i {ω | X i ω ∈ F} < c := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  rw [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable h.aemeasurable_limit
    hF.measurableSet] at h1
  filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt hc)] with i hi
  rwa [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i)
    hF.measurableSet] at hi

/-- The other half of the portmanteau theorem for random variables: if `X i` converges to `Z` in
distribution and `Z` is in the open set `G` with probability more than `c`, then so is `X i`,
eventually in `i`. -/
theorem eventually_lt_measure_of_isOpen {S : Type*} [TopologicalSpace S]
    [HasOuterApproxClosed S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ i, Ω i → S} {Z : Ω' → S}
    (h : TendstoInDistribution X l Z P P') {G : Set S}
    (hG : IsOpen G) {c : ℝ≥0∞} (hc : c < P' {ω | Z ω ∈ G}) :
    ∀ᶠ i in l, c < P i {ω | X i ω ∈ G} := by
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
  rw [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable h.aemeasurable_limit
    hG.measurableSet] at h1
  filter_upwards [eventually_lt_of_lt_liminf (hc.trans_le h1)] with i hi
  rwa [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i)
    hG.measurableSet] at hi

/-- **Convergence of the probability to reach a level.** Let random continuous functions `X i`
converge to `Z` in distribution and let `K` be a compact set of arguments. If `Z` does not touch the
level `a` on `K` without exceeding it, up to an event of probability zero, then the probability that
`X i` reaches `a` on `K` converges to that of `Z`. -/
theorem tendsto_measure_exists_ge {S : Type*} [TopologicalSpace S] [HasOuterApproxClosed C(S, ℝ)]
    [MeasurableSpace C(S, ℝ)] [BorelSpace C(S, ℝ)] {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ i, Ω i → C(S, ℝ)} {Z : Ω' → C(S, ℝ)} (h : TendstoInDistribution X l Z P P')
    {K : Set S} (hK : IsCompact K) {a : ℝ}
    (ha : P' {ω | ∃ t ∈ K, a ≤ Z ω t} ≤ P' {ω | ∃ t ∈ K, a < Z ω t}) :
    Tendsto (fun i ↦ P i {ω | ∃ t ∈ K, a ≤ X i ω t}) l (𝓝 (P' {ω | ∃ t ∈ K, a ≤ Z ω t})) := by
  have hF : IsClosed {w : C(S, ℝ) | ∃ t ∈ K, a ≤ w t} := by
    rw [← isOpen_compl_iff]
    convert ContinuousMap.isOpen_setOfPred_mapsTo hK (isOpen_Iio (a := a)) using 1
    ext w
    simp [Set.MapsTo]
  have hG : IsOpen {w : C(S, ℝ) | ∃ t ∈ K, a < w t} := by
    have h1 : {w : C(S, ℝ) | ∃ t ∈ K, a < w t} = ⋃ t ∈ K, {w | a < w t} := by
      ext w
      simp
    rw [h1]
    exact isOpen_biUnion fun t _ ↦ isOpen_lt continuous_const (continuous_eval_const t)
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ eventually_measure_lt_of_isClosed h hF hc⟩
  filter_upwards [eventually_lt_measure_of_isOpen h hG (hc.trans_le ha)] with i hi
  exact hi.trans_le (measure_mono fun ω hω ↦ hω.imp fun t ht ↦ ⟨ht.1, ht.2.le⟩)

/-! ### The criterion -/

/-- The paths which between two times `s, t ≤ T` with `dist s t ≤ δ` vary by at least `ε`. -/
def oscillationSet (E : Type*) [PseudoMetricSpace E] (T : ℝ≥0) (δ ε : ℝ) : Set C(ℝ≥0, E) :=
  {w | ∃ s ≤ T, ∃ t ≤ T, dist s t ≤ δ ∧ ε ≤ dist (w s) (w t)}

theorem mem_oscillationSet {E : Type*} [PseudoMetricSpace E] {T : ℝ≥0} {δ ε : ℝ}
    {w : C(ℝ≥0, E)} :
    w ∈ oscillationSet E T δ ε ↔ ∃ s ≤ T, ∃ t ≤ T, dist s t ≤ δ ∧ ε ≤ dist (w s) (w t) := .rfl

theorem isClosed_oscillationSet (E : Type*) [PseudoMetricSpace E] (T : ℝ≥0) (δ ε : ℝ) :
    IsClosed (oscillationSet E T δ ε) := by
  have h1 : IsClosed {p : C(ℝ≥0, E) × (Set.Icc 0 T × Set.Icc 0 T) |
      dist (p.2.1 : ℝ≥0) p.2.2 ≤ δ ∧ ε ≤ dist (p.1 p.2.1) (p.1 p.2.2)} := by
    have h2 : Continuous fun p : C(ℝ≥0, E) × (Set.Icc 0 T × Set.Icc 0 T) ↦ p.1 (p.2.1 : ℝ≥0) :=
      continuous_eval.comp (by fun_prop :
        Continuous fun p : C(ℝ≥0, E) × (Set.Icc 0 T × Set.Icc 0 T) ↦ (p.1, (p.2.1 : ℝ≥0)))
    have h3 : Continuous fun p : C(ℝ≥0, E) × (Set.Icc 0 T × Set.Icc 0 T) ↦ p.1 (p.2.2 : ℝ≥0) :=
      continuous_eval.comp (by fun_prop :
        Continuous fun p : C(ℝ≥0, E) × (Set.Icc 0 T × Set.Icc 0 T) ↦ (p.1, (p.2.2 : ℝ≥0)))
    have h4 : Continuous fun p : C(ℝ≥0, E) × (Set.Icc 0 T × Set.Icc 0 T) ↦
        dist (p.2.1 : ℝ≥0) p.2.2 :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).dist
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact (isClosed_le h4 continuous_const).inter (isClosed_le continuous_const (h2.dist h3))
  convert isClosedMap_fst_of_compactSpace _ h1
  ext w
  simp only [oscillationSet, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists,
    Set.mem_Icc, zero_le, true_and, exists_and_right, exists_eq_right]
  exact exists_congr fun s ↦ by tauto

/-- A continuous path is uniformly continuous on `[0, T]`. -/
theorem exists_notMem_oscillationSet {E : Type*} [PseudoMetricSpace E] (w : C(ℝ≥0, E)) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, w ∉ oscillationSet E T δ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 T) w.continuous.continuousOn)
    ε hε
  refine ⟨δ / 2, by positivity, ?_⟩
  rintro ⟨s, hs, t, ht, h1, h2⟩
  exact (h s ⟨zero_le, hs⟩ t ⟨zero_le, ht⟩ (h1.trans_lt (half_lt_self hδ))).not_ge h2

section Criterion

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Ω : ℕ → Type*}
  {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : ∀ n, Ω n → C(ℝ≥0, E)} {Z : Ω' → C(ℝ≥0, E)}

/-- **Convergence in law of continuous processes.** Let `X n` and `Z` be random continuous paths in
a separable normed space, where the probability space of `X n` may change with `n`. Then `X n`
converges to `Z` in distribution in the space of continuous paths, with uniform convergence on
compact time intervals, if and only if the laws of the values at finitely many times converge and
for each horizon `T` and each `ε > 0` the probability that `X n` varies by at least `ε` between two
times of `[0, T]` at distance at most `δ` is small for small `δ`, eventually in `n`. -/
theorem tendstoInDistribution_continuousMap_iff (hX : ∀ n, AEMeasurable (X n) (P n))
    (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      (∀ I : Finset ℝ≥0, TendstoInDistribution (fun n ω ↦ I.restrict (X n ω)) atTop
        (fun ω ↦ I.restrict (Z ω)) P P') ∧
      ∀ T : ℝ≥0, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
        P n {ω | X n ω ∈ oscillationSet E T δ ε} ≤ η := by
  constructor
  · refine fun h ↦ ⟨fun I ↦ h.continuous_comp (g := fun w : C(ℝ≥0, E) ↦ I.restrict w) ?_, ?_⟩
    · exact continuous_pi fun i ↦ continuous_eval_const (i : ℝ≥0)
    intro T ε hε η hη
    have hG j : MeasurableSet (oscillationSet E T (1 / ((j : ℝ) + 1)) ε) :=
      (isClosed_oscillationSet E T _ ε).measurableSet
    have h1 : Tendsto (fun j : ℕ ↦ P'.map Z (oscillationSet E T (1 / ((j : ℝ) + 1)) ε)) atTop
        (𝓝 0) := by
      have h2 : ⋂ j : ℕ, oscillationSet E T (1 / ((j : ℝ) + 1)) ε = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
        obtain ⟨δ, hδ, h3⟩ := exists_notMem_oscillationSet w T hε
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
        obtain ⟨s, hs, t, ht, h4, h5⟩ := Set.mem_iInter.1 hw j
        exact h3 ⟨s, hs, t, ht, h4.trans hj.le, h5⟩
      rw [← measure_empty (μ := P'.map Z), ← h2]
      refine tendsto_measure_iInter_atTop (fun j ↦ (hG j).nullMeasurableSet) ?_
        ⟨0, measure_ne_top _ _⟩
      rintro i j hij w ⟨s, hs, t, ht, h4, h5⟩
      exact ⟨s, hs, t, ht, h4.trans (one_div_le_one_div_of_le (by positivity) (by simpa)), h5⟩
    obtain ⟨j, hj⟩ := (h1.eventually_lt_const hη).exists
    refine ⟨1 / ((j : ℝ) + 1), by positivity, ?_⟩
    have h2 := eventually_measure_lt_of_isClosed h
      (isClosed_oscillationSet E T (1 / ((j : ℝ) + 1)) ε) (c := η) ?_
    · exact h2.mono fun n hn ↦ hn.le
    · rwa [Measure.map_apply_of_aemeasurable hZ (hG j)] at hj
  · rintro ⟨hfdd, hosc⟩
    have hfdd' {N : ℕ} (τ : Fin N → ℝ≥0) : TendstoInDistribution (fun n ω i ↦ X n ω (τ i)) atTop
        (fun ω i ↦ Z ω (τ i)) P P' := by
      classical
      exact (hfdd (Finset.univ.image τ)).continuous_comp
        (g := fun z i ↦ z ⟨τ i, Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩) (by fun_prop)
    refine tendstoInDistribution_of_approx (k := (atTop : Filter ℕ))
      (Y := fun m n ω ↦ gridPath m fun i ↦ X n ω ((i : ℕ) / m))
      (W := fun m ω ↦ gridPath m fun i ↦ Z ω ((i : ℕ) / m)) (P'' := fun _ ↦ P') hX
      (fun m ↦ (hfdd' fun i : Fin (m * m + 1) ↦ ((i : ℕ) : ℝ≥0) / m).continuous_comp
        (continuous_gridPath m)) ?_ ?_
    · refine tendstoInDistribution_of_ae_tendsto (fun m ↦ ?_) hZ (.of_forall fun ω ↦ ?_)
      · exact (continuous_gridPath m).measurable.comp_aemeasurable
          ((hfdd' fun i : Fin (m * m + 1) ↦ ((i : ℕ) : ℝ≥0) / m).aemeasurable_limit)
      · refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK ↦ ?_
        obtain ⟨T, hT⟩ := hK.bddAbove
        refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
        obtain ⟨δ, hδ, h1⟩ := exists_notMem_oscillationSet (Z ω) (T + 1) hε
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (T + 1),
          tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hδ] with m hm1 hm2 t ht
        rw [dist_comm]
        refine dist_gridPath_lt hm1 (fun s hs u hu h2 ↦ ?_) (hT ht)
        exact lt_of_not_ge fun h3 ↦ h1 ⟨s, hs, u, hu, h2.trans hm2, h3⟩
    · intro V hV η hη
      obtain ⟨K, U, hK, hU, hKU⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff V).1 hV
      obtain ⟨T, hT⟩ := hK.bddAbove
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
      obtain ⟨δ, hδ, h1⟩ := hosc (T + 1) ε hε η hη
      refine Eventually.frequently ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (T + 1),
        tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hδ] with m hm1 hm2
      filter_upwards [h1] with n hn
      refine (measure_mono fun ω hω ↦ ?_).trans hn
      by_contra h2
      refine hω (hKU fun t ht ↦ hεU (dist_gridPath_lt hm1 (fun s hs u hu h3 ↦ ?_) (hT ht)))
      exact lt_of_not_ge fun h4 ↦ h2 ⟨s, hs, u, hu, h3.trans hm2, h4⟩

/-- **A sufficient condition on blocks.** For convergence in law of continuous processes it is
enough that the laws of the values at finitely many times converge and that for each horizon `T` and
each `ε > 0` the time axis can be cut into blocks of some length `1 / m` so that the probabilities
of a deviation of at least `ε` from the value at the beginning of the block, summed over the blocks
of `[0, T]`, are small, eventually in `n`. -/
theorem tendstoInDistribution_continuousMap_of_blocks (hX : ∀ n, AEMeasurable (X n) (P n))
    (hZ : AEMeasurable Z P')
    (hfdd : ∀ I : Finset ℝ≥0, TendstoInDistribution (fun n ω ↦ I.restrict (X n ω)) atTop
      (fun ω ↦ I.restrict (Z ω)) P P')
    (hblock : ∀ T : ℕ, ∀ ε > 0, ∀ η > 0, ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop,
      ∑ k ∈ Finset.range (m * T), P n {ω | ∃ t ∈ Set.Icc (k / m : ℝ≥0) ((k + 1) / m),
        ε ≤ dist (X n ω t) (X n ω (k / m))} ≤ η) :
    TendstoInDistribution X atTop Z P P' := by
  refine (tendstoInDistribution_continuousMap_iff hX hZ).2 ⟨hfdd, fun T ε hε η hη ↦ ?_⟩
  obtain ⟨T', hT'⟩ := exists_nat_ge T
  obtain ⟨m, hm, h1⟩ := hblock T' (ε / 3) (by positivity) η hη
  have hm0 : (0 : ℝ≥0) < m := by exact_mod_cast hm
  refine ⟨1 / m, by positivity, ?_⟩
  filter_upwards [h1] with n hn
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_biUnion_finset_le _ _).trans hn)
  by_contra h2
  simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at h2
  -- a path that stays close to the block values varies little
  have h3 {k : ℕ} (hk : k < m * T') {t : ℝ≥0} (ht1 : (k : ℝ≥0) / m ≤ t)
      (ht2 : t ≤ ((k : ℝ≥0) + 1) / m) : dist (X n ω t) (X n ω (k / m)) < ε / 3 :=
    lt_of_not_ge fun h ↦ h2 k hk ⟨t, ⟨ht1, ht2⟩, h⟩
  have h4 {s t : ℝ≥0} (hst : s < t) (ht : t ≤ T) (hd : t ≤ s + 1 / m) :
      dist (X n ω s) (X n ω t) < ε := by
    set k := ⌊(m : ℝ≥0) * s⌋₊ with hk
    have hk1 : (k : ℝ≥0) / m ≤ s := (div_le_iff₀' hm0).2 (Nat.floor_le zero_le)
    have hk2 : s ≤ ((k : ℝ≥0) + 1) / m := (le_div_iff₀' hm0).2 (Nat.lt_floor_add_one _).le
    have hkT : k < m * T' := by
      have : (k : ℝ≥0) < m * T' := (Nat.floor_le zero_le).trans_lt
        (mul_lt_mul_of_pos_left (hst.trans_le (ht.trans hT')) hm0)
      exact_mod_cast this
    have h5 := h3 hkT hk1 hk2
    rcases le_total t (((k : ℝ≥0) + 1) / m) with h6 | h6
    · have h7 := h3 hkT (hk1.trans hst.le) h6
      rw [dist_comm] at h7
      linarith [dist_triangle (X n ω s) (X n ω (k / m)) (X n ω t)]
    · rcases h6.eq_or_lt with h6 | h6
      · have h7 := h3 hkT (hk1.trans hst.le) h6.ge
        rw [dist_comm] at h7
        linarith [dist_triangle (X n ω s) (X n ω (k / m)) (X n ω t)]
      have hkT' : k + 1 < m * T' := by
        have : ((k : ℝ≥0) + 1) < m * T' :=
          ((div_lt_iff₀' hm0).1 h6).trans_le (mul_le_mul_right (ht.trans hT') _)
        exact_mod_cast this
      have h7 := h3 hkT (hk1.trans (hk2)) le_rfl
      have h8 := h3 hkT' (t := t) (by push_cast; exact h6.le) (by
        push_cast
        calc t ≤ s + 1 / m := hd
          _ ≤ ((k : ℝ≥0) + 1) / m + 1 / m := by gcongr
          _ = _ := (add_div _ _ _).symm)
      push_cast at h8
      rw [dist_comm] at h8 h7
      linarith [dist_triangle (X n ω s) (X n ω (k / m)) (X n ω t),
        dist_triangle (X n ω (k / m)) (X n ω (((k : ℝ≥0) + 1) / m)) (X n ω t)]
  obtain ⟨s, hs, t, ht, h5, h6⟩ := hω
  rw [NNReal.dist_eq, abs_le] at h5
  rcases lt_trichotomy s t with h7 | h7 | h7
  · refine (h4 h7 ht ?_).not_ge h6
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [h5.1]
  · rw [h7, dist_self] at h6
    linarith
  · refine (h4 h7 hs ?_).not_ge (h6.trans_eq (dist_comm _ _))
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [h5.2]

end Criterion

end MathFinLib
