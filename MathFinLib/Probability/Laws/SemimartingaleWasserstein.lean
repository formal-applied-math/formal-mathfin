/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.RunningSup
public import MathFinLib.Probability.Brownian.PathFiltration
public import MathFinLib.Probability.Laws.CausalCoupling
public import MathFinLib.Probability.Martingales.BurkholderDavisGundy
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation

/-!
# The adapted Wasserstein distance between continuous semimartingales

A law of a continuous path on `[0, T]` is a semimartingale law if, in its own usual filtration, the
path is `x₀ + M + A` with `E (|x₀| + [M]_T^{1/2} + Var A)` finite. For two such laws the distance
is the least mean of `|x₀ - y₀| + [M - N]_T^{1/2} + Var (A - B)` over the couplings which are
causal in both directions. It is a metric, and `16` times it (`bdgConst 1 = 16`) bounds the
Wasserstein distance for the sup norm.

Causality is meant as in the source: for the right-continuous filtration of the path and up to null
sets. The source's distance has no term for the initial prices, and its proofs take the two
martingale parts from a common start; the term `|x₀ - y₀|` here covers paths with different initial
prices.

The paths live on their own space `C([0, T])`, not on the space `C(ℝ≥0, ℝ)` of
`Brownian/PathFiltration`: the Wasserstein bound needs the sup norm up to the horizon, which the
paths on the half-line do not have. So the filtration is defined here by the stopped path.

## Main definitions

* `HorizonPath`, `horizonProcess`, `horizonPathFiltration`: the path space up to the horizon.
* `IsPathCausal`, `IsBicausalPathCoupling`: causal and bicausal couplings of two paths.
* `IsSemimartingaleLaw`, `semimartingaleDist`, `semimartingaleMetricSpace`.

## Main results

* `isPathCausal_iff_condIndep`: causality is conditional independence.
* `IsBicausalPathCoupling.isImmersion_fst`, `IsBicausalPathCoupling.isImmersion_snd`: the two
  paths of a bicausal coupling are immersions.
* `semimartingaleDist_comm`, `semimartingaleDist_triangle`, `semimartingaleDist_eq_zero_iff`,
  `semimartingaleDist_ne_top`: the metric properties.
* `transportCost_le_semimartingaleDist`: it bounds the Wasserstein distance.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020], Definitions 1.2 and 1.3.

## Tags

adapted Wasserstein distance, causal transport, semimartingale, MSC 49Q22, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathFinLib

/-! ### The usual augmentation -/

section Usual

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- An immersion is one of the usual augmentations. -/
theorem IsImmersion.usualFiltration {p : Ω' → Ω} {𝓗 : Filtration ℝ≥0 mΩ'} {π : Measure Ω'}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure π] [IsFiniteMeasure P]
    (h : IsImmersion p 𝓗 π 𝓕 P) :
    @IsImmersion ℝ≥0 Ω Ω' _ (completedMeasurableSpace P) (completedMeasurableSpace π) p
      (usualFiltration 𝓗 π) (completedMeasure π) (usualFiltration 𝓕 P) (completedMeasure P) :=
  h.completion.nullAugmentation.rightCont

end Usual

/-! ### Path space up to a horizon -/

/-- The continuous paths up to the horizon `T`. -/
abbrev HorizonPath (T : ℝ≥0) := C(Icc (0 : ℝ≥0) T, ℝ)

variable {T : ℝ≥0}

/-- The path stopped at the time `t`. -/
def stopPath (t : ℝ≥0) (ω : HorizonPath T) : HorizonPath T :=
  ω.comp ⟨fun s ↦ ⟨min s.1 t, zero_le, (min_le_left _ _).trans s.2.2⟩, by fun_prop⟩

/-- The coordinate process, stopped at the horizon. -/
def horizonProcess (T : ℝ≥0) (t : ℝ≥0) (ω : HorizonPath T) : ℝ :=
  ω ⟨min t T, zero_le, min_le_right _ _⟩

/-- Stopping a path is measurable. -/
@[fun_prop]
theorem measurable_stopPath (t : ℝ≥0) : Measurable (stopPath (T := T) t) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- Stopping twice is stopping at the earlier time. -/
theorem stopPath_stopPath {s t : ℝ≥0} (h : s ≤ t) (ω : HorizonPath T) :
    stopPath s (stopPath t ω) = stopPath s ω :=
  ContinuousMap.ext fun r ↦ congrArg ω <| Subtype.ext <| min_eq_left <|
    (min_le_right r.1 s).trans h

/-- The raw filtration of the paths: at `t` it knows the path stopped at `t`. -/
def horizonPathFiltration (T : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (HorizonPath T)) where
  seq t := .comap (stopPath t) inferInstance
  mono' s t h := by
    have e : stopPath (T := T) s = stopPath s ∘ stopPath t :=
      funext fun ω ↦ (stopPath_stopPath h ω).symm
    change MeasurableSpace.comap (stopPath s) _ ≤ MeasurableSpace.comap (stopPath t) _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_stopPath s).comap_le
  le' t := (measurable_stopPath t).comap_le

/-- The coordinate process is adapted to the filtration of the paths. -/
theorem stronglyAdapted_horizonProcess :
    StronglyAdapted (horizonPathFiltration T) (horizonProcess T) := fun t ↦ by
  have e : horizonProcess T t
      = (fun ω ↦ ω ⟨min t T, zero_le, min_le_right _ _⟩) ∘ stopPath t := by
    funext ω
    exact congrArg ω (Subtype.ext (min_eq_left (min_le_left t T)).symm)
  rw [e]
  exact ((ContinuousMap.measurable_eval _).comp (comap_measurable _)).stronglyMeasurable

/-! ### Bicausal couplings -/

/-- Pairs of paths up to the horizon. -/
abbrev HorizonPair (T : ℝ≥0) := HorizonPath T × HorizonPath T

/-- The filtration of the pairs of paths: at `t` it knows both paths just after `t`. -/
noncomputable abbrev pairFiltration (T : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (HorizonPair T)) :=
  jointFiltration (horizonPathFiltration T).rightCont (horizonPathFiltration T).rightCont

/-- A joint law of two paths `x`, `y` is causal if, given the whole of `x`, the probability of an
event of `y` up to the time `t` depends only on `x` up to the time `t`. As in the source, "up to
`t`" is meant for the right-continuous filtration of the path, and "depends only" up to null
sets. -/
def IsPathCausal (π : Measure (HorizonPair T)) [IsFiniteMeasure π] : Prop :=
  IsCausalCoupling (horizonPathFiltration T).rightCont (horizonPathFiltration T).rightCont π

/-- **Causality is conditional independence**: what `y` does up to `t+` is independent of the whole
path `x` given what `x` does up to `t+`. -/
theorem isPathCausal_iff_condIndep (π : Measure (HorizonPair T)) [IsFiniteMeasure π] :
    IsPathCausal π ↔ ∀ t,
      CondIndep (((horizonPathFiltration T).rightCont t).comap Prod.fst)
        (((horizonPathFiltration T).rightCont t).comap Prod.snd)
        (MeasurableSpace.comap (Prod.fst : HorizonPair T → HorizonPath T) inferInstance)
        ((MeasurableSpace.comap_mono ((horizonPathFiltration T).rightCont.le t)).trans
          measurable_fst.comap_le) π :=
  isCausalCoupling_iff_condIndep π

/-- A coupling of the laws `P` and `Q` of two paths which is causal in both directions. -/
structure IsBicausalPathCoupling (P Q : ProbabilityMeasure (HorizonPath T))
    (π : ProbabilityMeasure (HorizonPair T)) : Prop where
  /-- The first path has law `P`. -/
  fst_eq : π.toMeasure.fst = P.toMeasure
  /-- The second path has law `Q`. -/
  snd_eq : π.toMeasure.snd = Q.toMeasure
  /-- The second path does not look into the future of the first. -/
  causal : IsPathCausal π.toMeasure
  /-- The first path does not look into the future of the second. -/
  causal_swap : IsPathCausal (π.toMeasure.map Prod.swap)

/-- Under a causal law, conditioning a function of `x` on the past of the pair is conditioning it
on the past of `x`. -/
theorem IsPathCausal.setIntegral_eq {π : Measure (HorizonPair T)} [IsProbabilityMeasure π]
    (hπ : IsPathCausal π) (t : ℝ≥0) {U : HorizonPath T → ℝ} (hU : Integrable U π.fst)
    {S : Set (HorizonPair T)} (hS : MeasurableSet[pairFiltration T t] S) :
    ∫ z in S, U z.1 ∂π = ∫ z in S, π.fst[U | (horizonPathFiltration T).rightCont t] z.1 ∂π :=
  IsCausalCoupling.setIntegral_eq hπ t hU hS

variable {P Q : ProbabilityMeasure (HorizonPath T)} {π : ProbabilityMeasure (HorizonPair T)}

/-- A bicausal coupling of paths is bicausal for the right-continuous filtrations. -/
theorem IsBicausalPathCoupling.isBicausal (h : IsBicausalPathCoupling P Q π) :
    IsBicausal (horizonPathFiltration T).rightCont (horizonPathFiltration T).rightCont
      P.toMeasure Q.toMeasure π.toMeasure :=
  ⟨h.fst_eq, h.snd_eq, h.causal, h.causal_swap⟩

/-- Swapping the two paths of a bicausal coupling gives a bicausal coupling. -/
theorem IsBicausalPathCoupling.swap (h : IsBicausalPathCoupling P Q π) :
    IsBicausalPathCoupling Q P (π.map Prod.swap) := by
  have he : (π.map Prod.swap).toMeasure = π.toMeasure.map Prod.swap := π.toMeasure_map
  have h' := h.isBicausal.swap
  refine ⟨by rw [he]; exact h'.fst_eq, by rw [he]; exact h'.snd_eq, ?_, ?_⟩
  · simpa only [IsPathCausal, he] using h'.causal
  · simpa only [IsPathCausal, he] using h'.causal_swap

/-- The first path of a bicausal coupling is an immersion of the pair over its law. -/
theorem IsBicausalPathCoupling.isImmersion_fst (h : IsBicausalPathCoupling P Q π) :
    IsImmersion Prod.fst (pairFiltration T) π.toMeasure (horizonPathFiltration T).rightCont
      P.toMeasure :=
  h.fst_eq ▸ IsCausalCoupling.isImmersion_fst h.causal

/-- The second path of a bicausal coupling is an immersion of the pair over its law. -/
theorem IsBicausalPathCoupling.isImmersion_snd (h : IsBicausalPathCoupling P Q π) :
    IsImmersion Prod.snd (pairFiltration T) π.toMeasure (horizonPathFiltration T).rightCont
      Q.toMeasure :=
  h.snd_eq ▸ IsCausalCoupling.isImmersion_snd h.causal_swap

/-- The usual filtration of the paths under the law `P`. -/
noncomputable abbrev lawFiltration (P : ProbabilityMeasure (HorizonPath T)) :
    Filtration ℝ≥0 (completedMeasurableSpace P.toMeasure) :=
  usualFiltration (horizonPathFiltration T) P.toMeasure

/-- In the usual augmentations the first path is still an immersion. -/
theorem IsBicausalPathCoupling.isImmersion_usual_fst (h : IsBicausalPathCoupling P Q π) :
    @IsImmersion ℝ≥0 _ _ _ (completedMeasurableSpace P.toMeasure)
      (completedMeasurableSpace π.toMeasure) Prod.fst
      (usualFiltration (pairFiltration T) π.toMeasure) (completedMeasure π.toMeasure)
      (lawFiltration P) (completedMeasure P.toMeasure) := by
  rw [lawFiltration, ← usualFiltration_rightCont (horizonPathFiltration T)]
  exact h.isImmersion_fst.usualFiltration

/-- In the usual augmentations the second path is still an immersion. -/
theorem IsBicausalPathCoupling.isImmersion_usual_snd (h : IsBicausalPathCoupling P Q π) :
    @IsImmersion ℝ≥0 _ _ _ (completedMeasurableSpace Q.toMeasure)
      (completedMeasurableSpace π.toMeasure) Prod.snd
      (usualFiltration (pairFiltration T) π.toMeasure) (completedMeasure π.toMeasure)
      (lawFiltration Q) (completedMeasure Q.toMeasure) := by
  rw [lawFiltration, ← usualFiltration_rightCont (horizonPathFiltration T)]
  exact h.isImmersion_snd.usualFiltration

/-! ### Brackets and dyadic sums of squares -/

/-- A continuous local martingale started at `0` together with its bracket. -/
private structure IsBracketed {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (M D : ℝ≥0 → Ω → ℝ) : Prop where
  localMartingale : IsLocalMartingale M 𝓕 P
  adapted : StronglyAdapted 𝓕 M
  continuous : ∀ ω, Continuous fun t ↦ M t ω
  zero : ∀ ω, M 0 ω = 0
  bracket : IsLocalBracket 𝓕 P M D

private theorem IsBracketed.exists_subseq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {M D : ℝ≥0 → Ω → ℝ} (h : IsBracketed 𝓕 P M D) (T : ℝ≥0) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ sqSum M (fun i ↦ min (dyadicNode T (ns (ms k)) i) T)
        (2 ^ ns (ms k)) ω) atTop (𝓝 (D T ω)) := by
  have hm : TendstoInMeasure P
      (fun n ω ↦ sqSum M (fun i ↦ min (dyadicNode T (ns n) i) T) (2 ^ ns n) ω) atTop (D T) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h.bracket.tendsto_measure_sqSum h.localMartingale h.adapted h.continuous h.zero T hε).comp
        hns.tendsto_atTop) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    exact ⟨T, le_rfl, hω⟩
  exact hm.exists_seq_tendsto_ae

private theorem norm_increments {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) (u : ℕ → ℝ≥0) (n : ℕ) :
    ‖(WithLp.toLp 2 fun i : Fin n ↦ M (u (i + 1)) ω - M (u i) ω : EuclideanSpace ℝ (Fin n))‖
      = √(sqSum M u n ω) := by
  rw [EuclideanSpace.norm_eq, sqSum,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (M (u (k + 1)) ω - M (u k) ω) ^ 2)]
  simp [sq_abs]

private theorem sqrt_sqSum_le {Ω₀ Ω₁ Ω₂ : Type*} {M₀ : ℝ≥0 → Ω₀ → ℝ} {M₁ : ℝ≥0 → Ω₁ → ℝ}
    {M₂ : ℝ≥0 → Ω₂ → ℝ} {ω₀ : Ω₀} {ω₁ : Ω₁} {ω₂ : Ω₂} {a b : ℝ}
    (h : ∀ t, M₀ t ω₀ = a * M₁ t ω₁ + b * M₂ t ω₂) (u : ℕ → ℝ≥0) (n : ℕ) :
    √(sqSum M₀ u n ω₀) ≤ |a| * √(sqSum M₁ u n ω₁) + |b| * √(sqSum M₂ u n ω₂) := by
  set x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ M₁ (u (i + 1)) ω₁ - M₁ (u i) ω₁ with hx
  set y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ M₂ (u (i + 1)) ω₂ - M₂ (u i) ω₂ with hy
  have e : (WithLp.toLp 2 fun i : Fin n ↦ M₀ (u (i + 1)) ω₀ - M₀ (u i) ω₀) = a • x + b • y := by
    ext i
    simp [hx, hy, h]
    ring
  rw [← norm_increments M₀, ← norm_increments M₁, ← norm_increments M₂, e, ← hx, ← hy]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Minkowski's inequality for brackets: it holds on any space which maps to the three spaces of
the processes, since brackets are limits of sums of squares. -/
private theorem sqrt_bracket_le {Ω Ω₀ Ω₁ Ω₂ : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {μ : Measure Ω} {𝓕₀ : Filtration ℝ≥0 mΩ₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    [𝓕₀.IsComplete P₀] {𝓕₁ : Filtration ℝ≥0 mΩ₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [𝓕₁.IsComplete P₁] {𝓕₂ : Filtration ℝ≥0 mΩ₂} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [𝓕₂.IsComplete P₂] {M₀ D₀ : ℝ≥0 → Ω₀ → ℝ} {M₁ D₁ : ℝ≥0 → Ω₁ → ℝ}
    {M₂ D₂ : ℝ≥0 → Ω₂ → ℝ} (h₀ : IsBracketed 𝓕₀ P₀ M₀ D₀) (h₁ : IsBracketed 𝓕₁ P₁ M₁ D₁)
    (h₂ : IsBracketed 𝓕₂ P₂ M₂ D₂) {p₀ : Ω → Ω₀} {p₁ : Ω → Ω₁} {p₂ : Ω → Ω₂}
    (hp₀ : ∀ q : Ω₀ → Prop, (∀ᵐ x ∂P₀, q x) → ∀ᵐ ω ∂μ, q (p₀ ω))
    (hp₁ : ∀ q : Ω₁ → Prop, (∀ᵐ x ∂P₁, q x) → ∀ᵐ ω ∂μ, q (p₁ ω))
    (hp₂ : ∀ q : Ω₂ → Prop, (∀ᵐ x ∂P₂, q x) → ∀ᵐ ω ∂μ, q (p₂ ω)) {a b : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ t, M₀ t (p₀ ω) = a * M₁ t (p₁ ω) + b * M₂ t (p₂ ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, √(D₀ T (p₀ ω)) ≤ |a| * √(D₁ T (p₁ ω)) + |b| * √(D₂ T (p₂ ω)) := by
  obtain ⟨n₀, hn₀, t₀⟩ := h₀.exists_subseq T strictMono_id
  obtain ⟨n₁, hn₁, t₁⟩ := h₁.exists_subseq T hn₀
  obtain ⟨n₂, hn₂, t₂⟩ := h₂.exists_subseq T (hn₀.comp hn₁)
  filter_upwards [hp₀ _ t₀, hp₁ _ t₁, hp₂ _ t₂, h] with ω e₀ e₁ e₂ he
  exact le_of_tendsto_of_tendsto' ((e₀.comp (hn₁.comp hn₂).tendsto_atTop).sqrt)
    (((e₁.comp hn₂.tendsto_atTop).sqrt.const_mul _).add (e₂.sqrt.const_mul _))
    fun k ↦ sqrt_sqSum_le he (fun i ↦ min (dyadicNode T (n₀ (n₁ (n₂ k))) i) T)
      (2 ^ n₀ (n₁ (n₂ k)))

/-! ### Semimartingale laws -/

/-- A law of a continuous path is a **semimartingale law** if, in its own usual filtration, the
path is `x₀ + M + A` with `E (|x₀| + [M]_T^{1/2} + Var_{[0,T]} A)` finite. -/
def IsSemimartingaleLaw (P : ProbabilityMeasure (HorizonPath T)) : Prop :=
  ∃ M A D : ℝ≥0 → HorizonPath T → ℝ,
    IsSemimartingaleDecomposition (lawFiltration P)
      (completedMeasure P.toMeasure) (horizonProcess T) M A ∧
    IsLocalBracket (lawFiltration P) (completedMeasure P.toMeasure) M D ∧
    ∫⁻ ω, ‖horizonProcess T 0 ω‖ₑ + ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)
      + eVariationOn (A · ω) (Iic T) ∂P.toMeasure ≠ ∞

/-- The mean cost of the coupling `π`, for the finite-variation parts `A`, `B` of the two paths and
the bracket `D` of the difference of their martingale parts. -/
noncomputable def pathCost (π : Measure (HorizonPair T)) (A B : ℝ≥0 → HorizonPath T → ℝ)
    (D : ℝ≥0 → HorizonPair T → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
    + ENNReal.ofReal (D T z) ^ (1 / 2 : ℝ)
    + eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T) ∂π

/-- **The adapted Wasserstein distance** of two laws of continuous semimartingales: the least mean,
over the bicausal couplings, of `|x₀ - y₀| + [M - N]_T^{1/2} + Var_{[0,T]} (A - B)`, where
`x = x₀ + M + A` and `y = y₀ + N + B`. It is `⊤` if one of the two laws has no such decomposition.
The decompositions and the bracket are unique almost everywhere; the infimum over them only serves
to define the distance without choosing them. -/
noncomputable def semimartingaleDist (P Q : ProbabilityMeasure (HorizonPath T)) : ℝ≥0∞ :=
  ⨅ (π : ProbabilityMeasure (HorizonPair T)) (_ : IsBicausalPathCoupling P Q π)
    (M : ℝ≥0 → HorizonPath T → ℝ) (A : ℝ≥0 → HorizonPath T → ℝ)
    (_ : IsSemimartingaleDecomposition (lawFiltration P)
      (completedMeasure P.toMeasure) (horizonProcess T) M A)
    (N : ℝ≥0 → HorizonPath T → ℝ) (B : ℝ≥0 → HorizonPath T → ℝ)
    (_ : IsSemimartingaleDecomposition (lawFiltration Q)
      (completedMeasure Q.toMeasure) (horizonProcess T) N B)
    (D : ℝ≥0 → HorizonPair T → ℝ)
    (_ : IsLocalBracket (usualFiltration (pairFiltration T) π.toMeasure)
      (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D),
    pathCost π.toMeasure A B D

variable {P Q R : ProbabilityMeasure (HorizonPath T)} {π : ProbabilityMeasure (HorizonPair T)}
  {M A N B : ℝ≥0 → HorizonPath T → ℝ} {D : ℝ≥0 → HorizonPair T → ℝ}

/-- The cost of one bicausal coupling bounds the distance. -/
theorem semimartingaleDist_le (h : IsBicausalPathCoupling P Q π)
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A)
    (hY : IsSemimartingaleDecomposition (lawFiltration Q) (completedMeasure Q.toMeasure)
      (horizonProcess T) N B)
    (hD : IsLocalBracket (usualFiltration (pairFiltration T) π.toMeasure)
      (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D) :
    semimartingaleDist P Q ≤ pathCost π.toMeasure A B D :=
  iInf₂_le_of_le π h <| iInf₂_le_of_le M A <| iInf_le_of_le hX <| iInf₂_le_of_le N B <|
    iInf_le_of_le hY <| iInf₂_le_of_le D hD le_rfl

/-- A lower bound for the cost of all couplings and all choices of the parts is a lower bound for
the distance. -/
theorem le_semimartingaleDist {c : ℝ≥0∞}
    (h : ∀ π, IsBicausalPathCoupling P Q π → ∀ M A, IsSemimartingaleDecomposition
      (lawFiltration P) (completedMeasure P.toMeasure) (horizonProcess T) M A →
      ∀ N B, IsSemimartingaleDecomposition (lawFiltration Q) (completedMeasure Q.toMeasure)
        (horizonProcess T) N B →
      ∀ D, IsLocalBracket (usualFiltration (pairFiltration T) π.toMeasure)
        (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D →
      c ≤ pathCost π.toMeasure A B D) : c ≤ semimartingaleDist P Q :=
  le_iInf₂ fun π hπ ↦ le_iInf₂ fun M A ↦ le_iInf fun hX ↦ le_iInf₂ fun N B ↦ le_iInf fun hY ↦
    le_iInf₂ fun D hD ↦ h π hπ M A hX N B hY D hD

/-- The martingale part of a decomposition of the path has a bracket. -/
private theorem exists_isBracketed
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A) :
    ∃ D, IsBracketed (lawFiltration P) (completedMeasure P.toMeasure) M D := by
  obtain ⟨D, hD, -⟩ := exists_isLocalBracket hX.localMartingale hX.adapted hX.continuous hX.zero
  exact ⟨D, hX.localMartingale, hX.adapted, hX.continuous, hX.zero, hD⟩

/-- On a bicausal coupling the difference of the two paths is again a continuous semimartingale,
with parts the differences of the parts. -/
theorem IsBicausalPathCoupling.isSemimartingaleDecomposition_sub
    (h : IsBicausalPathCoupling P Q π)
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A)
    (hY : IsSemimartingaleDecomposition (lawFiltration Q) (completedMeasure Q.toMeasure)
      (horizonProcess T) N B) :
    IsSemimartingaleDecomposition (usualFiltration (pairFiltration T) π.toMeasure)
      (completedMeasure π.toMeasure)
      (fun t z ↦ horizonProcess T t z.1 - horizonProcess T t z.2)
      (fun t z ↦ M t z.1 - N t z.2) (fun t z ↦ A t z.1 - B t z.2) := by
  have h₁ := h.isImmersion_usual_fst.isSemimartingaleDecomposition hX
  have h₂ := h.isImmersion_usual_snd.isSemimartingaleDecomposition hY
  refine ⟨isLocalMartingale_sub h₁.localMartingale h₂.localMartingale,
    fun t ↦ (h₁.adapted t).sub (h₂.adapted t), fun z ↦ (h₁.continuous z).sub (h₂.continuous z),
    fun z ↦ by simp [hX.zero, hY.zero], ?_, fun t z ↦ ?_⟩
  · exact
      { adapted := fun t ↦ (h₁.finiteVariation.adapted t).sub (h₂.finiteVariation.adapted t)
        continuous := fun z ↦ (h₁.finiteVariation.continuous z).sub
          (h₂.finiteVariation.continuous z)
        zero := fun z ↦ by simp [hX.finiteVariation.zero, hY.finiteVariation.zero]
        boundedVariation := fun z ↦ locallyBoundedVariationOn_sub
          (h₁.finiteVariation.boundedVariation z) (h₂.finiteVariation.boundedVariation z)
        cadlag := fun z ↦ ((h₁.finiteVariation.continuous z).sub
          (h₂.finiteVariation.continuous z)).isCadlag }
  · rw [hX.eq_add t z.1, hY.eq_add t z.2, hX.eq_add 0 z.1, hY.eq_add 0 z.2]
    simp only [hX.zero, hY.zero, hX.finiteVariation.zero, hY.finiteVariation.zero]
    ring

private theorem IsBicausalPathCoupling.exists_isBracketed (h : IsBicausalPathCoupling P Q π)
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A)
    (hY : IsSemimartingaleDecomposition (lawFiltration Q) (completedMeasure Q.toMeasure)
      (horizonProcess T) N B) :
    ∃ D, IsBracketed (usualFiltration (pairFiltration T) π.toMeasure)
      (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D := by
  have hZ := h.isSemimartingaleDecomposition_sub hX hY
  obtain ⟨D, hD, -⟩ := exists_isLocalBracket hZ.localMartingale hZ.adapted hZ.continuous hZ.zero
  exact ⟨D, hZ.localMartingale, hZ.adapted, hZ.continuous, hZ.zero, hD⟩

private theorem IsBicausalPathCoupling.isBracketed (h : IsBicausalPathCoupling P Q π)
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A)
    (hY : IsSemimartingaleDecomposition (lawFiltration Q) (completedMeasure Q.toMeasure)
      (horizonProcess T) N B)
    (hD : IsLocalBracket (usualFiltration (pairFiltration T) π.toMeasure)
      (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D) :
    IsBracketed (usualFiltration (pairFiltration T) π.toMeasure)
      (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D :=
  have hZ := h.isSemimartingaleDecomposition_sub hX hY
  ⟨hZ.localMartingale, hZ.adapted, hZ.continuous, hZ.zero, hD⟩

/-- The variation up to `T` of a process of finite variation, as a real process. -/
private theorem eVariationOn_eq_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ} (hF : IsFiniteVariationProcess 𝓕 F) (ω : Ω) :
    eVariationOn (F · ω) (Iic T) = ENNReal.ofReal (variationProcess F 0 T ω) := by
  have hI : Icc 0 T = Iic T := by
    ext
    simp
  have hb := hF.boundedVariation ω 0 T (mem_univ _) (mem_univ _)
  rw [univ_inter, hI] at hb
  rw [variationProcess_eq_toReal_eVariationOn_Icc _ zero_le, hI, ENNReal.ofReal_toReal hb]

/-- The three terms of the cost are measurable. -/
private theorem aemeasurable_cost (h : IsBicausalPathCoupling P Q π)
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A)
    (hY : IsSemimartingaleDecomposition (lawFiltration Q) (completedMeasure Q.toMeasure)
      (horizonProcess T) N B)
    (hD : IsLocalBracket (usualFiltration (pairFiltration T) π.toMeasure)
      (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D) :
    Measurable (fun z : HorizonPair T ↦ ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ) ∧
    AEMeasurable (fun z ↦ ENNReal.ofReal (D T z) ^ (1 / 2 : ℝ)) π.toMeasure ∧
    AEMeasurable (fun z ↦ eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T)) π.toMeasure := by
  have hcompl {f : HorizonPair T → ℝ≥0∞}
      (hf : Measurable[completedMeasurableSpace π.toMeasure] f) : AEMeasurable f π.toMeasure :=
    NullMeasurable.aemeasurable fun s hs ↦ hf hs
  have h0 : Measurable (horizonProcess T 0) := (ContinuousMap.measurable_eval _)
  refine ⟨by fun_prop, hcompl ?_, hcompl ?_⟩
  · exact (((hD.adapted T).mono ((usualFiltration (pairFiltration T)
      π.toMeasure).le T)).measurable.ennreal_ofReal).pow_const _
  · have hF := (h.isSemimartingaleDecomposition_sub hX hY).finiteVariation
    have e (z : HorizonPair T) : eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T)
        = ENNReal.ofReal (variationProcess (fun t z ↦ A t z.1 - B t z.2) 0 T z) :=
      eVariationOn_eq_ofReal hF z
    simp only [e]
    exact ((hF.variation.adapted T).mono
      ((usualFiltration (pairFiltration T) π.toMeasure).le T)).measurable.ennreal_ofReal

private theorem ae_of_completed {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'} {p : Ω → Ω'}
    (hp : MeasurePreserving p μ ν) (q : Ω' → Prop) (hq : ∀ᵐ x ∂completedMeasure ν, q x) :
    ∀ᵐ ω ∂completedMeasure μ, q (p ω) :=
  show ∀ᵐ ω ∂μ, q (p ω) from
    hp.quasiMeasurePreserving.ae (show ∀ᵐ x ∂ν, q x from hq)

/-- An inequality between square roots, read on the powers of exponent `1/2` in `ℝ≥0∞`. -/
theorem ofReal_rpow_half_le {x y z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : √x ≤ a * √y + b * √z) :
    ENNReal.ofReal x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal a * ENNReal.ofReal y ^ (1 / 2 : ℝ)
      + ENNReal.ofReal b * ENNReal.ofReal z ^ (1 / 2 : ℝ) := by
  have e (w : ℝ) : ENNReal.ofReal w ^ (1 / 2 : ℝ) = ENNReal.ofReal (√w) := by
    rcases le_total 0 w with hw | hw
    · rw [ENNReal.ofReal_rpow_of_nonneg hw (by norm_num), Real.sqrt_eq_rpow]
    · rw [ENNReal.ofReal_of_nonpos hw, Real.sqrt_eq_zero_of_nonpos hw, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [e, e, e, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))]
  exact ENNReal.ofReal_le_ofReal h

/-- The terms of the moment condition are measurable. -/
private theorem aemeasurable_initial
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A) {D : ℝ≥0 → HorizonPath T → ℝ}
    (hD : IsLocalBracket (lawFiltration P) (completedMeasure P.toMeasure) M D) :
    AEMeasurable (fun ω ↦ ‖horizonProcess T 0 ω‖ₑ + ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)
      + eVariationOn (A · ω) (Iic T)) P.toMeasure := by
  have h0 : Measurable (horizonProcess T 0) := ContinuousMap.measurable_eval _
  have hF := hX.finiteVariation
  have e (ω : HorizonPath T) : eVariationOn (A · ω) (Iic T)
      = ENNReal.ofReal (variationProcess A 0 T ω) := eVariationOn_eq_ofReal hF ω
  simp only [e]
  refine (h0.eNorm.aemeasurable.add ?_).add ?_
  all_goals refine NullMeasurable.aemeasurable fun s hs ↦ ?_
  · exact ((((hD.adapted T).mono
      ((lawFiltration P).le T)).measurable.ennreal_ofReal).pow_const _) hs
  · exact (((hF.variation.adapted T).mono ((lawFiltration P).le T)).measurable.ennreal_ofReal) hs

/-- The sup norm of a path `a + m + (v - v 0)` is at most `|a|`, plus the running maximum of
`m`, plus the variation of `v`. -/
private theorem eNorm_path_le {f : HorizonPath T} {a : ℝ} {m v : ℝ≥0 → ℝ}
    (h : ∀ s (hs : s ≤ T), f ⟨s, zero_le, hs⟩ = a + m s + (v s - v 0)) :
    ‖f‖ₑ ≤ ‖a‖ₑ + runningSup m T + eVariationOn v (Iic T) := by
  set c := ‖a‖ₑ + runningSup m T + eVariationOn v (Iic T) with hc
  rcases eq_or_ne c ∞ with htop | htop
  · exact htop ▸ le_top
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal htop, ContinuousMap.norm_le _
    ENNReal.toReal_nonneg]
  rintro ⟨s, hs⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal htop, ofReal_norm, h s hs.2, hc]
  refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add le_rfl
    (enorm_le_runningSup m hs.2))) ?_)
  rw [← eDist_eq_eNorm_sub]
  exact eVariationOn.edist_le v hs.2 (zero_le (a := T))

/-- The moment condition of a semimartingale law holds for every choice of the parts and of the
bracket. -/
theorem IsSemimartingaleLaw.lintegral_ne_top (hP : IsSemimartingaleLaw P)
    (hX : IsSemimartingaleDecomposition (lawFiltration P)
      (completedMeasure P.toMeasure) (horizonProcess T) M A) {D : ℝ≥0 → HorizonPath T → ℝ}
    (hD : IsLocalBracket (lawFiltration P) (completedMeasure P.toMeasure) M D) :
    ∫⁻ ω, ‖horizonProcess T 0 ω‖ₑ + ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)
      + eVariationOn (A · ω) (Iic T) ∂P.toMeasure ≠ ∞ := by
  obtain ⟨M', A', D', hX', hD', hf⟩ := hP
  have hu := hX.ae_eq_parts hX'
  have hS := sqrt_bracket_le (μ := completedMeasure P.toMeasure)
    ⟨hX.localMartingale, hX.adapted, hX.continuous, hX.zero, hD⟩
    ⟨hX'.localMartingale, hX'.adapted, hX'.continuous, hX'.zero, hD'⟩
    ⟨hX'.localMartingale, hX'.adapted, hX'.continuous, hX'.zero, hD'⟩ (p₀ := id) (p₁ := id)
    (p₂ := id) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (a := 1) (b := 0)
    (hu.mono fun ω h t ↦ by simp [(h t).1]) T
  refine ne_top_of_le_ne_top hf (lintegral_mono_ae ?_)
  filter_upwards [show ∀ᵐ ω ∂P.toMeasure, _ from hu, show ∀ᵐ ω ∂P.toMeasure, _ from hS]
    with ω h1 h2
  have hV : (A · ω) = (A' · ω) := funext fun t ↦ (h1 t).2
  rw [hV]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have := ofReal_rpow_half_le (x := D T ω) (y := D' T ω) (z := D' T ω) zero_le_one le_rfl
    (by simpa only [id_eq, abs_one, abs_zero] using h2)
  simpa only [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero] using this

/-- Under a semimartingale law the sup norm of the path is integrable. -/
theorem IsSemimartingaleLaw.lintegral_enorm_ne_top (hP : IsSemimartingaleLaw P) :
    ∫⁻ ω, ‖ω‖ₑ ∂P.toMeasure ≠ ∞ := by
  obtain ⟨M, A, D, hX, hD, hf⟩ := hP
  have h0 : Measurable (horizonProcess T 0) := ContinuousMap.measurable_eval _
  have hbdg := hD.lintegral_runningSup_rpow_le hX.localMartingale hX.adapted hX.continuous
    hX.zero one_pos T
  simp only [ENNReal.rpow_one, lintegral_completedMeasure] at hbdg
  have mS : AEMeasurable (fun ω ↦ runningSup (fun t ↦ M t ω) T) P.toMeasure := by
    refine aemeasurable_runningSup (fun t ↦ ?_) (.of_forall fun ω ↦ (hX.continuous ω).continuousOn)
    have hm := ((hX.adapted t).mono ((lawFiltration P).le t)).measurable
    exact (NullMeasurable.aemeasurable fun s hs ↦ hm hs).aestronglyMeasurable
  have mD : AEMeasurable (fun ω ↦ ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)) P.toMeasure :=
    NullMeasurable.aemeasurable fun s hs ↦
      (((hD.adapted T).mono ((lawFiltration P).le T)).measurable.ennreal_ofReal.pow_const _) hs
  have hsum : ∫⁻ ω, ‖horizonProcess T 0 ω‖ₑ + ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)
        + eVariationOn (A · ω) (Iic T) ∂P.toMeasure
      = ∫⁻ ω, ‖horizonProcess T 0 ω‖ₑ ∂P.toMeasure
        + ∫⁻ ω, ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ) ∂P.toMeasure
        + ∫⁻ ω, eVariationOn (A · ω) (Iic T) ∂P.toMeasure := by
    rw [lintegral_add_left' (show AEMeasurable (fun ω : HorizonPath T ↦ ‖horizonProcess T 0 ω‖ₑ
        + ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)) P.toMeasure from h0.eNorm.aemeasurable.add mD),
      lintegral_add_left h0.eNorm]
  rw [hsum, ENNReal.add_ne_top, ENNReal.add_ne_top] at hf
  have hle (ω : HorizonPath T) : ‖ω‖ₑ ≤ ‖horizonProcess T 0 ω‖ₑ
      + runningSup (fun t ↦ M t ω) T + eVariationOn (A · ω) (Iic T) := by
    refine eNorm_path_le fun s hs ↦ ?_
    have e : ω ⟨s, zero_le, hs⟩ = horizonProcess T s ω :=
      congrArg ω (Subtype.ext (min_eq_left hs).symm)
    rw [e, hX.eq_add s ω, hX.finiteVariation.zero]
    simp only [sub_zero]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_left' (show AEMeasurable (fun ω : HorizonPath T ↦ ‖horizonProcess T 0 ω‖ₑ
      + runningSup (fun t ↦ M t ω) T) P.toMeasure from h0.eNorm.aemeasurable.add mS),
    lintegral_add_left h0.eNorm]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hf.1.1,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.1.2) hbdg⟩, hf.2⟩

/-! ### Symmetry and finiteness -/

/-- **The distance is symmetric.** -/
theorem semimartingaleDist_comm (P Q : ProbabilityMeasure (HorizonPath T)) :
    semimartingaleDist P Q = semimartingaleDist Q P := by
  have key (P Q : ProbabilityMeasure (HorizonPath T)) :
      semimartingaleDist Q P ≤ semimartingaleDist P Q := by
    refine le_semimartingaleDist fun π h M A hX N B hY D hD ↦ ?_
    have he : (π.map Prod.swap).toMeasure = π.toMeasure.map Prod.swap := π.toMeasure_map
    obtain ⟨D', hD'⟩ := h.swap.exists_isBracketed hY hX
    refine (semimartingaleDist_le h.swap hY hX hD'.bracket).trans ?_
    have hsw : MeasurePreserving Prod.swap π.toMeasure (π.map Prod.swap).toMeasure :=
      ⟨measurable_swap, he.symm⟩
    have hsw' : MeasurePreserving Prod.swap (π.map Prod.swap).toMeasure π.toMeasure := by
      refine ⟨measurable_swap, ?_⟩
      rw [he, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
    have hle := sqrt_bracket_le (μ := completedMeasure (π.map Prod.swap).toMeasure) hD'
      (h.isBracketed hX hY hD) (h.isBracketed hX hY hD) (p₀ := id) (p₁ := Prod.swap)
      (p₂ := Prod.swap) (fun _ h ↦ h) (ae_of_completed hsw') (ae_of_completed hsw') (a := -1)
      (b := 0) (.of_forall fun z t ↦ by simp) T
    obtain ⟨m₀, mD, mV⟩ := aemeasurable_cost h.swap hY hX hD'.bracket
    have hm : AEMeasurable (fun z : HorizonPair T ↦
        ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
          + ENNReal.ofReal (D' T z) ^ (1 / 2 : ℝ)
          + eVariationOn (fun t ↦ B t z.1 - A t z.2) (Iic T))
        (π.toMeasure.map Prod.swap) :=
      he ▸ (m₀.aemeasurable.add mD).add mV
    rw [pathCost, pathCost, he, lintegral_map' hm measurable_swap.aemeasurable]
    refine lintegral_mono_ae ?_
    have hle' : ∀ᵐ z ∂π.toMeasure, √(D' T z.swap) ≤ √(D T z) := by
      have := hsw.quasiMeasurePreserving.ae
        (show ∀ᵐ w ∂(π.map Prod.swap).toMeasure, √(D' T w) ≤ √(D T w.swap) by
          refine Eventually.mono hle fun w hw ↦ ?_
          simpa using hw)
      simpa using this
    filter_upwards [hle'] with z hz
    refine add_le_add (add_le_add (le_of_eq ?_) ?_) (le_of_eq ?_)
    · rw [← eNorm_neg, neg_sub]
      rfl
    · rw [ENNReal.rpow_le_rpow_iff, ENNReal.ofReal_le_ofReal_iff']
      · exact (le_or_gt 0 (D T z)).imp (fun hD0 ↦ (Real.sqrt_le_sqrt_iff hD0).1 hz)
          fun hD0 ↦ (Real.sqrt_eq_zero'.1 (le_antisymm
            (hz.trans_eq (Real.sqrt_eq_zero_of_nonpos hD0.le)) (Real.sqrt_nonneg _)))
      · norm_num
    · unfold eVariationOn
      refine iSup_congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [← edist_neg_neg, neg_sub, neg_sub]
  exact le_antisymm (key Q P) (key P Q)

/-- The product of two laws is a bicausal coupling. -/
theorem isBicausalPathCoupling_prod (P Q : ProbabilityMeasure (HorizonPath T)) :
    IsBicausalPathCoupling P Q ⟨P.toMeasure.prod Q.toMeasure, inferInstance⟩ := by
  refine ⟨by simp, by simp, isCausalCoupling_prod _ _, ?_⟩
  have key (ρ : Measure (HorizonPair T)) [IsFiniteMeasure ρ]
      (hρ : ρ = Q.toMeasure.prod P.toMeasure) : IsPathCausal ρ := by
    subst hρ
    exact isCausalCoupling_prod _ _
  exact key ((P.toMeasure.prod Q.toMeasure).map Prod.swap) Measure.prod_swap

/-- **The distance of semimartingale laws is finite.** -/
theorem semimartingaleDist_ne_top (hP : IsSemimartingaleLaw P) (hQ : IsSemimartingaleLaw Q) :
    semimartingaleDist P Q ≠ ∞ := by
  obtain ⟨M, A, DM, hX, hDM, hfP⟩ := hP
  obtain ⟨N, B, DN, hY, hDN, hfQ⟩ := hQ
  have h := isBicausalPathCoupling_prod P Q
  set π : ProbabilityMeasure (HorizonPair T) := ⟨P.toMeasure.prod Q.toMeasure, inferInstance⟩
  obtain ⟨D, hD⟩ := h.exists_isBracketed hX hY
  refine ne_top_of_le_ne_top ?_ (semimartingaleDist_le h hX hY hD.bracket)
  have h₁ : MeasurePreserving Prod.fst π.toMeasure P.toMeasure := ⟨measurable_fst, h.fst_eq⟩
  have h₂ : MeasurePreserving Prod.snd π.toMeasure Q.toMeasure := ⟨measurable_snd, h.snd_eq⟩
  have hle := sqrt_bracket_le (μ := completedMeasure π.toMeasure) hD
    ⟨hX.localMartingale, hX.adapted, hX.continuous, hX.zero, hDM⟩
    ⟨hY.localMartingale, hY.adapted, hY.continuous, hY.zero, hDN⟩ (p₀ := id) (p₁ := Prod.fst)
    (p₂ := Prod.snd) (fun _ h ↦ h) (ae_of_completed h₁) (ae_of_completed h₂) (a := 1) (b := -1)
    (.of_forall fun z t ↦ by simp [sub_eq_add_neg]) T
  set f : HorizonPath T → ℝ≥0∞ := fun ω ↦ ‖horizonProcess T 0 ω‖ₑ
    + ENNReal.ofReal (DM T ω) ^ (1 / 2 : ℝ) + eVariationOn (A · ω) (Iic T)
  set g : HorizonPath T → ℝ≥0∞ := fun ω ↦ ‖horizonProcess T 0 ω‖ₑ
    + ENNReal.ofReal (DN T ω) ^ (1 / 2 : ℝ) + eVariationOn (B · ω) (Iic T)
  have hf := aemeasurable_initial hX hDM
  have hg := aemeasurable_initial hY hDN
  have hint : ∫⁻ z, f z.1 + g z.2 ∂π.toMeasure = ∫⁻ x, f x ∂P.toMeasure
      + ∫⁻ y, g y ∂Q.toMeasure := by
    have hf₁ : AEMeasurable (fun z : HorizonPair T ↦ f z.1) π.toMeasure :=
      hf.comp_quasiMeasurePreserving h₁.quasiMeasurePreserving
    rw [lintegral_add_left' hf₁, ← h₁.map_eq, ← h₂.map_eq,
      lintegral_map' (h₁.map_eq.symm ▸ hf) measurable_fst.aemeasurable,
      lintegral_map' (h₂.map_eq.symm ▸ hg) measurable_snd.aemeasurable]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfP, hfQ⟩) (le_trans ?_ hint.le)
  refine lintegral_mono_ae ?_
  have hle' : ∀ᵐ z ∂π.toMeasure, √(D T z) ≤ √(DM T z.1) + √(DN T z.2) := by
    refine Eventually.mono (show ∀ᵐ z ∂π.toMeasure, _ from hle) fun z hz ↦ ?_
    simpa using hz
  filter_upwards [hle'] with z hz
  have h0 : ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
      ≤ ‖horizonProcess T 0 z.1‖ₑ + ‖horizonProcess T 0 z.2‖ₑ := eNorm_sub_le
  have hV : eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T)
      ≤ eVariationOn (A · z.1) (Iic T) + eVariationOn (B · z.2) (Iic T) := by
    have e : eVariationOn (fun t ↦ -B t z.2) (Iic T) = eVariationOn (B · z.2) (Iic T) := by
      unfold eVariationOn
      simp only [edist_neg_neg]
    simp only [sub_eq_add_neg, ← e]
    exact eVariationOn_add_le _ _ _
  have hS : ENNReal.ofReal (D T z) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (DM T z.1) ^ (1 / 2 : ℝ)
      + ENNReal.ofReal (DN T z.2) ^ (1 / 2 : ℝ) := by
    have := ofReal_rpow_half_le (x := D T z) (y := DM T z.1) (z := DN T z.2) zero_le_one zero_le_one
      (by simpa only [one_mul] using hz)
    simpa only [ENNReal.ofReal_one, one_mul] using this
  refine (add_le_add (add_le_add h0 hS) hV).trans_eq ?_
  simp only [f, g]
  ac_rfl

/-! ### Distance zero -/

private theorem eNorm_sub_le_cost
    (hX : IsSemimartingaleDecomposition (lawFiltration P) (completedMeasure P.toMeasure)
      (horizonProcess T) M A)
    (hY : IsSemimartingaleDecomposition (lawFiltration Q) (completedMeasure Q.toMeasure)
      (horizonProcess T) N B) (z : HorizonPair T) :
    ‖z.1 - z.2‖ₑ ≤ ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
      + runningSup (fun t ↦ M t z.1 - N t z.2) T
      + eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T) := by
  refine eNorm_path_le fun s hs ↦ ?_
  have e (x : HorizonPath T) : x ⟨s, zero_le, hs⟩ = horizonProcess T s x :=
    congrArg x (Subtype.ext (min_eq_left hs).symm)
  rw [ContinuousMap.sub_apply, e, e, hX.eq_add s z.1, hY.eq_add s z.2,
    hX.finiteVariation.zero, hY.finiteVariation.zero]
  ring

/-- The adapted distance bounds the Wasserstein distance for the sup norm, up to the factor
`bdgConst 1 = 16` of the Burkholder-Davis-Gundy inequality. -/
theorem transportCost_le_semimartingaleDist (P Q : ProbabilityMeasure (HorizonPath T)) :
    transportCost (fun x y : HorizonPath T ↦ edist x y) P.toMeasure Q.toMeasure
      ≤ bdgConst 1 * semimartingaleDist P Q := by
  have hc1 : (1 : ℝ≥0) ≤ bdgConst 1 := NNReal.one_le_rpow one_le_two (by norm_num)
  have hc0 : (bdgConst 1 : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hc1).ne'
  refine (ENNReal.div_le_iff_le_mul (.inl hc0) (.inl ENNReal.coe_ne_top)).1
    (le_semimartingaleDist fun π h M A hX N B hY D hD ↦ ?_) |>.trans_eq (mul_comm _ _)
  refine (ENNReal.div_le_iff_le_mul (.inl hc0) (.inl ENNReal.coe_ne_top)).2 ?_
  rw [mul_comm]
  refine (transportCost_le h.fst_eq h.snd_eq).trans ?_
  have hZ := h.isSemimartingaleDecomposition_sub hX hY
  have hbdg := hD.lintegral_runningSup_rpow_le hZ.localMartingale hZ.adapted hZ.continuous
    hZ.zero one_pos T
  simp only [ENNReal.rpow_one, lintegral_completedMeasure] at hbdg
  obtain ⟨m₀, mD, mV⟩ := aemeasurable_cost h hX hY hD
  have mS : AEMeasurable (fun z : HorizonPair T ↦ runningSup (fun t ↦ M t z.1 - N t z.2) T)
      π.toMeasure := by
    refine aemeasurable_runningSup (fun t ↦ ?_) (.of_forall fun z ↦ (hZ.continuous z).continuousOn)
    have hm := ((hZ.adapted t).mono
      ((usualFiltration (pairFiltration T) π.toMeasure).le t)).measurable
    exact (NullMeasurable.aemeasurable fun s hs ↦ hm hs).aestronglyMeasurable
  have h1 : (1 : ℝ≥0∞) ≤ bdgConst 1 := by exact_mod_cast hc1
  calc ∫⁻ z, edist z.1 z.2 ∂π.toMeasure
      ≤ ∫⁻ z, ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
          + runningSup (fun t ↦ M t z.1 - N t z.2) T
          + eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T) ∂π.toMeasure :=
        lintegral_mono fun z ↦ (eDist_eq_eNorm_sub _ _).trans_le (eNorm_sub_le_cost hX hY z)
    _ = ∫⁻ z, ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ ∂π.toMeasure
          + ∫⁻ z, runningSup (fun t ↦ M t z.1 - N t z.2) T ∂π.toMeasure
          + ∫⁻ z, eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T) ∂π.toMeasure := by
        rw [lintegral_add_left' (show AEMeasurable (fun z : HorizonPair T ↦
            ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
              + runningSup (fun t ↦ M t z.1 - N t z.2) T) π.toMeasure from
            m₀.aemeasurable.add mS), lintegral_add_left m₀]
    _ ≤ bdgConst 1 * ∫⁻ z, ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ ∂π.toMeasure
          + bdgConst 1 * ∫⁻ z, ENNReal.ofReal (D T z) ^ (1 / 2 : ℝ) ∂π.toMeasure
          + bdgConst 1 * ∫⁻ z, eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T) ∂π.toMeasure :=
        add_le_add (add_le_add (le_mul_of_one_le_left' h1) hbdg) (le_mul_of_one_le_left' h1)
    _ = bdgConst 1 * pathCost π.toMeasure A B D := by
        rw [pathCost, lintegral_add_left' (show AEMeasurable (fun z : HorizonPair T ↦
            ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
              + ENNReal.ofReal (D T z) ^ (1 / 2 : ℝ)) π.toMeasure from m₀.aemeasurable.add mD),
          lintegral_add_left m₀, mul_add, mul_add]

/-- A semimartingale law is at distance zero from itself. -/
theorem semimartingaleDist_self (hP : IsSemimartingaleLaw P) : semimartingaleDist P P = 0 := by
  obtain ⟨M, A, DM, hX, -, -⟩ := hP
  have hm : Measurable fun x : HorizonPath T ↦ (x, x) := by fun_prop
  set π : ProbabilityMeasure (HorizonPair T) := P.map fun x ↦ (x, x) with hπdef
  have hπ : π.toMeasure = P.toMeasure.map fun x ↦ (x, x) := P.toMeasure_map
  have hs : π.toMeasure.map Prod.swap = π.toMeasure := by
    rw [hπ, Measure.map_map measurable_swap hm]
    rfl
  have hfst : π.toMeasure.fst = P.toMeasure := by
    rw [hπ]
    exact (Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id
  have hsnd : π.toMeasure.snd = P.toMeasure := by
    rw [hπ]
    exact (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id
  have hc : IsPathCausal π.toMeasure := by
    have key (ρ : Measure (HorizonPair T)) [IsFiniteMeasure ρ]
        (hρ : ρ = P.toMeasure.map fun x ↦ (x, x)) : IsPathCausal ρ := by
      subst hρ
      exact isCausalCoupling_diag _
    exact key _ hπ
  have h : IsBicausalPathCoupling P P π := ⟨hfst, hsnd, hc, by simpa only [hs] using hc⟩
  obtain ⟨D, hD⟩ := h.exists_isBracketed hX hX
  have hdiag : ∀ᵐ z ∂π.toMeasure, z.1 = z.2 := by
    rw [hπ]
    exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2
      (.of_forall fun _ ↦ rfl)
  have h0 := sqrt_bracket_le (μ := completedMeasure π.toMeasure) hD hD hD (p₀ := id) (p₁ := id)
    (p₂ := id) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (a := 0) (b := 0)
    (show ∀ᵐ z ∂π.toMeasure, ∀ t, M t z.1 - M t z.2 = 0 * (M t z.1 - M t z.2)
        + 0 * (M t z.1 - M t z.2) from hdiag.mono fun z hz t ↦ by simp [hz]) T
  refine le_antisymm ((semimartingaleDist_le h hX hX hD.bracket).trans_eq ?_) zero_le
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hdiag, show ∀ᵐ z ∂π.toMeasure, _ from h0] with z hz hz0
  simp only [id_eq, abs_zero, zero_mul, add_zero] at hz0
  have hD0 : D T z ≤ 0 := Real.sqrt_eq_zero'.1 (le_antisymm hz0 (Real.sqrt_nonneg _))
  have hV : eVariationOn (fun t ↦ A t z.1 - A t z.2) (Iic T) = 0 :=
    eVariationOn.constant_on <| by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
      simp [hz]
  rw [hV, hz, ENNReal.ofReal_of_nonpos hD0, ENNReal.zero_rpow_of_pos (by norm_num)]
  simp

/-- Two laws of paths at distance zero are equal. -/
theorem eq_of_semimartingaleDist_eq_zero (h : semimartingaleDist P Q = 0) : P = Q := by
  have hc : Continuous fun z : HorizonPair T ↦ edist z.1 z.2 := by fun_prop
  obtain ⟨π, h₁, h₂, h₃⟩ := exists_lintegral_eq_transportCost (μ := P.toMeasure)
    (c := fun x y : HorizonPath T ↦ edist x y) (ν := Q.toMeasure) hc.measurable
    (fun x ↦ (hc.comp
      (by fun_prop : Continuous fun y : HorizonPath T ↦ (x, y))).lowerSemicontinuous)
  have h0 := transportCost_le_semimartingaleDist P Q
  rw [h, mul_zero, ← h₃, nonpos_iff_eq_zero, lintegral_eq_zero_iff hc.measurable] at h0
  have he : Prod.fst =ᵐ[π] Prod.snd := h0.mono fun z hz ↦ edist_eq_zero.1 hz
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [← h₁, ← h₂]
  exact Measure.map_congr he

/-- **Semimartingale laws at distance zero are equal**, and conversely. -/
theorem semimartingaleDist_eq_zero_iff (hP : IsSemimartingaleLaw P) :
    semimartingaleDist P Q = 0 ↔ P = Q :=
  ⟨eq_of_semimartingaleDist_eq_zero, fun h ↦ h ▸ semimartingaleDist_self hP⟩

/-! ### The triangle inequality -/

/-- **The triangle inequality**: two bicausal couplings are glued along the common path, and
brackets, being limits of sums of squares, satisfy Minkowski's inequality. -/
theorem semimartingaleDist_triangle (P Q R : ProbabilityMeasure (HorizonPath T)) :
    semimartingaleDist P R ≤ semimartingaleDist P Q + semimartingaleDist Q R := by
  rw [← tsub_le_iff_right]
  refine le_semimartingaleDist fun π₁ h₁ M A hX N B hY D₁ hD₁ ↦ ?_
  rw [tsub_le_iff_tsub_le]
  refine le_semimartingaleDist fun π₂ h₂ M' A' hX' N' B' hY' D₂ hD₂ ↦ ?_
  rw [tsub_le_iff_left]
  obtain ⟨μ₃, _, Λ, _, g, p₁₂, p₂₃, p₁₃⟩ := h₁.isBicausal.exists_glue h₂.isBicausal
  set π₃ : ProbabilityMeasure (HorizonPair T) := ⟨μ₃, inferInstance⟩
  have h₃ : IsBicausalPathCoupling P R π₃ := ⟨g.fst_eq, g.snd_eq, g.causal, g.causal_swap⟩
  replace p₁₃ : MeasurePreserving Prod.snd Λ π₃.toMeasure := p₁₃
  obtain ⟨D₃, hD₃⟩ := h₃.exists_isBracketed hX hY'
  refine (semimartingaleDist_le h₃ hX hY' hD₃.bracket).trans ?_
  have hQ : ∀ᵐ w ∂Λ, ∀ t, N t w.1 = M' t w.1 ∧ B t w.1 = A' t w.1 := by
    have h : ∀ᵐ y ∂Q.toMeasure, ∀ t, N t y = M' t y ∧ B t y = A' t y := hY.ae_eq_parts hX'
    have hp : MeasurePreserving Prod.fst Λ Q.toMeasure := by
      have h := (show MeasurePreserving Prod.fst π₂.toMeasure Q.toMeasure from
        ⟨measurable_fst, h₂.fst_eq⟩).comp p₂₃
      exact h
    exact hp.quasiMeasurePreserving.ae h
  have hS := sqrt_bracket_le (μ := completedMeasure Λ) hD₃ (h₁.isBracketed hX hY hD₁)
    (h₂.isBracketed hX' hY' hD₂) (p₀ := Prod.snd) (p₁ := fun w ↦ (w.2.1, w.1))
    (p₂ := fun w ↦ (w.1, w.2.2)) (ae_of_completed p₁₃) (ae_of_completed p₁₂)
    (ae_of_completed p₂₃) (a := 1) (b := 1)
    (show ∀ᵐ w ∂Λ, ∀ t, M t w.2.1 - N' t w.2.2 = 1 * (M t w.2.1 - N t w.1)
        + 1 * (M' t w.1 - N' t w.2.2) from hQ.mono fun w hw t ↦ by rw [(hw t).1]; ring) T
  obtain ⟨a₀, aD, aV⟩ := aemeasurable_cost h₁ hX hY hD₁
  obtain ⟨b₀, bD, bV⟩ := aemeasurable_cost h₂ hX' hY' hD₂
  obtain ⟨c₀, cD, cV⟩ := aemeasurable_cost h₃ hX hY' hD₃.bracket
  have hf : AEMeasurable (fun z ↦ ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
      + ENNReal.ofReal (D₁ T z) ^ (1 / 2 : ℝ)
      + eVariationOn (fun t ↦ A t z.1 - B t z.2) (Iic T)) π₁.toMeasure :=
    (a₀.aemeasurable.add aD).add aV
  have hg : AEMeasurable (fun z ↦ ‖horizonProcess T 0 z.1 - horizonProcess T 0 z.2‖ₑ
      + ENNReal.ofReal (D₂ T z) ^ (1 / 2 : ℝ)
      + eVariationOn (fun t ↦ A' t z.1 - B' t z.2) (Iic T)) π₂.toMeasure :=
    (b₀.aemeasurable.add bD).add bV
  rw [pathCost, pathCost, pathCost, ← p₁₂.map_eq, ← p₂₃.map_eq, ← p₁₃.map_eq,
    lintegral_map' (p₁₂.map_eq.symm ▸ hf) p₁₂.aemeasurable,
    lintegral_map' (p₂₃.map_eq.symm ▸ hg) p₂₃.aemeasurable,
    lintegral_map' (p₁₃.map_eq.symm ▸ (c₀.aemeasurable.add cD).add cV) p₁₃.aemeasurable]
  have hf' : AEMeasurable (fun w : HorizonPath T × HorizonPair T ↦
      ‖horizonProcess T 0 w.2.1 - horizonProcess T 0 w.1‖ₑ
      + ENNReal.ofReal (D₁ T (w.2.1, w.1)) ^ (1 / 2 : ℝ)
      + eVariationOn (fun t ↦ A t w.2.1 - B t w.1) (Iic T)) Λ :=
    hf.comp_quasiMeasurePreserving p₁₂.quasiMeasurePreserving
  refine le_trans ?_ (lintegral_add_left' hf' _).le
  refine lintegral_mono_ae ?_
  filter_upwards [hQ, show ∀ᵐ w ∂Λ, _ from hS] with w hw hw'
  have h0 : ‖horizonProcess T 0 w.2.1 - horizonProcess T 0 w.2.2‖ₑ
      ≤ ‖horizonProcess T 0 w.2.1 - horizonProcess T 0 w.1‖ₑ
        + ‖horizonProcess T 0 w.1 - horizonProcess T 0 w.2.2‖ₑ := by
    simp only [← eDist_eq_eNorm_sub]
    exact edist_triangle _ _ _
  have hD : ENNReal.ofReal (D₃ T w.2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (D₁ T (w.2.1, w.1)) ^ (1 / 2 : ℝ)
        + ENNReal.ofReal (D₂ T (w.1, w.2.2)) ^ (1 / 2 : ℝ) := by
    have := ofReal_rpow_half_le (x := D₃ T w.2) (y := D₁ T (w.2.1, w.1))
      (z := D₂ T (w.1, w.2.2)) zero_le_one zero_le_one (by simpa only [abs_one] using hw')
    simpa only [ENNReal.ofReal_one, one_mul] using this
  have hV : eVariationOn (fun t ↦ A t w.2.1 - B' t w.2.2) (Iic T)
      ≤ eVariationOn (fun t ↦ A t w.2.1 - B t w.1) (Iic T)
        + eVariationOn (fun t ↦ A' t w.1 - B' t w.2.2) (Iic T) := by
    have e : (fun t ↦ A t w.2.1 - B' t w.2.2)
        = fun t ↦ (A t w.2.1 - B t w.1) + (A' t w.1 - B' t w.2.2) := by
      funext t
      rw [(hw t).2]
      ring
    rw [e]
    exact eVariationOn_add_le _ _ _
  refine (add_le_add (add_le_add h0 hD) hV).trans_eq ?_
  ac_rfl

/-- The semimartingale laws, with the adapted distance, form a metric space. It is not an instance,
since these laws also carry the weak topology. -/
@[reducible]
noncomputable def semimartingaleMetricSpace (T : ℝ≥0) :
    MetricSpace {P : ProbabilityMeasure (HorizonPath T) // IsSemimartingaleLaw P} where
  dist P Q := (semimartingaleDist P.1 Q.1).toReal
  dist_self P := by rw [semimartingaleDist_self P.2, ENNReal.toReal_zero]
  dist_comm P Q := by rw [semimartingaleDist_comm]
  dist_triangle P Q R := ENNReal.toReal_le_add (semimartingaleDist_triangle _ _ _)
    (semimartingaleDist_ne_top P.2 Q.2) (semimartingaleDist_ne_top Q.2 R.2)
  eq_of_dist_eq_zero {P Q} h := Subtype.ext <| (semimartingaleDist_eq_zero_iff P.2).1 <|
    ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (semimartingaleDist_ne_top P.2 Q.2)

end MathFinLib
