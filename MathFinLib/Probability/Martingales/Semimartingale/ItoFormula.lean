/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.PathwiseIto
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation

/-!
# Itô's formula for processes with jumps

Let `P` be a finite measure and `X i` finitely many adapted càdlàg processes, each with an integral
operator `I i`, and let `L i j` be an integral operator of the covariation `[Xᵢ, Xⱼ]`. Let
`f (s, y)` be once continuously differentiable in the time and twice in the space variable. Then,
almost surely for all times `t` at once,

`f (t, X_t) = f (0, X_0) + ∫₀ᵗ ∂ₛf (s, X_s) ds + ∑ᵢ ∫ ∂ᵢf (s, X_{s-}) dXᵢ`
`+ ½ ∑ᵢⱼ ∫ ∂ᵢⱼf (s, X_{s-}) d[Xᵢ, Xⱼ] + ∑_{0 < s ≤ t} R_s`,

where `R_s` is the remainder of Taylor's formula of second order for the step from `X_{s-}` to
`X_s`. The sum converges absolutely. If `L i j` belongs to the continuous part `[Xᵢ, Xⱼ]ᶜ`, then
`R_s` is the remainder of first order.

The formula is Föllmer's formula for almost every path. The sums of the products of the increments
converge to the covariations uniformly on bounded time intervals in probability, so there is one
sequence of grids along which almost every path has a quadratic covariation. Along the same grids
the left-point sums converge to the integrals `∫ ∂ᵢf (s, X_{s-}) dXᵢ`.

* No decomposition of `X i` is used, only the operators. They are hypotheses. For semimartingales on
  a complete filtration they exist (`IsSemimartingale.exists_isIntegralOperator`,
  `exists_isIntegralOperator_covariation`).
* The integrands `∂ᵢf (s, X_{s-})` and `∂ᵢⱼf (s, X_{s-})` are predictable and locally bounded.
  This is proved, in `isPredictable_isLocallyBounded_comp_leftVector`, and not assumed. The proof
  uses only that `X i` is adapted with càdlàg paths, so the filtration need not be complete or
  right-continuous. The bounding times are those at which the running supremum of the adapted càdlàg
  process `∂ᵢf (s, X_s)` reaches a level. Such a time is a stopping time of any filtration to which
  the process is adapted, although the hitting time of an open set need not be.
* `f` may be given up to a time `T` and on an open set `D` only. Then every path and its left limits
  must stay in `D`. It is not enough that the paths do: if a path in `D = (0, ∞)` jumps from the
  left limit `0` to `1`, the formula needs `f` at `0`, where for example the logarithm has no limit.

## Main definitions

* `leftVector`: the left limits of finitely many processes.
* `covariationContinuousPart`: the covariation without the products of the jumps.

## Main results

* `isPredictable_isLocallyBounded_comp_leftVector`: a continuous function of the left limits is an
  admissible integrand.
* `ito_formula_cadlag`: Itô's formula in time and space on an open set, up to a time `T`.
* `ito_formula_cadlag_continuousPart`: the same with the continuous part of the covariation.
* `ito_formula_cadlag_time_real`: this form for one process, with named derivatives of the function.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II,
  section 7
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I, §4e
* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981]

## Tags

Itô formula, semimartingale, jumps, càdlàg process, quadratic covariation, stochastic integral,
MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ### Left limits of several processes and the continuous part of the covariation -/

/-- The vector of the left limits of several processes, as a function of time and state. -/
noncomputable def leftVector {ι : Type*} (X : ι → ℝ≥0 → Ω → ℝ) (z : ℝ≥0 × Ω) : ι → ℝ :=
  fun i ↦ leftProcess (X i) z

/-- The **continuous part** `[X, Y]ᶜ` of the covariation: `[X, Y]_t` without the sum of the products
`ΔX_s ΔY_s` of the jumps at the times in `(0, t]`. The sum converges absolutely for almost every
`ω`, when `X` and `Y` are adapted càdlàg processes with integral operators for a finite measure.
Where it does not converge, Lean's sum is `0`. -/
noncomputable def covariationContinuousPart (I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  covariation I J X Y t ω - ∑' s : Ioc 0 t,
    (X s ω - leftProcess X (s, ω)) * (Y s ω - leftProcess Y (s, ω))

/-! ### Functions of finitely many processes -/

section Vector

variable {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {D : Set (ι → ℝ)} {T : ℝ≥0} {ω : Ω}

/-- A path with finitely many càdlàg coordinates is càdlàg, and its left limits are the vector of
the left limits. -/
theorem isCadlag_vector [Finite ι] (hXc : ∀ i, IsCadlag (X i · ω)) :
    IsCadlag (fun s ↦ (X · s ω)) ∧ ∀ s, leftLim (fun s ↦ (X · s ω)) s = leftVector X (s, ω) := by
  have := Fintype.ofFinite ι
  have h : IsCadlag (fun s ↦ (X · s ω)) := isCadlag_iff_coord.2 hXc
  exact ⟨h, fun s ↦ funext fun i ↦ (leftLim_coord h i s).symm⟩

/-- **A continuous function of time and of càdlàg processes.** Let `φ` be continuous for the space
variable in `D`, and let finitely many adapted càdlàg processes and their left limits stay in `D`.
Then `φ (s, X_s)` is adapted and càdlàg, and its left limits are `φ (s, X_{s-})`. -/
theorem stronglyAdapted_isCadlag_comp [Finite ι] (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω)) (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D)
    {φ : ℝ≥0 × (ι → ℝ) → ℝ} (hφ : ContinuousOn φ (univ ×ˢ D)) :
    StronglyAdapted 𝓕 (fun s ω ↦ φ (s, (X · s ω))) ∧ (∀ ω, IsCadlag fun s ↦ φ (s, (X · s ω))) ∧
      leftProcess (fun s ω ↦ φ (s, (X · s ω))) = fun z ↦ φ (z.1, leftVector X z) := by
  have := Fintype.ofFinite ι
  have h (ω : Ω) := isCadlag_comp_of_continuousOn (isCadlag_vector fun i ↦ hXc i ω).1
    (fun s ↦ ⟨(hXD s ω).1, by simpa only [(isCadlag_vector fun i ↦ hXc i ω).2] using (hXD s ω).2⟩)
    hφ
  refine ⟨fun s ↦ ?_, fun ω ↦ (h ω).1, funext fun z ↦ ?_⟩
  · let : MeasurableSpace Ω := 𝓕 s
    have h1 : Continuous fun y : D ↦ φ (s, (y : ι → ℝ)) :=
      hφ.comp_continuous (by fun_prop) fun y ↦ ⟨mem_univ _, y.2⟩
    have h2 : Measurable fun ω ↦ (⟨(X · s ω), (hXD s ω).1⟩ : D) :=
      (measurable_pi_iff.2 fun i ↦ (hX i s).measurable).subtype_mk
    exact (h1.measurable.comp h2).stronglyMeasurable
  · exact ((h z.2).2 z.1).trans (by rw [(isCadlag_vector fun i ↦ hXc i z.2).2])

/-- **A continuous function of time and of the left limits is an admissible integrand.** Let `φ` be
continuous for the space variable in `D`, and let finitely many adapted càdlàg processes and their
left limits stay in `D`. Then `φ (s, X_{s-})` is predictable and locally bounded. The filtration
need not be complete or right-continuous. -/
theorem isPredictable_isLocallyBounded_comp_leftVector [Finite ι]
    (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D)
    {φ : ℝ≥0 × (ι → ℝ) → ℝ} (hφ : ContinuousOn φ (univ ×ˢ D)) :
    StronglyMeasurable[𝓕.predictable] (fun z ↦ φ (z.1, leftVector X z)) ∧
      IsLocallyBounded 𝓕 P fun z ↦ φ (z.1, leftVector X z) := by
  obtain ⟨h1, h2, h3⟩ := stronglyAdapted_isCadlag_comp hX hXc hXD hφ
  exact h3 ▸ ⟨stronglyMeasurable_leftProcess h1 h2, isLocallyBounded_leftProcess h1 h2⟩

/-! ### The formula up to a fixed time -/

variable [Fintype ι] [DecidableEq ι] {I : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {L : ι → ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {f f_t : ℝ × (ι → ℝ) → ℝ}

/-- The convergence that the pathwise formula needs, along one sequence of grids for almost every
path. The processes `W i j` are those of the second-order term. -/
private lemma ae_exists_grid [IsFiniteMeasure P]
    (hI : ∀ i, IsIntegralOperator 𝓕 P (X i) (I i)) (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω)) {W : ι → ι → ℝ≥0 → Ω → ℝ}
    (hL : ∀ i j, IsIntegralOperator 𝓕 P (W i j) (L i j)) (hf : IsC12On f f_t D T)
    (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) :
    ∀ᵐ ω ∂P, ∃ (g : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ), IsGridSequence g n ∧
      HasCovariationAlong g n T (fun s ↦ (X · s ω))
        (fun i j s ↦ covariation (I i) (I j) (X i) (X j) s ω) ∧
      (∀ t ≤ T, Tendsto (fun m ↦ ∑ i, pathLeftSum
        (fun s ↦ pd (fun y ↦ f (s, y)) i (X · s ω)) (X i · ω) (g m) (n m) t) atTop
        (𝓝 (∑ i, I i (fun z ↦ pd (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i (leftVector X z)) t ω))) ∧
      ∀ i j, ∀ t ≤ T, ∀ μ : VectorMeasure ℝ≥0 ℝ, IsFiniteMeasure μ.variation →
        (∀ s ≤ t, μ (Ioc 0 s) = W i j s ω - W i j 0 ω) →
        ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i j (leftLim (fun s ↦ (X · s ω)) s) ∂•μ
          = L i j (fun z ↦ pd2 (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i j (leftVector X z)) t ω := by
  have h1 (i : ι) := stronglyAdapted_isCadlag_comp hX hXc hXD
    (continuousOn_clamp (hf.continuousOn_pd i))
  have h2 (i j : ι) := stronglyAdapted_isCadlag_comp hX hXc hXD
    (continuousOn_clamp (hf.continuousOn_pd2 i j))
  have hg := isGridSequence_dyadic
  set g : ℕ → ℕ → ℝ≥0 := fun m i ↦ i / 2 ^ m
  set n : ℕ → ℕ := fun m ↦ m * 2 ^ m
  obtain ⟨φ₁, hφ₁, hA⟩ := exists_subseq_ae_tendsto_of_tendstoUcp fun i ↦
    (hI i).tendstoUcp_leftSum (h1 i).1 (h1 i).2.1 hg
  obtain ⟨φ₂, hφ₂, hB⟩ := exists_subseq_ae_tendsto_of_tendstoUcp fun p : ι × ι ↦
    (tendstoUcp_productSum (hI p.1) (hI p.2) (hX _) (hXc _) (hX _) (hXc _) hg).comp
      hφ₁.tendsto_atTop
  obtain ⟨φ₃, hφ₃, hC⟩ := exists_subseq_ae_tendsto_of_tendstoUcp fun p : ι × ι ↦
    ((hL p.1 p.2).tendstoUcp_leftSum (h2 p.1 p.2).1 (h2 p.1 p.2).2.1 hg).comp
      (hφ₁.comp hφ₂).tendsto_atTop
  have hφ₂₃ := (hφ₂.comp hφ₃).tendsto_atTop
  have hg' := hg.comp (hφ₁.tendsto_atTop.comp hφ₂₃)
  filter_upwards [hA, hB, hC] with ω hA hB hC
  refine ⟨_, _, hg', ⟨fun i j s _ ↦ (hB (i, j) s).comp hφ₃.tendsto_atTop, fun i ↦ ?_⟩,
    fun t ht ↦ ?_, fun i j t ht μ hμ hμW ↦ ?_⟩
  · exact (isCadlag_covariation (hI i) (hI i) (hX i) (hXc i) (hX i) (hXc i)
      ω).isRightContinuous.isRightContinuousOn
  · refine tendsto_finsetSum _ fun i _ ↦ ?_
    have h3 := (hA i t).comp hφ₂₃
    rw [(h1 i).2.2] at h3
    refine h3.congr fun m ↦ pathLeftSum_congr
      (y := fun s ↦ pd (fun y ↦ f ((min s T : ℝ≥0), y)) i (X · s ω)) (hg'.mono m) (fun s hs ↦ ?_) _
    rw [min_eq_left (hs.trans ht)]
  · have h3 := hC (i, j) t
    rw [(h2 i j).2.2] at h3
    refine tendsto_nhds_unique ?_ h3
    have h4 := hg'.tendsto_pathLeftSum ((h2 i j).2.1 ω) hμW
    refine Eq.mp (congrArg (fun a ↦ Tendsto _ atTop (𝓝 a))
      (VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_)) h4
    refine (congrFun (h2 i j).2.2 (s, ω)).trans ?_
    rw [(isCadlag_vector fun i ↦ hXc i ω).2]
    simp only [min_eq_left (hs.2.trans ht)]

/-- **Itô's formula in time and space for processes with jumps, on an open set, up to a time `T`.**
Let `P` be a finite measure, let `X i` be finitely many adapted càdlàg processes with integral
operators `I i`, and let `L i j` be an integral operator of the covariation `[Xᵢ, Xⱼ]`. Let the
paths and their left limits stay in the open set `D`, and let `f (s, y)` be once continuously
differentiable in `s` and twice in `y`, for `s` in `[0, T]` and `y` in `D`. Then almost surely, for
all `t ≤ T` at once,
`f (t, X_t) = f (0, X_0) + ∫₀ᵗ ∂ₛf (s, X_s) ds + ∑ᵢ ∫ ∂ᵢf (s, X_{s-}) dXᵢ`
`+ ½ ∑ᵢⱼ ∫ ∂ᵢⱼf (s, X_{s-}) d[Xᵢ, Xⱼ] + ∑_{0 < s ≤ t} R_s`,
where `R_s` is the remainder of Taylor's formula of second order for the step from `X_{s-}` to
`X_s`. The sum over the jumps converges absolutely. The integrands are written with the time
`min s T`, because nothing is known about `f` after the time `T`. They are predictable and locally
bounded by `isPredictable_isLocallyBounded_comp_leftVector`, for every filtration. -/
theorem ito_formula_cadlag [IsFiniteMeasure P]
    (hI : ∀ i, IsIntegralOperator 𝓕 P (X i) (I i)) (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hL : ∀ i j, IsIntegralOperator 𝓕 P (covariation (I i) (I j) (X i) (X j)) (L i j))
    (hD : IsOpen D) (hf : IsC12On f f_t D T)
    (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Summable (fun s : Ioc 0 t ↦
        taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftVector X (s, ω)) (X · s ω)) ∧
      f (t, (X · t ω)) = f (0, (X · 0 ω)) + ∫ s in Ioc 0 t, f_t (s, (X · s ω)) ∂timeMeasure
        + ∑ i, I i (fun z ↦ pd (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i (leftVector X z)) t ω
        + (1 / 2) * ∑ i, ∑ j,
          L i j (fun z ↦ pd2 (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i j (leftVector X z)) t ω
        + ∑' s : Ioc 0 t,
          taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftVector X (s, ω)) (X · s ω) := by
  filter_upwards [ae_exists_grid hI hX hXc hL hf hXD] with ω ⟨g, n, hg, h, h1, h2⟩ t ht
  obtain ⟨hx, hxl⟩ := isCadlag_vector fun i ↦ hXc i ω
  have h3 := h.ito_formula hg hx ht hD
    (fun s _ ↦ ⟨(hXD s ω).1, by simpa only [hxl] using (hXD s ω).2⟩) (hf.mono ht)
  have h4 (i j : ι) := h2 i j t ht (h.boundedVariationOn hg hx i j).vectorMeasure inferInstance
    fun s hs ↦ by rw [h.vectorMeasure_Ioc hg hx i j (hs.trans ht), h.apply_zero, sub_zero]
  simp only [h4] at h3
  simp only [hxl] at h3
  refine ⟨h3.1, ?_⟩
  have h5 := tendsto_nhds_unique (h1 t ht) h3.2
  rw [h5]
  ring

/-- **Itô's formula in time and space for processes with jumps, with the continuous part of the
covariation, on an open set, up to a time `T`.** The hypotheses are those of
`ito_formula_cadlag`, except that `L i j` is an integral operator of the continuous
part `[Xᵢ, Xⱼ]ᶜ`. Then almost surely, for all `t ≤ T` at once,
`f (t, X_t) = f (0, X_0) + ∫₀ᵗ ∂ₛf (s, X_s) ds + ∑ᵢ ∫ ∂ᵢf (s, X_{s-}) dXᵢ`
`+ ½ ∑ᵢⱼ ∫ ∂ᵢⱼf (s, X_{s-}) d[Xᵢ, Xⱼ]ᶜ`
`+ ∑_{0 < s ≤ t} [f (s, X_s) - f (s, X_{s-}) - ∑ᵢ ∂ᵢf (s, X_{s-}) ΔXᵢ]`.
The sum over the jumps converges absolutely. -/
theorem ito_formula_cadlag_continuousPart [IsFiniteMeasure P]
    (hI : ∀ i, IsIntegralOperator 𝓕 P (X i) (I i)) (hX : ∀ i, StronglyAdapted 𝓕 (X i))
    (hXc : ∀ i ω, IsCadlag (X i · ω))
    (hL : ∀ i j, IsIntegralOperator 𝓕 P (covariationContinuousPart (I i) (I j) (X i) (X j)) (L i j))
    (hD : IsOpen D) (hf : IsC12On f f_t D T)
    (hXD : ∀ t ω, (X · t ω) ∈ D ∧ leftVector X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Summable (fun s : Ioc 0 t ↦ f ((s : ℝ≥0), (X · s ω)) - f ((s : ℝ≥0), leftVector X (s, ω))
        - ∑ i, pd (fun y ↦ f ((s : ℝ≥0), y)) i (leftVector X (s, ω))
          * (X i s ω - leftProcess (X i) (s, ω))) ∧
      f (t, (X · t ω)) = f (0, (X · 0 ω)) + ∫ s in Ioc 0 t, f_t (s, (X · s ω)) ∂timeMeasure
        + ∑ i, I i (fun z ↦ pd (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i (leftVector X z)) t ω
        + (1 / 2) * ∑ i, ∑ j,
          L i j (fun z ↦ pd2 (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i j (leftVector X z)) t ω
        + ∑' s : Ioc 0 t, (f ((s : ℝ≥0), (X · s ω)) - f ((s : ℝ≥0), leftVector X (s, ω))
          - ∑ i, pd (fun y ↦ f ((s : ℝ≥0), y)) i (leftVector X (s, ω))
            * (X i s ω - leftProcess (X i) (s, ω))) := by
  filter_upwards [ae_exists_grid hI hX hXc hL hf hXD, ae_all_iff.2 fun i ↦
    jump_covariation_ae_eq (hI i) (hI i) (hX i) (hXc i) (hX i) (hXc i)]
    with ω ⟨g, n, hg, h, h1, h2⟩ hj t ht
  obtain ⟨hx, hxl⟩ := isCadlag_vector fun i ↦ hXc i ω
  have hj' (i : ι) (s : ℝ≥0) (_ : s ∈ Ioc 0 T) :
      covariation (I i) (I i) (X i) (X i) s ω
        - leftLim (covariation (I i) (I i) (X i) (X i) · ω) s
      = (X i s ω - leftLim (fun s ↦ (X · s ω)) s i) ^ 2 := by
    rw [pow_two, ← leftLim_coord hx i s]
    exact hj i s
  have h3 := h.ito_formula_continuousPart hg hx hj' ht hD
    (fun s _ ↦ ⟨(hXD s ω).1, by simpa only [hxl] using (hXD s ω).2⟩) (hf.mono ht)
  have hW (i j : ι) (s : ℝ≥0) : covariationContinuousPart (I i) (I j) (X i) (X j) s ω
      = continuousCovariation (fun s ↦ (X · s ω))
        (fun i j s ↦ covariation (I i) (I j) (X i) (X j) s ω) i j s := by
    simp only [covariationContinuousPart, continuousCovariation, hxl]
    rfl
  have hc (i j : ι) := h.continuous_continuousCovariation hg hx hj' i j
  have h4 (i j : ι) := h2 i j t ht
    (h.boundedVariationOn_continuousCovariation hg hx hj' i j).vectorMeasure inferInstance
    fun s hs ↦ by
      rw [BoundedVariationOn.vectorMeasure_Ioc _ zero_le, (hc i j).continuousWithinAt.rightLim_eq,
        (hc i j).continuousWithinAt.rightLim_eq, min_eq_left (hs.trans ht), min_eq_left zero_le,
        hW, hW]
  simp only [h4] at h3
  simp only [hxl] at h3
  refine ⟨h3.1, ?_⟩
  have h5 := tendsto_nhds_unique (h1 t ht) h3.2
  rw [h5]
  simp only [leftVector]
  ring

end Vector

/-! ### One process -/

section Real

variable {X : ℝ≥0 → Ω → ℝ} {I L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {D : Set ℝ} {T : ℝ≥0}

/-- The partial derivative of a function of one variable, seen as a function on `Unit → ℝ`. -/
theorem pd_unit (f : ℝ → ℝ) (y : Unit → ℝ) :
    pd (fun y : Unit → ℝ ↦ f (y ())) () y = deriv f (y ()) := by
  have h := (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).comp_right_fderiv (f := f) (x := y)
  have h1 : fderiv ℝ (fun y : Unit → ℝ ↦ f (y ())) y = _ := h
  rw [pd, h1]
  simp

/-- The second partial derivative of a function of one variable, seen as a function on
`Unit → ℝ`. -/
theorem pd2_unit (f : ℝ → ℝ) (y : Unit → ℝ) :
    pd2 (fun y : Unit → ℝ ↦ f (y ())) () () y = deriv (deriv f) (y ()) := by
  have h1 : (fun y : Unit → ℝ ↦ deriv f (y ()))
      = fun y ↦ fderiv ℝ (fun y : Unit → ℝ ↦ f (y ())) y (Pi.single () 1) :=
    funext fun y ↦ (pd_unit f y).symm
  rw [← pd_unit (deriv f) y, h1, pd, pd2]
  set F := fderiv ℝ fun y : Unit → ℝ ↦ f (y ())
  by_cases hF : DifferentiableAt ℝ F y
  · rw [fderiv_clm_apply hF (differentiableAt_const _)]
    simp
  · have h2 : F = fun y ↦ F y (Pi.single () 1) • ContinuousLinearMap.proj (R := ℝ) () := by
      funext y
      ext v
      have h3 : v = v () • Pi.single () 1 := by
        ext
        simp
      rw [h3, map_smul]
      simp [mul_comm]
    have h3 : ¬DifferentiableAt ℝ (fun y ↦ F y (Pi.single () 1)) y := fun h ↦
      hF (h2 ▸ h.smul_const _)
    rw [fderiv_zero_of_not_differentiableAt hF, fderiv_zero_of_not_differentiableAt h3]
    simp

/-- **Itô's formula in time and space for one process with jumps**, on an open set and up to a time
`T`. Let `P` be a finite measure and `X` an adapted càdlàg process with the integral operator `I`,
and let `L` be an integral operator of the continuous part `[X, X]ᶜ` of the quadratic variation. Let
every path and its left limits stay in the open set `D`. For `s` in `[0, T]` and `x` in `D` let
`f_t`, `f_x` and `f_xx` be the derivatives of `f (s, x)` in time, in space and twice in space, all
continuous in both variables. Then almost surely, for all `t ≤ T` at once,
`f (t, X_t) = f (0, X_0) + ∫₀ᵗ f_t (s, X_s) ds + ∫ f_x (s, X_{s-}) dX`
`+ ½ ∫ f_xx (s, X_{s-}) d[X, X]ᶜ`
`+ ∑_{0 < s ≤ t} [f (s, X_s) - f (s, X_{s-}) - f_x (s, X_{s-}) ΔX_s]`,
and the sum over the jumps converges absolutely. The integrands are written with the time
`min s T`, because nothing is known about `f` after the time `T`. -/
theorem ito_formula_cadlag_time_real [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hL : IsIntegralOperator 𝓕 P (covariationContinuousPart I I X X) L) (hD : IsOpen D)
    {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    (hf_t : ∀ s ∈ Ioo 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f · x) (f_t s x) s)
    (hf_x : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f s) (f_x s x) x)
    (hf_xx : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f_x s) (f_xx s x) x)
    (hfc : ContinuousOn (uncurry f) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_tc : ContinuousOn (uncurry f_t) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xc : ContinuousOn (uncurry f_x) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xxc : ContinuousOn (uncurry f_xx) (Icc 0 (T : ℝ) ×ˢ D))
    (hXD : ∀ t ω, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Summable (fun s : Ioc 0 t ↦ f (s : ℝ≥0) (X s ω) - f (s : ℝ≥0) (leftProcess X (s, ω))
        - f_x (s : ℝ≥0) (leftProcess X (s, ω)) * (X s ω - leftProcess X (s, ω))) ∧
      f t (X t ω) = f 0 (X 0 ω) + ∫ s in Ioc 0 t, f_t s (X s ω) ∂timeMeasure
        + I (fun z ↦ f_x (min z.1 T : ℝ≥0) (leftProcess X z)) t ω
        + (1 / 2) * L (fun z ↦ f_xx (min z.1 T : ℝ≥0) (leftProcess X z)) t ω
        + ∑' s : Ioc 0 t, (f (s : ℝ≥0) (X s ω) - f (s : ℝ≥0) (leftProcess X (s, ω))
          - f_x (s : ℝ≥0) (leftProcess X (s, ω)) * (X s ω - leftProcess X (s, ω))) := by
  -- the partial derivatives as functions on `Unit → ℝ`
  have h1 {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) {y : Unit → ℝ} (hy : y () ∈ D) :
      pd (fun y : Unit → ℝ ↦ f s (y ())) () y = f_x s (y ()) := by
    rw [pd_unit, (hf_x s hs _ hy).deriv]
  have h2 {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) {y : Unit → ℝ} (hy : y () ∈ D) :
      pd2 (fun y : Unit → ℝ ↦ f s (y ())) () () y = f_xx s (y ()) := by
    rw [pd2_unit, EventuallyEq.deriv_eq ((hD.eventually_mem hy).mono fun x hx ↦
      (hf_x s hs x hx).deriv), (hf_xx s hs _ hy).deriv]
  have h3 : ContinuousOn (fun p : ℝ × (Unit → ℝ) ↦ (p.1, p.2 ()))
      (Icc 0 (T : ℝ) ×ˢ ((fun y : Unit → ℝ ↦ y ()) ⁻¹' D)) := by fun_prop
  have h4 (p : ℝ × (Unit → ℝ)) (hp : p ∈ Icc 0 (T : ℝ) ×ˢ ((fun y : Unit → ℝ ↦ y ()) ⁻¹' D)) :
      (p.1, p.2 ()) ∈ Icc 0 (T : ℝ) ×ˢ D := hp
  have hf : IsC12On (fun p ↦ f p.1 (p.2 ())) (fun p ↦ f_t p.1 (p.2 ()))
      ((fun y : Unit → ℝ ↦ y ()) ⁻¹' D) T :=
    { continuousOn := hfc.comp h3 h4
      hasDerivAt := fun s hs y hy ↦ hf_t s hs _ hy
      continuousOn_deriv := hf_tc.comp h3 h4
      contDiffOn := fun s hs ↦ by
        have h5 : ContDiffOn ℝ (1 + 1) (f s) D := by
          refine (contDiffOn_succ_iff_deriv_of_isOpen hD).2
            ⟨fun x hx ↦ (hf_x s hs x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
          refine ContDiffOn.congr ?_ fun x hx ↦ (hf_x s hs x hx).deriv
          rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_deriv_of_isOpen hD, contDiffOn_zero]
          exact ⟨fun x hx ↦ (hf_xx s hs x hx).differentiableAt.differentiableWithinAt, by simp,
            (hf_xxc.comp (f := fun x ↦ (s, x)) (by fun_prop) fun x hx ↦ ⟨hs, hx⟩).congr
              fun x hx ↦ (hf_xx s hs x hx).deriv⟩
        exact (one_add_one_eq_two (R := WithTop ℕ∞) ▸ h5).comp (by fun_prop) fun _ hy ↦ hy
      continuousOn_pd := fun _ ↦ (hf_xc.comp h3 h4).congr fun p hp ↦ h1 hp.1 hp.2
      continuousOn_pd2 := fun _ _ ↦ (hf_xxc.comp h3 h4).congr fun p hp ↦ h2 hp.1 hp.2 }
  have hT (s : ℝ≥0) : ((min s T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right s T)⟩
  have h5 := ito_formula_cadlag_continuousPart (X := fun _ : Unit ↦ X) (I := fun _ ↦ I)
    (L := fun _ _ ↦ L) (fun _ ↦ hI) (fun _ ↦ hX) (fun _ ↦ hXc) (fun _ _ ↦ hL)
    (hD.preimage (continuous_apply ())) hf hXD
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    fun z : ℝ≥0 × Ω ↦ h1 (hT z.1) (y := leftVector (fun _ : Unit ↦ X) z) (hXD z.1 z.2).2,
    fun z : ℝ≥0 × Ω ↦ h2 (hT z.1) (y := leftVector (fun _ : Unit ↦ X) z) (hXD z.1 z.2).2] at h5
  filter_upwards [h5] with ω h5 t ht
  have h6 (s : Ioc 0 t) := h1 (s := (s : ℝ≥0))
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (s.2.2.trans ht)⟩
    (y := leftVector (fun _ : Unit ↦ X) (s, ω)) (hXD s ω).2
  have h7 := h5 t ht
  simp only [h6] at h7
  exact h7

end Real

end MathFinLib
