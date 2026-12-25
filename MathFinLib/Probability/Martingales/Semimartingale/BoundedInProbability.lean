/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.TimeClamp
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sion

/-!
# Weights for convex sets which are bounded in probability

Let `K` be a convex set of integrable functions on a finite measure space, and let `K` be bounded in
probability from above: for each `ε > 0` there is a level which each member exceeds with a
probability of at most `ε`. Then there is one weight `g` with values in `(0, 1]` such that the
integrals `∫ g ξ dP` of the members `ξ` have a common upper bound. So the measure with the density
`g`, which is equivalent to `P`, makes `K` bounded in the mean from above. This is the step in the
theorem of Bichteler and Dellacherie which passes from boundedness in probability to means.

For a fixed level and a fixed `ε` the weight comes from a minimax theorem. The weights with values
in `[0, 1]` and with an integral of at least `P(Ω) - ε` form a convex set which is weakly compact in
`L²`, and for one `ξ` the indicator of the event that `ξ` is below the level is such a weight. A
weighted sum of these weights for `ε = 1 / (n + 1)` is positive almost everywhere.

## Main results

* `exists_weight_of_convex`: one level, a weight with values in `[0, 1]`.
* `exists_pos_weight_of_convex`: all levels, a weight with values in `(0, 1]`.

## References

* [J.-A. Yan, *Caractérisation d'une classe d'ensembles convexes de L¹ ou H¹*][Yan1980], for a
  theorem of the same kind
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III, for
  the use in the theorem of Bichteler and Dellacherie

## Tags

bounded in probability, convex set, minimax theorem, change of measure, equivalent measure,
MSC 46E30, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The element of `L²` which represents a functional. -/
private noncomputable def repr (φ : WeakDual ℝ (Lp ℝ 2 P)) : Lp ℝ 2 P :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm (WeakDual.toStrongDual φ)

private lemma integral_repr_mul (φ : WeakDual ℝ (Lp ℝ 2 P)) {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) :
    ∫ ω, repr φ ω * ξ ω ∂P = φ (hξ.toLp ξ) := by
  have h : ⟪repr φ, hξ.toLp ξ⟫_ℝ = φ (hξ.toLp ξ) :=
    InnerProductSpace.toDual_symm_apply (y := WeakDual.toStrongDual φ)
  rw [← h, L2.inner_def]
  refine integral_congr_ae (hξ.coeFn_toLp.mono fun ω hω ↦ ?_)
  simp [hω, mul_comm]

private lemma repr_add_smul_ae (a b : ℝ) (φ ψ : WeakDual ℝ (Lp ℝ 2 P)) :
    repr (a • φ + b • ψ) =ᵐ[P] fun ω ↦ a * repr φ ω + b * repr ψ ω := by
  have e : repr (a • φ + b • ψ) = a • repr φ + b • repr ψ := by simp [repr, map_add]
  rw [e]
  filter_upwards [Lp.coeFn_add (a • repr φ) (b • repr ψ), Lp.coeFn_smul a (repr φ),
    Lp.coeFn_smul b (repr ψ)] with ω h5 h6 h7
  rw [h5, Pi.add_apply, h6, h7]
  rfl

variable [IsFiniteMeasure P]

/-- The functionals which are given by weights with values in `[0, 1]` and integral at least `m`. -/
private def weights (P : Measure Ω) (m : ℝ) : Set (WeakDual ℝ (Lp ℝ 2 P)) :=
  {φ | (∀ᵐ ω ∂P, 0 ≤ repr φ ω ∧ repr φ ω ≤ 1) ∧ m ≤ ∫ ω, repr φ ω ∂P}

private lemma integrable_repr (φ : WeakDual ℝ (Lp ℝ 2 P)) : Integrable (repr φ) P :=
  (Lp.memLp _).integrable one_le_two

private lemma mem_weights_iff {m : ℝ} {φ : WeakDual ℝ (Lp ℝ 2 P)} :
    φ ∈ weights P m ↔ (∀ (A : Set Ω) (hA : MeasurableSet A),
      0 ≤ φ (indicatorConstLp 2 hA (measure_ne_top P A) 1) ∧
      φ (indicatorConstLp 2 hA (measure_ne_top P A) 1) ≤ P.real A) ∧
      m ≤ φ (indicatorConstLp 2 .univ (measure_ne_top P univ) 1) := by
  have h (A : Set Ω) (hA : MeasurableSet A) :
      φ (indicatorConstLp 2 hA (measure_ne_top P A) 1) = ∫ ω in A, repr φ ω ∂P := by
    rw [indicatorConstLp, ← integral_repr_mul, ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  simp only [h, weights, mem_ofPred_eq, setIntegral_univ]
  refine and_congr_left fun _ ↦ ⟨fun h1 A hA ↦ ⟨?_, ?_⟩, fun h1 ↦ ?_⟩
  · exact integral_nonneg_of_ae (ae_restrict_of_ae (h1.mono fun _ h ↦ h.1))
  · refine (setIntegral_mono_ae (integrable_repr φ).integrableOn
      (integrable_const (1 : ℝ)).integrableOn (h1.mono fun _ h ↦ h.2)).trans ?_
    simp
  · refine (ae_nonneg_of_forall_setIntegral_nonneg (integrable_repr φ)
      fun A hA _ ↦ (h1 A hA).1).and (ae_le_of_forall_setIntegral_le (integrable_repr φ)
      (integrable_const (1 : ℝ)) fun A hA _ ↦ ((h1 A hA).2).trans_eq ?_)
    simp

private lemma isClosed_weights (m : ℝ) : IsClosed (weights P m) := by
  have e : weights P m = {φ | _} := Set.ext fun φ ↦ mem_weights_iff
  rw [e]
  refine IsClosed.and ?_ (isClosed_le continuous_const (WeakDual.eval_continuous _))
  simp only [ofPred_forall]
  exact isClosed_iInter fun A ↦ isClosed_iInter fun hA ↦
    (isClosed_le continuous_const (WeakDual.eval_continuous _)).and
      (isClosed_le (WeakDual.eval_continuous _) continuous_const)

private lemma isCompact_weights (m : ℝ) : IsCompact (weights P m) := by
  refine (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ (Lp ℝ 2 P))
    (P.real univ ^ (2 : ℝ)⁻¹)).of_isClosed_subset (isClosed_weights m) fun φ hφ ↦ ?_
  rw [mem_preimage, mem_closedBall_zero_iff]
  have h1 : ‖WeakDual.toStrongDual φ‖ = ‖repr φ‖ :=
    ((InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm.norm_map _).symm
  rw [h1]
  refine (Lp.norm_le_of_ae_bound zero_le_one (hφ.1.mono fun ω h ↦ ?_)).trans_eq ?_
  · rw [Real.norm_of_nonneg h.1]
    exact h.2
  · simp [measureUnivNNReal, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

private lemma convex_weights (m : ℝ) : Convex ℝ (weights P m) := by
  rintro φ ⟨h1, h2⟩ ψ ⟨h3, h4⟩ a b ha hb hab
  have e := repr_add_smul_ae a b φ ψ
  refine ⟨?_, ?_⟩
  · filter_upwards [e, h1, h3] with ω h5 h6 h7
    rw [h5]
    constructor <;> nlinarith [h6.1, h6.2, h7.1, h7.2]
  · rw [integral_congr_ae e, integral_add ((integrable_repr φ).const_mul a)
      ((integrable_repr ψ).const_mul b), integral_const_mul, integral_const_mul]
    calc m = a * m + b * m := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h4 hb)

omit [IsFiniteMeasure P] in
private lemma integrable_repr_mul {m : ℝ} {φ : WeakDual ℝ (Lp ℝ 2 P)} (hφ : φ ∈ weights P m)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) : Integrable (fun ω ↦ repr φ ω * ξ ω) P :=
  hξ.bdd_mul (Lp.aestronglyMeasurable _) (hφ.1.mono fun ω h ↦ by
    rw [Real.norm_of_nonneg h.1]
    exact h.2)

private lemma continuousOn_integral_repr_mul (m : ℝ) {ξ : Ω → ℝ} (hξ : Integrable ξ P) :
    ContinuousOn (fun φ : WeakDual ℝ (Lp ℝ 2 P) ↦ ∫ ω, repr φ ω * ξ ω ∂P) (weights P m) := by
  have hc (n : ℕ) : MemLp (fun ω ↦ clampM n (ξ ω)) 2 P :=
    MemLp.of_bound ((measurable_clampM n).comp_aemeasurable hξ.aemeasurable).aestronglyMeasurable n
      (.of_forall fun ω ↦ clampM_abs_le n.cast_nonneg _)
  have hci (n : ℕ) : Integrable (fun ω ↦ clampM n (ξ ω)) P := (hc n).integrable one_le_two
  have h1 : Tendsto (fun n : ℕ ↦ ∫ ω, |clampM n (ξ ω) - ξ ω| ∂P) atTop (𝓝 0) := by
    have h2 := tendsto_integral_of_dominated_convergence (μ := P) (bound := fun ω ↦ 2 * |ξ ω|)
      (F := fun (n : ℕ) ω ↦ |clampM n (ξ ω) - ξ ω|) (f := fun _ ↦ 0)
      (fun n ↦ ((hci n).sub hξ).abs.aestronglyMeasurable) (hξ.abs.const_mul 2)
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have h3 := abs_clampM_le_abs (M := (n : ℝ)) n.cast_nonneg (ξ ω)
        have h4 := abs_sub (clampM (n : ℝ) (ξ ω)) (ξ ω)
        linarith)
      (.of_forall fun ω ↦ by simpa using ((tendsto_clampM (ξ ω)).sub_const (ξ ω)).abs)
    simpa using h2
  refine TendstoUniformlyOn.continuousOn (p := atTop)
    (F := fun (n : ℕ) (φ : WeakDual ℝ (Lp ℝ 2 P)) ↦ ∫ ω, repr φ ω * clampM n (ξ ω) ∂P) ?_
    (.of_forall fun n ↦ ?_)
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn φ hφ
    rw [dist_comm, Real.dist_eq, ← integral_sub (integrable_repr_mul hφ (hci n))
      (integrable_repr_mul hφ hξ)]
    refine (abs_integral_le_integral_abs.trans ?_).trans_lt hn
    refine integral_mono_ae ((integrable_repr_mul hφ (hci n)).sub
      (integrable_repr_mul hφ hξ)).abs ((hci n).sub hξ).abs (hφ.1.mono fun ω h ↦ ?_)
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h.2
  · simp only [integral_repr_mul _ (hc n)]
    exact (WeakDual.eval_continuous _).continuousOn

/-- **One weight for a convex set.** Let every member of the convex set `K` of integrable functions
exceed the level `R` with a probability of at most `ε`. Then one weight `g` with values in `[0, 1]`
and an integral of at least `P(Ω) - ε` bounds `∫ g ξ` for all members `ξ` at once. -/
theorem exists_weight_of_convex {K : Set (Lp ℝ 1 P)} (hK : Convex ℝ K) {R ε : ℝ} (hR : 0 ≤ R)
    (hε : 0 ≤ ε) (h : ∀ ξ ∈ K, P.real {ω | R < ξ ω} ≤ ε) :
    ∃ g : Lp ℝ 2 P, (∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ≤ 1) ∧ P.real univ - ε ≤ ∫ ω, g ω ∂P ∧
      ∀ ξ ∈ K, ∫ ω, g ω * ξ ω ∂P ≤ R * P.real univ + 1 := by
  -- the indicator of an event of probability at least `P(Ω) - ε`
  have h0 {A : Set Ω} (hA : MeasurableSet A) (hAε : P.real Aᶜ ≤ ε) :
      ∃ φ ∈ weights P (P.real univ - ε), repr φ =ᵐ[P] A.indicator 1 := by
    refine ⟨WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)
      (indicatorConstLp 2 hA (measure_ne_top P A) 1)), ?_⟩
    set φ := WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)
      (indicatorConstLp 2 hA (measure_ne_top P A) 1)) with hφ
    have e : repr φ = indicatorConstLp 2 hA (measure_ne_top P A) 1 := by simp [repr, hφ]
    have e' : repr φ =ᵐ[P] A.indicator 1 := by
      rw [e]
      exact indicatorConstLp_coeFn
    refine ⟨⟨e'.mono fun ω hω ↦ ?_, ?_⟩, e'⟩
    · rw [hω]
      by_cases h : ω ∈ A <;> simp [h]
    · rw [integral_congr_ae e', integral_indicator_one hA, ← measureReal_add_measureReal_compl hA]
      linarith
  rcases K.eq_empty_or_nonempty with rfl | ⟨ξ₀, hξ₀⟩
  · obtain ⟨φ, hφ, -⟩ := h0 (A := univ) .univ (by simpa using hε)
    exact ⟨repr φ, hφ.1, hφ.2, by simp⟩
  set D := weights P (P.real univ - ε) with hD
  -- the weight for one member
  have h1 : ∀ ξ ∈ K, ∃ φ ∈ D, ∫ ω, repr φ ω * ξ ω ∂P ≤ R * P.real univ := by
    intro ξ hξ
    have hA : MeasurableSet {ω | ξ ω ≤ R} :=
      measurableSet_le (Lp.stronglyMeasurable ξ).measurable measurable_const
    obtain ⟨φ, hφ, e⟩ := h0 hA (by simpa only [compl_ofPred, not_le] using h ξ hξ)
    refine ⟨φ, hφ, ?_⟩
    calc ∫ ω, repr φ ω * ξ ω ∂P ≤ ∫ _, R ∂P := by
          refine integral_mono_ae (integrable_repr_mul hφ (L1.integrable_coeFn ξ))
            (integrable_const R) (e.mono fun ω hω ↦ ?_)
          dsimp only
          rw [hω]
          by_cases h : ξ ω ≤ R <;> simp [h, hR]
      _ = R * P.real univ := by simp [mul_comm]
  have h2 := Sion.minimax' (X := D) (Y := K) (β := EReal)
    (f := fun φ ξ ↦ ((∫ ω, repr φ ω * ξ ω ∂P : ℝ) : EReal))
    (let ⟨φ, hφ, _⟩ := h1 ξ₀ hξ₀; ⟨φ, hφ⟩) (convex_weights _) (isCompact_weights _) ?_ ?_ hK ?_ ?_
  · have h3 : ⨅ φ ∈ D, ⨆ ξ ∈ K, ((∫ ω, repr φ ω * ξ ω ∂P : ℝ) : EReal)
        < ((R * P.real univ + 1 : ℝ) : EReal) := by
      rw [h2]
      refine (iSup₂_le fun ξ hξ ↦ ?_).trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one _))
      obtain ⟨φ, hφ, h4⟩ := h1 ξ hξ
      exact iInf₂_le_of_le φ hφ (EReal.coe_le_coe_iff.2 h4)
    obtain ⟨φ, h4⟩ := iInf_lt_iff.1 h3
    obtain ⟨hφ, h4⟩ := iInf_lt_iff.1 h4
    exact ⟨repr φ, hφ.1, hφ.2, fun ξ hξ ↦
      EReal.coe_le_coe_iff.1 ((le_iSup₂ (f := fun (ξ : Lp ℝ 1 P) (_ : ξ ∈ K) ↦
        ((∫ ω, repr φ ω * ξ ω ∂P : ℝ) : EReal)) ξ hξ).trans h4.le)⟩
  · exact fun ξ _ ↦ (continuous_coe_real_ereal.comp_continuousOn
      (continuousOn_integral_repr_mul _ (L1.integrable_coeFn ξ))).lowerSemicontinuousOn
  · intro ξ _
    refine QuasiconvexOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone
      (ConvexOn.quasiconvexOn (𝕜 := ℝ) (f := fun φ ↦ ∫ ω, repr φ ω * ξ ω ∂P)
        ⟨convex_weights _, fun φ hφ ψ hψ a b _ _ _ ↦ le_of_eq ?_⟩)
    have hi := L1.integrable_coeFn ξ
    rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_repr_mul hφ hi).const_mul a)
        ((integrable_repr_mul hψ hi).const_mul b)]
    refine integral_congr_ae ((repr_add_smul_ae a b φ ψ).mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω]
    ring
  · intro φ hφ
    refine (continuous_coe_real_ereal.comp ?_).continuousOn.upperSemicontinuousOn
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun ξ η ↦ ?_)
    have h1 := integrable_repr_mul hφ (L1.integrable_coeFn ξ)
    have h2 := integrable_repr_mul hφ (L1.integrable_coeFn η)
    rw [Real.dist_eq, ← integral_sub h1 h2, NNReal.coe_one, one_mul, L1.dist_eq_integral_dist]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (h1.sub h2).abs
      ((L1.integrable_coeFn ξ).sub (L1.integrable_coeFn η)).norm (hφ.1.mono fun ω h ↦ ?_))
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h.2
  · intro φ hφ
    refine QuasiconcaveOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone
      (ConcaveOn.quasiconcaveOn (𝕜 := ℝ) (f := fun ξ : Lp ℝ 1 P ↦ ∫ ω, repr φ ω * ξ ω ∂P)
        ⟨hK, fun ξ _ η _ a b _ _ _ ↦ le_of_eq ?_⟩)
    have h1 := integrable_repr_mul hφ (L1.integrable_coeFn ξ)
    have h2 := integrable_repr_mul hφ (L1.integrable_coeFn η)
    rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.const_mul a) (h2.const_mul b)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (a • ξ) (b • η), Lp.coeFn_smul a ξ, Lp.coeFn_smul b η]
      with ω h5 h6 h7
    rw [h5, Pi.add_apply, h6, h7]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **A positive weight for a convex set which is bounded in probability from above.** Let `K` be a
convex set of integrable functions on a finite measure space. For each `ε > 0` let there be a level
`R` which each member of `K` exceeds with a probability of at most `ε`. Then there is a measurable
weight `g` with values in `(0, 1]` such that the integrals `∫ g ξ` of the members `ξ` have a common
upper bound. So the measure with the density `g`, which is equivalent to `P`, makes `K` bounded in
the mean from above. -/
theorem exists_pos_weight_of_convex {K : Set (Ω → ℝ)} (hK : Convex ℝ K)
    (hi : ∀ ξ ∈ K, Integrable ξ P)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ ξ ∈ K, P {ω | R < ξ ω} ≤ ε) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ ω, 0 < g ω ∧ g ω ≤ 1) ∧
      ∃ C, ∀ ξ ∈ K, ∫ ω, g ω * ξ ω ∂P ≤ C := by
  -- the set `K` in `L¹`
  set K' : Set (Lp ℝ 1 P) := {x | ∃ ξ ∈ K, x =ᵐ[P] ξ} with hK'
  have hK'c : Convex ℝ K' := by
    rintro x ⟨ξ, hξ, h1⟩ y ⟨η, hη, h2⟩ a b ha hb hab
    refine ⟨a • ξ + b • η, hK hξ hη ha hb hab, ?_⟩
    filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y, h1, h2]
      with ω h5 h6 h7 h8 h9
    rw [h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h8, h9]
    rfl
  -- the weights for the levels `1 / (n + 1)`
  have h1 (n : ℕ) : ∃ g : Ω → ℝ, Measurable g ∧ (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) ∧
      P.real univ - 1 / ((n : ℝ) + 1) ≤ ∫ ω, g ω ∂P ∧
      ∃ C, 0 ≤ C ∧ ∀ ξ ∈ K, ∫ ω, g ω * ξ ω ∂P ≤ C := by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨R, hR⟩ := h (ENNReal.ofReal (1 / ((n : ℝ) + 1))) (ENNReal.ofReal_pos.2 hn)
    obtain ⟨g, hg, hg1, hgC⟩ := exists_weight_of_convex hK'c (R := max R 0) (le_max_right _ _) hn.le
      (by
        rintro x ⟨ξ, hξ, h2⟩
        refine ENNReal.toReal_le_of_le_ofReal hn.le (le_trans ?_ (hR ξ hξ))
        refine measure_mono_ae (h2.mono fun ω hω (h3 : max R 0 < x ω) ↦ ?_)
        exact (le_max_left _ _).trans_lt (h3.trans_eq hω))
    have hgm := (Lp.stronglyMeasurable g).measurable
    have e : (fun ω ↦ max 0 (min (g ω) 1)) =ᵐ[P] g := hg.mono fun ω h ↦ by
      dsimp only
      rw [min_eq_left h.2, max_eq_right h.1]
    refine ⟨_, measurable_const.max (hgm.min measurable_const),
      fun ω ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
      hg1.trans_eq (integral_congr_ae e).symm, max (max R 0 * P.real univ + 1) 0, le_max_right _ _,
      fun ξ hξ ↦ ?_⟩
    have h3 := (hi ξ hξ).coeFn_toL1
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      ((hgC _ ⟨ξ, hξ, h3⟩).trans (le_max_left _ _))
    filter_upwards [e, h3] with ω h4 h5
    rw [h4, h5]
  choose g hgm hg hg1 C hC hgC using h1
  -- their mixture
  set c : ℕ → ℝ := fun n ↦ (1 / 2) ^ (n + 1) / (1 + C n) with hc
  have hc0 (n : ℕ) : 0 < c n := div_pos (by positivity) (by linarith [hC n])
  have hcs : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    simpa [pow_succ] using hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  have hcC (n : ℕ) : c n * (1 + C n) = (1 / 2) ^ (n + 1) :=
    div_mul_cancel₀ _ (by linarith [hC n])
  have hcle (n : ℕ) : c n ≤ (1 / 2) ^ (n + 1) := by
    rw [← hcC n]
    exact le_mul_of_one_le_right (hc0 n).le (by linarith [hC n])
  have hcCle (n : ℕ) : c n * C n ≤ (1 / 2) ^ (n + 1) := by
    rw [← hcC n]
    exact mul_le_mul_of_nonneg_left (by linarith) (hc0 n).le
  have hgle (n : ℕ) (ω : Ω) : c n * g n ω ≤ (1 / 2) ^ (n + 1) :=
    (mul_le_of_le_one_right (hc0 n).le (hg n ω).2).trans (hcle n)
  have hg0 (n : ℕ) (ω : Ω) : 0 ≤ c n * g n ω := mul_nonneg (hc0 n).le (hg n ω).1
  have hs (ω : Ω) : Summable fun n ↦ c n * g n ω :=
    .of_nonneg_of_le (hg0 · ω) (hgle · ω) hcs.summable
  set G : Ω → ℝ := fun ω ↦ ∑' n, c n * g n ω with hG
  have hGm : Measurable G := .tsum fun n ↦ (hgm n).const_mul (c n)
  have hG1 (ω : Ω) : G ω ≤ 1 := ((hs ω).tsum_le_tsum (hgle · ω) hcs.summable).trans_eq hcs.tsum_eq
  have hGpos : ∀ᵐ ω ∂P, 0 < G ω := by
    have hA : MeasurableSet {ω | 0 < G ω} := measurableSet_lt measurable_const hGm
    have h2 (n : ℕ) : P.real {ω | 0 < G ω}ᶜ ≤ 1 / ((n : ℝ) + 1) := by
      have h3 : ∫ ω, g n ω ∂P ≤ P.real {ω | 0 < G ω} := by
        rw [← integral_indicator_one hA]
        refine integral_mono_of_nonneg (.of_forall fun ω ↦ (hg n ω).1)
          ((integrable_const (1 : ℝ)).indicator hA) (.of_forall fun ω ↦ ?_)
        by_cases hω : 0 < G ω
        · simpa [indicator_of_mem (s := {ω | 0 < G ω}) hω] using (hg n ω).2
        · have h4 : c n * g n ω ≤ 0 :=
            ((hs ω).le_tsum n fun k _ ↦ hg0 k ω).trans (not_lt.1 hω)
          simpa [hω] using nonpos_of_mul_nonpos_right h4 (hc0 n)
      have h4 := hg1 n
      rw [← measureReal_add_measureReal_compl hA] at h4
      linarith
    have h3 : P.real {ω | 0 < G ω}ᶜ ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h2
    exact (measureReal_eq_zero_iff).1 (le_antisymm h3 measureReal_nonneg)
  refine ⟨fun ω ↦ if 0 < G ω then G ω else 1,
    Measurable.ite (measurableSet_lt measurable_const hGm) hGm measurable_const,
    fun ω ↦ by dsimp only; split_ifs with h2 <;> simp [h2, hG1], 1, fun ξ hξ ↦ ?_⟩
  have hgi (n : ℕ) : Integrable (fun ω ↦ g n ω * ξ ω) P :=
    (hi ξ hξ).bdd_mul (hgm n).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hg n ω).1]
      exact (hg n ω).2)
  have h2 : HasSum (fun n ↦ ∫ ω, c n * (g n ω * ξ ω) ∂P)
      (∫ ω, ∑' n, c n * (g n ω * ξ ω) ∂P) := by
    refine hasSum_integral_of_summable_integral_norm (fun n ↦ (hgi n).const_mul (c n))
      (.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
        (hcs.summable.mul_right (∫ ω, |ξ ω| ∂P)))
    rw [← integral_const_mul]
    refine integral_mono ((hgi n).const_mul (c n)).norm ((hi ξ hξ).abs.const_mul _) fun ω ↦ ?_
    dsimp only
    rw [← mul_assoc, norm_mul, Real.norm_of_nonneg (hg0 n ω), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgle n ω) (abs_nonneg _)
  calc ∫ ω, (if 0 < G ω then G ω else 1) * ξ ω ∂P = ∫ ω, ∑' n, c n * (g n ω * ξ ω) ∂P := by
        refine integral_congr_ae (hGpos.mono fun ω hω ↦ ?_)
        dsimp only
        rw [ite_eq_left hω, hG, ← tsum_mul_right]
        simp only [mul_assoc]
    _ = ∑' n, ∫ ω, c n * (g n ω * ξ ω) ∂P := h2.tsum_eq.symm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := h2.summable.tsum_le_tsum (fun n ↦ by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hgC n ξ hξ) (hc0 n).le).trans (hcCle n)) hcs.summable
    _ = 1 := hcs.tsum_eq

end MathFinLib
