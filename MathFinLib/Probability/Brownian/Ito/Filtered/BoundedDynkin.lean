/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoJet
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoUntilExit

/-!
# Dynkin's formula for a bounded Itô process

Let `X` be an Itô process on `[0, T]` in `ℝ^ι`, `dX = a dt + b dB`, with predictable coefficients
that may depend on the whole past and are bounded by a constant on `(0, T]`, almost surely. Suppose
that almost surely the path stays in a compact set `K` up to `T`. Then for every function `f` that
is `C²` on an open set containing `K`, without a bound on `f` or its derivatives,

`E f(X_T) = E f(X_0) + E ∫₀ᵀ (∑ᵢ aᵢ ∂ᵢf + ½ ∑ᵢₖ (b bᵀ)ᵢₖ ∂ᵢ∂ₖf)(X_s) ds`,

and the integrand on the right is integrable for the product of time and probability. The start is
any random vector that is measurable at time zero, and the Brownian motions have continuous paths.

Three other files have related statements. `ExitDynkin.lean` has inequalities for a solution with
coefficients that are functions of the state, up to the exit from an open set.
`ito_formula_L2_integral` is the formula in dimension one, for a function with bounded derivatives
and a constant start. `integral_eq_of_generator_eq_zero` is the case in which the generator vanishes
along the path; there the start is constant and the path need not be bounded. Here the dimension is
any finite one, the start is random, and the generator does not have to vanish.

## Main results

* `ae_prod_of_ae_forall`: what holds along almost every path at all times of `(0, T]` holds almost
  everywhere for the product of time and probability.
* `IsItoProcessUntil.integral_comp_eq`: Dynkin's formula.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor]

## Tags

Dynkin formula, Itô formula, Itô process, generator, MSC 60H05, MSC 60J60
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
  {b : ι → J → ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- What holds along almost every path at all times of `(0, T]` holds for almost every pair of a
time in `(0, T]` and a path. -/
lemma ae_prod_of_ae_forall {P : ℝ≥0 → Ω → Prop} (h : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 T, P s ω) :
    ∀ᵐ p ∂(timeMeasureT T).prod μ, P p.1 p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p h1 h2
  exact h1 p.1 h2

omit [DecidableEq ι] [Fintype ι] in
/-- A continuous function of the state is predictable. -/
private lemma isStronglyPredictable_comp_state [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    (hX : IsItoProcessUntil hB T (fun _ ↦ T) y a b X) {w : (ι → ℝ) → ℝ} (hw : Continuous w) :
    IsStronglyPredictable ℱ fun t ω ↦ w fun i ↦ X i t ω :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ by
      have h (i : ι) : Measurable[ℱ t] (X i t) := (hX.adapted i t).measurable
      let : MeasurableSpace Ω := ℱ t
      exact (hw.measurable.comp (measurable_pi_iff.2 h)).stronglyMeasurable)
    fun ω _ ↦ (hw.comp (continuous_pi fun i ↦ hX.continuous i ω)).continuousWithinAt

/-- The generator of a test function along the state is jointly measurable. -/
private lemma measurable_generator {hB : IsBrownianFamily B ℱ μ}
    (hX : IsItoProcessUntil hB T (fun _ ↦ T) y a b X) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ}
    (hf : ItoTest f C₁ C₂) :
    Measurable fun p : ℝ≥0 × Ω ↦ generator (fun i ↦ a i p.1 p.2)
      (fun i k ↦ ∑ m, b i m p.1 p.2 * b k m p.1 p.2) f fun i ↦ X i p.1 p.2 := by
  have hm {w : ℝ≥0 → Ω → ℝ} (h : IsStronglyPredictable ℱ w) :
      Measurable fun p : ℝ≥0 × Ω ↦ w p.1 p.2 := (h.mono ℱ.predictable_le_prod).measurable
  refine (Finset.measurable_sum _ fun i _ ↦ (hm (isStronglyPredictable_comp_state hX
    (hf.continuous_pd i))).mul (hm (hX.drift i))).add (Measurable.const_mul
      (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
        (hm (isStronglyPredictable_comp_state hX (hf.continuous_pd2 i k))).mul
          (Finset.measurable_sum _ fun m _ ↦ (hm (hX.noise i m).predictable).mul
            (hm (hX.noise k m).predictable))) _)

/-- **Dynkin's formula for a bounded Itô process.** Let `dX = a dt + b dB` on `[0, T]` with a start
`y` that is measurable at time zero. Suppose that almost surely the path stays in the compact set
`K` up to `T` and the coefficients are bounded by `C` on `(0, T]`. Then for every function `f` that
is `C²` on an open set `U` containing `K` the generator of `f` along the path is integrable in time
and probability, and
`E f(X_T) = E f(X_0) + E ∫₀ᵀ (generator of f) ds`. -/
theorem IsItoProcessUntil.integral_comp_eq {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (hX : IsItoProcessUntil hB T (fun _ ↦ T) y a b X) {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hXK : ∀ᵐ ω ∂μ, ∀ t ≤ T, (fun i ↦ X i t ω) ∈ K) {C : ℝ}
    (ha : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 T, ∀ i, |a i s ω| ≤ C)
    (hb : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 T, ∀ i j, |b i j s ω| ≤ C) {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hKU : K ⊆ U) {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    Integrable (fun p : ℝ≥0 × Ω ↦ generator (fun i ↦ a i p.1 p.2)
        (fun i k ↦ ∑ m, b i m p.1 p.2 * b k m p.1 p.2) f fun i ↦ X i p.1 p.2)
      ((timeMeasureT T).prod μ) ∧
    ∫ ω, f (fun i ↦ X i T ω) ∂μ = ∫ ω, f (fun i ↦ X i 0 ω) ∂μ
      + ∫ p, generator (fun i ↦ a i p.1 p.2) (fun i k ↦ ∑ m, b i m p.1 p.2 * b k m p.1 p.2) f
          (fun i ↦ X i p.1 p.2) ∂(timeMeasureT T).prod μ := by
  -- a test function that agrees with `f` near `K`
  obtain ⟨F, C₁, C₂, hF, hFf⟩ := exists_itoTest_eventuallyEq hU hK hKU
    fun x hx ↦ hf.contDiffAt (hU.mem_nhds hx)
  have hgen : (fun p : ℝ≥0 × Ω ↦ generator (fun i ↦ a i p.1 p.2)
      (fun i k ↦ ∑ m, b i m p.1 p.2 * b k m p.1 p.2) F fun i ↦ X i p.1 p.2)
      =ᵐ[(timeMeasureT T).prod μ] fun p ↦ generator (fun i ↦ a i p.1 p.2)
        (fun i k ↦ ∑ m, b i m p.1 p.2 * b k m p.1 p.2) f fun i ↦ X i p.1 p.2 := by
    filter_upwards [ae_prod_of_ae_forall (hXK.mono fun ω h s hs ↦ h s hs.2)] with p hp
    exact generator_congr _ (fun i m ↦ b i m p.1 p.2) (hFf _ hp)
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ generator (fun i ↦ a i p.1 p.2)
      (fun i k ↦ ∑ m, b i m p.1 p.2 * b k m p.1 p.2) F fun i ↦ X i p.1 p.2)
      ((timeMeasureT T).prod μ) := by
    refine Integrable.of_bound (measurable_generator hX hF).aestronglyMeasurable
      (∑ _i : ι, C₁ * C + 1 / 2 * ∑ _i : ι, ∑ _k : ι, C₂ * ∑ _m : J, C * C) ?_
    filter_upwards [ae_prod_of_ae_forall ha, ae_prod_of_ae_forall hb] with p h1 h2
    have hC₁ := hF.nonneg₁
    have hC₂ := hF.nonneg₂
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul (hF.abs_pd_le i _) (h1 i) (norm_nonneg _) hC₁
    · rw [norm_mul, Real.norm_of_nonneg one_half_pos.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))) one_half_pos.le
      rw [norm_mul]
      refine mul_le_mul (hF.abs_pd2_le i k _) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun m _ ↦ ?_)) (norm_nonneg _) hC₂
      rw [norm_mul]
      exact mul_le_mul (h2 i m) (h2 k m) (norm_nonneg _) ((abs_nonneg _).trans (h2 i m))
  refine ⟨hint.congr hgen, ?_⟩
  -- the stochastic integrals have mean zero
  have hpd (i : ι) := isStronglyPredictable_comp_state hX (hF.continuous_pd i)
  have hg (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T
      fun s ω ↦ pd F i (fun k ↦ X k s ω) * b i j s ω :=
    (hX.noise i j).bdd_mul (hpd i) fun t ω ↦ hF.abs_pd_le i _
  have hL2 (i : ι) (j : J) : MemLp (Function.uncurry fun s ω ↦ pd F i (fun k ↦ X k s ω) * b i j s ω)
      2 (trimMeasureT (μ := μ) T ℱ) := by
    refine MemLp.of_bound (hg i j).predictable.aestronglyMeasurable (C₁ * C) ?_
    refine ae_trimMeasureT_of_ae_ae (S := {p | ‖pd F i (fun k ↦ X k p.1 p.2) * b i j p.1 p.2‖
      ≤ C₁ * C}) ?_ ?_
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_le (hg i j).predictable.measurable.norm measurable_const
    · filter_upwards [hb] with ω h
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul]
      exact mul_le_mul (hF.abs_pd_le i _) (h s hs i j) (norm_nonneg _) hF.nonneg₁
  have hM (i : ι) (j : J) := integrable_localItoMod (hB.filtered j) (hBc j) (hg i j) (hL2 i j)
  have hM0 (i : ι) (j : J) := integral_localItoMod_eq_zero (hB.filtered j) (hBc j) (hg i j)
    (hL2 i j)
  -- Itô's formula
  have hito := ito_formula_predictable hB hBc isOpen_univ
    (HasC12On.of_contDiffOn isOpen_univ hF.contDiff.contDiffOn) hy
    (fun _ ↦ MeasurableSet.const _) (fun _ ↦ le_rfl) hX hg
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s _ _ i j ↦ rfl)
  have hmeas (t : ℝ≥0) : Measurable fun ω ↦ F fun i ↦ X i t ω :=
    hF.contDiff.continuous.measurable.comp
      (measurable_pi_iff.2 fun i ↦ ((hX.adapted i t).mono (ℱ.le t)).measurable)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hF.contDiff.continuous.continuousOn
  have hFi (t : ℝ≥0) (ht : t ≤ T) : Integrable (fun ω ↦ F fun i ↦ X i t ω) μ :=
    Integrable.of_bound (hmeas t).aestronglyMeasurable D (hXK.mono fun ω h ↦ hD _ (h t ht))
  have heq (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, f (fun i ↦ X i t ω) ∂μ = ∫ ω, F (fun i ↦ X i t ω) ∂μ :=
    integral_congr_ae (hXK.mono fun ω h ↦ ((hFf _ (h t ht)).eq_of_nhds).symm)
  have hpath : ∀ᵐ ω ∂μ, F (fun i ↦ X i T ω) = F (fun i ↦ X i 0 ω)
      + ∫ s, generator (fun i ↦ a i s ω) (fun i k ↦ ∑ m, b i m s ω * b k m s ω) F
          (fun i ↦ X i s ω) ∂timeMeasureT T
      + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) T ω := by
    filter_upwards [hito, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hg i j)] with ω h1 h2
    have h3 := h1 0 zero_le fun _ _ ↦ mem_univ _
    simp only [Ioc_self, setIntegral_empty, h2, Pi.zero_apply, Finset.sum_const_zero,
      add_zero] at h3
    rw [h1 T le_rfl fun _ _ ↦ mem_univ _, h3]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [itoDriftND, generator, zero_add]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp only [mul_comm (b k _ s ω)]
  have hG : Integrable (fun ω ↦ ∫ s, generator (fun i ↦ a i s ω)
      (fun i k ↦ ∑ m, b i m s ω * b k m s ω) F (fun i ↦ X i s ω) ∂timeMeasureT T) μ :=
    hint.integral_prod_right
  have hN : Integrable (fun ω ↦ ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) T ω) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hM i j
  have hN0 : ∫ ω, ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) T ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hM i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hM i j]
    exact Finset.sum_eq_zero fun j _ ↦ hM0 i j
  rw [heq T le_rfl, heq 0 zero_le, ← integral_congr_ae hgen, integral_prod_symm _ hint,
    integral_congr_ae hpath, integral_add (f := fun ω ↦ F (fun i ↦ X i 0 ω) + ∫ s, generator
      (fun i ↦ a i s ω) (fun i k ↦ ∑ m, b i m s ω * b k m s ω) F (fun i ↦ X i s ω)
        ∂timeMeasureT T) ((hFi 0 zero_le).add hG) hN, hN0, add_zero,
    integral_add (hFi 0 zero_le) hG]

end MathFinLib.FilteredIto.CommonIto
