/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.ConditionalFibre
public import MathFinLib.Pricing.FTAP.DensityPasting
public import MathFinLib.Pricing.FTAP.NoArbitrageLocal
public import MathFinLib.Probability.Analysis.CondDistribSub

/-!
# The conditional one-period fundamental theorem on a general probability space

The measurable-selection core of the Dalang–Morton–Willinger theorem for `d` assets. Let `X` be an
`𝓕 (t+1)`-measurable vector (the discounted price increment of one period) on a finite measure
space, and suppose the conditional one-period market is arbitrage free: no `𝓕 t`-measurable
position `θ` has `⟪θ, X⟫ ≥ 0` almost surely without `⟪θ, X⟫ = 0` almost surely. Then there is an
`𝓕 (t+1)`-measurable weight `Z` with values in `(0, 1]` such that `∫ g • (Z • X) = 0` for every
bounded `𝓕 t`-measurable position `g`: the increment is fair under `Z • ν`, conditionally on
`𝓕 t`.

The weight is `Z = σ⟪θ₀, Y⟫ / (1 + ‖X‖)` with `Y = X / (1 + ‖X‖)` the shrunk increment and `σ` the
logistic function. The conditional law of `Y` given `𝓕 t` is a Markov kernel into the unit ball
(`CondDistribSub.lean`), and `θ₀` is a measurable solution of the first-order condition of the
fibre potential, found as a cluster point of the minimisers of the regularised fibre potentials
(`ConditionalFibre.lean`). Conditional no arbitrage enters once: the set where the minimisers
escape to infinity carries a measurable unit vector `η` with `⟪η, Y⟫ ≤ 0`, which is an arbitrage
`-η`, and a vanishing `⟪η, Y⟫` contradicts the orthogonality of the minimisers to it. No
integrability of `X`, no finiteness of the sample space and no hypothesis on the filtration
beyond measurability are used.

## Main definitions

* `shrink`: `x ↦ x / (1 + ‖x‖)`, a measurable map into the unit ball preserving the sign of every
  inner product.
* `shrinkKernel`: the regular conditional law of `shrink ∘ X` given a sub-σ-algebra.

## Main results

* `exists_onePeriodWeight`: the weight `Z` above, for sub-σ-algebras `m ≤ m₁`.
* `exists_isOnePeriodDensity`: the weight is a one-period density (`IsOnePeriodDensity`) of period
  `t`, for an adapted price and conditional no arbitrage.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2

## Tags

fundamental theorem of asset pricing, Dalang–Morton–Willinger, conditional no arbitrage,
measurable selection, regular conditional distribution, JEL G13, MSC 91G20, MSC 60G42
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology OnePeriodVector

section Shrink

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The shrinking map `x ↦ x / (1 + ‖x‖)` into the open unit ball. -/
noncomputable def shrink (x : F) : F := (1 + ‖x‖)⁻¹ • x

lemma continuous_shrink : Continuous (shrink : F → F) :=
  ((continuous_const.add continuous_norm).inv₀
    fun x ↦ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').smul continuous_id

lemma norm_shrink_le (x : F) : ‖shrink x‖ ≤ 1 := by
  have hp : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [shrink, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_mul_le_iff₀ hp]
  linarith

lemma inner_shrink (θ x : F) : inner ℝ θ (shrink x) = (1 + ‖x‖)⁻¹ * inner ℝ θ x := by
  rw [shrink, real_inner_smul_right]

end Shrink

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

section Kernel

variable {Ω : Type*}

/-- The regular conditional law of `shrink ∘ X` given the sub-σ-algebra `m`: a Markov kernel
from `(Ω, m)` into the closed unit ball. -/
noncomputable def shrinkKernel (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (ν : Measure Ω)
    [IsFiniteMeasure ν] (X : Ω → F) : @Kernel Ω F m _ :=
  Kernel.map (condKernelSub m ν X) shrink

instance {m m0 : MeasurableSpace Ω} (ν : Measure Ω) [IsFiniteMeasure ν] (X : Ω → F) :
    IsMarkovKernel (shrinkKernel m ν X) :=
  Kernel.IsMarkovKernel.map _ continuous_shrink.measurable

lemma ae_norm_le_one_shrinkKernel {m m0 : MeasurableSpace Ω} (ν : Measure Ω) [IsFiniteMeasure ν]
    (X : Ω → F) (ω : Ω) : ∀ᵐ y ∂shrinkKernel m ν X ω, ‖y‖ ≤ 1 := by
  rw [shrinkKernel, Kernel.map_apply _ continuous_shrink.measurable]
  exact (ae_map_iff continuous_shrink.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).2 (ae_of_all _ norm_shrink_le)

omit [FiniteDimensional ℝ F] in
/-- A function `f ω (shrink (X ω))` with `f` measurable for `m ⊗ borel` is `m₀`-measurable. -/
lemma stronglyMeasurable_comp_shrink {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {X : Ω → F}
    (hX : Measurable X) {G : Type*} [NormedAddCommGroup G] {f : Ω → F → G}
    (hf : StronglyMeasurable[m.prod inferInstance] (Function.uncurry f)) :
    StronglyMeasurable (fun ω ↦ f ω (shrink (X ω))) :=
  hf.comp_measurable
    (((measurable_id'' hm).prodMk (continuous_shrink.measurable.comp hX)) :
      @Measurable Ω (Ω × F) m0 (m.prod inferInstance) _)

/-- **Transfer to the fibres.** The conditional expectation given `m` of `f (ω, shrink (X ω))` is
the integral of `f (ω, ·)` against the conditional law `shrinkKernel`. -/
theorem condExp_shrinkKernel {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {ν : Measure Ω}
    [IsFiniteMeasure ν] {X : Ω → F} (hX : Measurable X) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {f : Ω → F → G}
    (hf : StronglyMeasurable[m.prod inferInstance] (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f ω (shrink (X ω))) ν) :
    ν[fun ω ↦ f ω (shrink (X ω)) | m] =ᵐ[ν] fun ω ↦ ∫ y, f ω y ∂shrinkKernel m ν X ω := by
  have hmap : @Measurable (Ω × F) (Ω × F) (m.prod inferInstance) (m.prod inferInstance)
      (Prod.map id shrink) := (measurable_id (mα := m)).prodMap continuous_shrink.measurable
  have hf' : StronglyMeasurable[m.prod inferInstance]
      (Function.uncurry fun ω x ↦ f ω (shrink x)) := hf.comp_measurable hmap
  filter_upwards [condKernelSub_condExp hm hX hf' hint] with ω hω
  rw [hω, shrinkKernel, Kernel.map_apply _ continuous_shrink.measurable]
  letI : MeasurableSpace Ω := m
  exact (integral_map continuous_shrink.measurable.aemeasurable
    hf.of_uncurry_left.aestronglyMeasurable).symm

end Kernel

variable {Ω : Type*}

/-- **The conditional one-period theorem.** Let `m ≤ m₁ ≤ m₀` be σ-algebras of a finite measure
space and `X` an `m₁`-measurable vector (a one-period price increment). If no `m`-measurable
position `θ` has an almost surely nonnegative gain `⟪θ, X⟫` that is not almost surely zero, then
there is an `m₁`-measurable weight `Z` with values in `(0, 1]` such that `Z • X` is integrable and
the increment is fair under `Z • ν` against every bounded `m`-measurable position:
`∫ g • (Z • X) dν = 0`. -/
theorem exists_onePeriodWeight {m m1 m0 : MeasurableSpace Ω} (hm : m ≤ m1) (hm1 : m1 ≤ m0)
    {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → F} (hX : StronglyMeasurable[m1] X)
    (hNA : ∀ θ : Ω → F, StronglyMeasurable[m] θ → 0 ≤ᵐ[ν] (fun ω ↦ inner ℝ (θ ω) (X ω)) →
      (fun ω ↦ inner ℝ (θ ω) (X ω)) =ᵐ[ν] 0) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[m1] Z ∧ (∀ ω, Z ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, 0 < Z ω) ∧ Integrable (fun ω ↦ Z ω • X ω) ν ∧
      ∀ g : Ω → ℝ, StronglyMeasurable[m] g → (∃ K, ∀ ω, |g ω| ≤ K) →
        ∫ ω, g ω • (Z ω • X ω) ∂ν = 0 := by
  classical
  have hm0 : m ≤ m0 := hm.trans hm1
  have hXm : Measurable X := hX.measurable.mono hm1 le_rfl
  have hρ := ae_norm_le_one_shrinkKernel (m := m) ν X
  -- the sign of a gain is that of the gain against the shrunk vector
  have hinner (θ : F) (ω : Ω) : inner ℝ θ (shrink (X ω)) = (1 + ‖X ω‖)⁻¹ * inner ℝ θ (X ω) :=
    inner_shrink θ (X ω)
  have hc (ω : Ω) : 0 < (1 + ‖X ω‖)⁻¹ := by positivity
  -- Step 1: measurable minimisers of the regularised fibre potentials
  obtain ⟨θ, hθm, hθ⟩ := exists_tikhonovMinimiser (κ := shrinkKernel m ν X) hρ
  -- Step 2: the escape set and its direction
  obtain ⟨A, η, hA, hη, hbd, hAη⟩ := exists_escape_direction hρ hθm hθ
  -- Step 3: the escape set is null, by conditional no arbitrage
  have hnotA : ∀ᵐ ω ∂ν, ω ∉ A := by
    have hAm0 : MeasurableSet[m0] A := hm0 _ hA
    have hηm0 : Measurable η := hη.mono hm0 le_rfl
    -- `1_A ⟪η, Y⟫⁺` vanishes almost surely
    have hnorm1 {ω : Ω} (hω : ω ∈ A) : ‖η ω‖ = 1 := (hAη ω hω).1
    have hb1 (ω : Ω) : ‖(if ω ∈ A then max (inner ℝ (η ω) (shrink (X ω))) 0 else 0 : ℝ)‖ ≤ 1 := by
      by_cases hω : ω ∈ A
      · rw [if_pos hω, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
        refine ⟨(le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_), zero_le_one⟩
        rw [hnorm1 hω, one_mul]; exact norm_shrink_le _
      · simp [hω]
    have hint1 : Integrable (fun ω ↦ (if ω ∈ A then max (inner ℝ (η ω) (shrink (X ω))) 0
        else 0 : ℝ)) ν :=
      Integrable.of_bound
        (stronglyMeasurable_comp_shrink hm0 hXm
          (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ max t 0)
            (measurable_id.max measurable_const))).aestronglyMeasurable 1 (ae_of_all _ hb1)
    have hce1 := condExp_shrinkKernel hm0 hXm
      (f := fun ω y ↦ if ω ∈ A then max (inner ℝ (η ω) y) 0 else 0)
      (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ max t 0)
        (measurable_id.max measurable_const)) hint1
    have hfib1 (ω : Ω) : ∫ y, (if ω ∈ A then max (inner ℝ (η ω) y) 0 else 0 : ℝ)
        ∂shrinkKernel m ν X ω = 0 := by
      by_cases hω : ω ∈ A
      · simp only [if_pos hω]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [(hAη ω hω).2.1] with y hy
        simpa using hy
      · simp [hω]
    have hint0 : ∫ ω, (if ω ∈ A then max (inner ℝ (η ω) (shrink (X ω))) 0 else 0 : ℝ) ∂ν = 0 := by
      rw [← integral_condExp hm0, integral_congr_ae (hce1.trans (ae_of_all _ hfib1))]
      simp
    have hz1 := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ by dsimp only; split_ifs <;> simp) hint1).1 hint0
    -- the arbitrage `-η` on `A`
    have hθ'm : StronglyMeasurable[m] (fun ω ↦ if ω ∈ A then -η ω else 0) :=
      (Measurable.ite hA hη.neg measurable_const).stronglyMeasurable
    have hnn : 0 ≤ᵐ[ν] (fun ω ↦ inner ℝ (if ω ∈ A then -η ω else 0) (X ω)) := by
      filter_upwards [hz1] with ω hω
      by_cases hωA : ω ∈ A
      · simp only [if_pos hωA, inner_neg_left, Pi.zero_apply] at hω ⊢
        have h2 : inner ℝ (η ω) (shrink (X ω)) ≤ 0 := (le_max_left _ _).trans (le_of_eq hω)
        rw [hinner] at h2
        have : inner ℝ (η ω) (X ω) ≤ 0 := by
          by_contra hpos
          exact absurd h2 (not_le.2 (mul_pos (hc ω) (not_le.1 hpos)))
        linarith
      · simp [hωA]
    have hzero := hNA _ hθ'm hnn
    -- hence `⟪η, Y⟫ = 0` on `A`, and the fibre `⟪η, y⟫` vanishes
    have hb2 (ω : Ω) : ‖(if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ)‖ ≤ 1 := by
      by_cases hω : ω ∈ A
      · rw [if_pos hω, Real.norm_eq_abs, abs_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hnorm1 hω, one_mul]; exact norm_shrink_le _
      · simp [hω]
    have hint2 : Integrable (fun ω ↦ (if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ))
        ν :=
      Integrable.of_bound
        (stronglyMeasurable_comp_shrink hm0 hXm
          (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ |t|)
            continuous_abs.measurable)).aestronglyMeasurable 1 (ae_of_all _ hb2)
    have hce2 := condExp_shrinkKernel hm0 hXm
      (f := fun ω y ↦ if ω ∈ A then |inner ℝ (η ω) y| else 0)
      (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ |t|) continuous_abs.measurable) hint2
    have hz2 : (fun ω ↦ (if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ)) =ᵐ[ν] 0 := by
      filter_upwards [hzero] with ω hω
      by_cases hωA : ω ∈ A
      · simp only [if_pos hωA, Pi.zero_apply, inner_neg_left, neg_eq_zero] at hω ⊢
        rw [hinner, hω, mul_zero, abs_zero]
      · simp [hωA]
    have hce2' : ν[fun ω ↦ (if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ) | m]
        =ᵐ[ν] 0 := (condExp_congr_ae hz2).trans (by rw [condExp_zero])
    filter_upwards [hce2.symm.trans hce2'] with ω hω hωA
    simp only [if_pos hωA, Pi.zero_apply] at hω
    refine (hAη ω hωA).2.2 ?_
    have hbd2 : ∀ᵐ y ∂shrinkKernel m ν X ω, ‖|inner ℝ (η ω) y|‖ ≤ 1 := by
      filter_upwards [hρ ω] with y hy
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hnorm1 hωA, one_mul]; exact hy
    have hI : Integrable (fun y ↦ |inner ℝ (η ω) y|) (shrinkKernel m ν X ω) :=
      Integrable.of_bound ((continuous_abs.comp
        (continuous_const.inner continuous_id)).aestronglyMeasurable) 1 hbd2
    have := (integral_eq_zero_iff_of_nonneg (fun y ↦ abs_nonneg _) hI).1 hω
    filter_upwards [this] with y hy
    simpa using hy
  -- Step 4: the first-order condition without regularisation
  obtain ⟨θ₀, hθ₀m, hθ₀⟩ := exists_measurable_integral_logistic_eq_zero hρ hθm hθ hA hbd
  -- Step 5: the weight
  have hθ₀m1 : Measurable[m1] θ₀ := hθ₀m.mono hm le_rfl
  have hXm1 : Measurable[m1] X := hX.measurable
  have hZm : Measurable[m1] (fun ω ↦ Real.sigmoid (inner ℝ (θ₀ ω) (shrink (X ω))) *
      (1 + ‖X ω‖)⁻¹) := by
    letI : MeasurableSpace Ω := m1
    exact (continuous_sigmoid.measurable.comp
        (hθ₀m1.inner (continuous_shrink.measurable.comp hXm1))).mul
      (((continuous_const.add continuous_norm).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').measurable.comp hXm1)
  refine ⟨fun ω ↦ Real.sigmoid (inner ℝ (θ₀ ω) (shrink (X ω))) * (1 + ‖X ω‖)⁻¹,
    hZm.stronglyMeasurable, fun ω ↦ ⟨(mul_pos (Real.sigmoid_pos _) (hc ω)).le, ?_⟩,
    fun ω ↦ mul_pos (Real.sigmoid_pos _) (hc ω),
    .of_bound ((hZm.mono hm1 le_rfl).smul hXm).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_),
    fun g hg ⟨K, hK⟩ ↦ ?_⟩
  · have hc1 : (1 + ‖X ω‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (X ω)])
    calc _ ≤ 1 * 1 := mul_le_mul (Real.sigmoid_le_one _) hc1 (hc ω).le zero_le_one
      _ = 1 := one_mul 1
  · rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos _)]
    exact mul_le_one₀ (Real.sigmoid_le_one _) (norm_nonneg _) (norm_shrink_le _)
  · have hpt (ω : Ω) : g ω • ((Real.sigmoid (inner ℝ (θ₀ ω) (shrink (X ω))) * (1 + ‖X ω‖)⁻¹) • X ω)
        = g ω • (Real.sigmoid (inner ℝ (θ₀ ω) (shrink (X ω))) • shrink (X ω)) := by
      rw [mul_smul]; rfl
    simp_rw [hpt]
    have hb3 (ω : Ω) :
        ‖g ω • (Real.sigmoid (inner ℝ (θ₀ ω) (shrink (X ω))) • shrink (X ω))‖ ≤ K := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.sigmoid_pos _)]
      calc |g ω| * (Real.sigmoid _ * ‖shrink (X ω)‖) ≤ K * (1 * 1) :=
            mul_le_mul (hK ω) (mul_le_mul (Real.sigmoid_le_one _) (norm_shrink_le _)
              (norm_nonneg _) zero_le_one) (mul_nonneg (Real.sigmoid_nonneg _) (norm_nonneg _))
              ((abs_nonneg _).trans (hK ω))
        _ = K := by ring
    have hfm := stronglyMeasurable_uncurry_logistic hg.measurable hθ₀m
    have hint3 : Integrable (fun ω ↦ g ω • (Real.sigmoid (inner ℝ (θ₀ ω) (shrink (X ω))) •
        shrink (X ω))) ν :=
      Integrable.of_bound (stronglyMeasurable_comp_shrink hm0 hXm hfm).aestronglyMeasurable K
        (ae_of_all _ hb3)
    have hce3 := condExp_shrinkKernel hm0 hXm hfm hint3
    rw [← integral_condExp hm0, integral_congr_ae hce3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hnotA] with ω hωA
    simp only [Pi.zero_apply]
    rw [integral_smul, hθ₀ ω hωA, smul_zero]

/-- **A one-period density from conditional no arbitrage.** For an adapted `F`-valued price on a
finite measure space, conditional no arbitrage in period `t` (`NoArbitrageAt`) gives a one-period
density (`IsOnePeriodDensity`): no integrability of the price is asked, because the weight
`Z = σ⟪θ₀, Y⟫ / (1 + ‖ΔS‖)` makes `Z • ΔS` bounded. -/
theorem exists_isOnePeriodDensity {m0 : MeasurableSpace Ω} {𝓕 : Filtration ℕ m0} {ν : Measure Ω}
    [IsFiniteMeasure ν] {S : ℕ → Ω → F} {t : ℕ} (hS₁ : StronglyMeasurable[𝓕 (t + 1)] (S (t + 1)))
    (hS₀ : StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrageAt 𝓕 ν S t) :
    ∃ Z, IsOnePeriodDensity 𝓕 ν S t Z := by
  obtain ⟨Z, hZm, hZ01, hZpos, hZi, hZ⟩ := exists_onePeriodWeight (𝓕.mono t.le_succ) (𝓕.le (t + 1))
    (ν := ν) (X := S (t + 1) - S t) (hS₁.sub (hS₀.mono (𝓕.mono t.le_succ))) hNA
  exact ⟨Z, hZm, hZ01, ae_of_all _ hZpos, by simpa using hZi,
    fun g hg hgb ↦ by simpa using hZ g hg hgb⟩

end MathFinLib
