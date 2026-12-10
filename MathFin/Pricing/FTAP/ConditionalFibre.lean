/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Pricing.FTAP.TikhonovPotential
public import MathFin.Probability.Analysis.MeasurableCluster
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The fibre analysis of the conditional one-period theorem

Let `κ` be a Markov kernel from `(Ω, m)` to a finite-dimensional space `F` whose fibres live in the
unit ball: the regular conditional law, given a sub-σ-algebra `m`, of a bounded one-period gain.
For `ε_n = 1 / (n + 1)` let `θ n ω` minimise the regularised softplus potential of the fibre
`κ ω` (`TikhonovPotential.lean`), measurably in `ω`. This file proves the two facts about the
sequence `θ n` that need no measure on `Ω` at all, both with the measurable cluster point
`exists_measurable_mapClusterPt`:

* **Escape** (`exists_escape_direction`): off the `m`-measurable set `A` where `‖θ n ω‖` is
  unbounded, the sequence is bounded; on `A`, a measurable unit vector `η` has fibres with
  `⟪η, y⟫ ≤ 0` almost surely but not `⟪η, y⟫ = 0` almost surely. That is a conditional arbitrage
  `-η` on `A`, to be excluded by conditional no arbitrage.
* **Limit** (`exists_measurable_integral_logistic_eq_zero`): a measurable `θ₀` with
  `∫ σ⟪θ₀ ω, y⟫ • y ∂κ ω = 0` at every `ω` off `A`, the first-order condition without the
  regularisation, since `ε_n θ n ω → 0` where `θ n ω` stays bounded.

## Main definitions

* `tikhonovWeight n`: the regularisation weight `1 / (n + 1)`.
* `IsTikhonovMinimiser κ θ`: `θ n ω` minimises the weight-`n` Tikhonov potential of the fibre `κ ω`.

## Main results

* `exists_escape_direction`
* `exists_measurable_integral_logistic_eq_zero`

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2

## Tags

fundamental theorem of asset pricing, Dalang–Morton–Willinger, measurable selection, cluster
point, conditional one-period market, JEL G13, MSC 91G20, MSC 60G42
-/

@[expose] public section

namespace MathFin.OnePeriodVector

open MeasureTheory ProbabilityTheory Filter Topology

/-- A cluster value of a sequence that tends to a limit is that limit. -/
lemma eq_of_mapClusterPt_of_tendsto {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {u : α → β} {x c : β} (hx : MapClusterPt x l u) (hu : Tendsto u l (𝓝 c)) :
    x = c :=
  eq_of_nhds_neBot (ClusterPt.mono hx hu)

/-- The regularisation weights `ε_n = 1 / (n + 1)`. -/
noncomputable def tikhonovWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma tikhonovWeight_pos (n : ℕ) : 0 < tikhonovWeight n := by
  unfold tikhonovWeight; positivity

lemma tendsto_tikhonovWeight : Tendsto tikhonovWeight atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma integrable_id_of_norm_le_one {ρ : Measure F} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ y ∂ρ, ‖y‖ ≤ 1) : Integrable (fun y : F ↦ y) ρ :=
  Integrable.mono' (integrable_const (1 : ℝ)) aestronglyMeasurable_id
    (by filter_upwards [h] with y hy; simpa using hy)

/-- The first-order map `θ ↦ ∫ σ⟪θ, y⟫ • y ∂ρ` is continuous. -/
lemma continuous_integral_logistic_smul {ρ : Measure F} [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun y : F ↦ y) ρ) :
    Continuous fun θ : F ↦ ∫ y, logistic (inner ℝ θ y) • y ∂ρ :=
  continuous_of_dominated (bound := fun y ↦ ‖y‖)
    (fun θ ↦ (integrable_logistic_smul hρ θ).aestronglyMeasurable)
    (fun θ ↦ Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (logistic_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (logistic_lt_one _).le)
    hρ.norm
    (Filter.Eventually.of_forall fun y ↦
      (continuous_logistic.comp (continuous_id.inner continuous_const)).smul continuous_const)

section Fibre

variable {Ω : Type*} {m : MeasurableSpace Ω} (κ : Kernel Ω F) [IsMarkovKernel κ]

/-- `θ n ω` minimises the regularised softplus potential of the fibre `κ ω` with weight
`ε_n`, for every `n` and `ω`. -/
def IsTikhonovMinimiser (θ : ℕ → Ω → F) : Prop :=
  ∀ n ω θ', tikhonovPotential (κ ω) (tikhonovWeight n) (θ n ω) ≤
    tikhonovPotential (κ ω) (tikhonovWeight n) θ'

variable {κ}

/-- **Escape.** Off the measurable set `A` where `‖θ n ω‖` is unbounded the sequence is bounded;
on `A` there is a measurable unit vector `η` whose fibres satisfy `⟪η, y⟫ ≤ 0` almost surely but
not `⟪η, y⟫ = 0` almost surely, so that `-η` is a one-period arbitrage of the fibre. -/
theorem exists_escape_direction (hκ : ∀ ω, ∀ᵐ y ∂κ ω, ‖y‖ ≤ 1) {θ : ℕ → Ω → F}
    (hθm : ∀ n, Measurable (θ n)) (hθ : IsTikhonovMinimiser κ θ) :
    ∃ (A : Set Ω) (η : Ω → F), MeasurableSet A ∧ Measurable η ∧
      (∀ ω, ω ∉ A → ∃ K : ℝ, ∀ n, ‖θ n ω‖ ≤ K) ∧
      ∀ ω ∈ A, ‖η ω‖ = 1 ∧ (∀ᵐ y ∂κ ω, inner ℝ (η ω) y ≤ (0 : ℝ)) ∧
        ¬ ∀ᵐ y ∂κ ω, inner ℝ (η ω) y = (0 : ℝ) := by
  classical
  have hint ω : Integrable (fun y : F ↦ y) (κ ω) := integrable_id_of_norm_le_one (hκ ω)
  obtain ⟨A, hAdef⟩ : ∃ A : Set Ω, A = {ω | ∀ K : ℕ, ∃ n, (K : ℝ) < ‖θ n ω‖} := ⟨_, rfl⟩
  have hA : MeasurableSet A := by
    have : A = ⋂ K : ℕ, ⋃ n, {ω | (K : ℝ) < ‖θ n ω‖} := by ext ω; simp [hAdef]
    rw [this]
    exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_lt measurable_const (hθm n).norm
  choose T hTm hTs using fun k : ℕ ↦ exists_measurable_nat_find
    (fun ω n ↦ (k : ℝ) < ‖θ n ω‖) fun i ↦ measurableSet_lt measurable_const (hθm i).norm
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℕ → Ω → F, ∀ k ω, ϑ k ω = θ (T k ω) ω := ⟨_, fun _ _ ↦ rfl⟩
  have hϑm k : Measurable (ϑ k) := by
    have : ϑ k = fun ω ↦ θ (T k ω) ω := funext (hϑ k)
    rw [this]
    exact (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ θ p.1 p.2) hθm).comp
      ((hTm k).prodMk measurable_id)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Ω → F, ∀ k ω, u k ω = (‖ϑ k ω‖)⁻¹ • ϑ k ω := ⟨_, fun _ _ ↦ rfl⟩
  have hum k : Measurable (u k) := by
    have : u k = fun ω ↦ (‖ϑ k ω‖)⁻¹ • ϑ k ω := funext (hu k)
    rw [this]
    exact ((hϑm k).norm.inv).smul (hϑm k)
  have hub ω : Bornology.IsBounded (Set.range fun k ↦ u k ω) := by
    refine (Metric.isBounded_closedBall (x := (0 : F)) (r := 1)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]
    show ‖u k ω‖ ≤ 1
    rw [hu k ω, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖ϑ k ω‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  obtain ⟨η, hηm, hηc⟩ := exists_measurable_mapClusterPt u hum hub
  refine ⟨A, η, hA, hηm, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [hAdef] at hω
    simp only [Set.mem_setOf_eq, not_forall, not_exists, not_lt] at hω
    obtain ⟨K, hK⟩ := hω
    exact ⟨K, hK⟩
  · have hω' : ∀ K : ℕ, ∃ n, (K : ℝ) < ‖θ n ω‖ := by rw [hAdef] at hω; exact hω
    have hbig (k : ℕ) : (k : ℝ) < ‖ϑ k ω‖ := by rw [hϑ]; exact hTs k ω (hω' k)
    have hne k : ‖ϑ k ω‖ ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg k) (hbig k)).ne'
    have hnorm k : ‖u k ω‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne k)]
    have h1 : ‖η ω‖ = 1 :=
      eq_of_mapClusterPt_of_tendsto ((hηc ω).continuousAt_comp continuous_norm.continuousAt)
        (by simp only [Function.comp_def, hnorm]; exact tendsto_const_nhds)
    -- the positive-gain average of the directions tends to `0`
    have hcont := continuous_gainsPos (κ ω) (fun y : F ↦ y) (hint ω)
    have hscale (c : ℝ) (hc : 0 ≤ c) (v : F) :
        ∫ y, max (inner ℝ (c • v) y) 0 ∂κ ω = c * ∫ y, max (inner ℝ v y) 0 ∂κ ω := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [real_inner_smul_left]
      rw [mul_max_of_nonneg _ _ hc, mul_zero]
    have hgp_le k : ∫ y, max (inner ℝ (u k ω) y) 0 ∂κ ω ≤ 2 / ‖ϑ k ω‖ := by
      have h2 := integral_posPart_inner_le_two (hint ω) (tikhonovWeight_pos (T k ω)).le
        (hθ (T k ω) ω)
      rw [← hϑ k ω] at h2
      rw [hu, hscale _ (inv_nonneg.2 (norm_nonneg _))]
      calc (‖ϑ k ω‖)⁻¹ * ∫ y, max (inner ℝ (ϑ k ω) y) 0 ∂κ ω ≤ (‖ϑ k ω‖)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (norm_nonneg _))
        _ = 2 / ‖ϑ k ω‖ := by ring
    have hlim : Tendsto (fun k ↦ ∫ y, max (inner ℝ (u k ω) y) 0 ∂κ ω) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
        (Filter.Eventually.of_forall fun k ↦ integral_nonneg fun y ↦ le_max_right _ _)
        (eventually_atTop.2 ⟨1, fun k hk ↦ (hgp_le k).trans ?_⟩)
      exact div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast hk : (0 : ℝ) < k) (hbig k).le
    have h2 : ∫ y, max (inner ℝ (η ω) y) 0 ∂κ ω = 0 :=
      eq_of_mapClusterPt_of_tendsto
        ((hηc ω).continuousAt_comp (f := fun θ' : F ↦ ∫ y, max (inner ℝ θ' y) 0 ∂κ ω)
          hcont.continuousAt) hlim
    have hmaxint := integrable_posPart_inner (κ ω) (fun y : F ↦ y) (hint ω) (η ω)
    have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ le_max_right _ _) hmaxint).1 h2
    refine ⟨h1, ?_, fun H ↦ ?_⟩
    · filter_upwards [hae] with y hy
      exact (le_max_left _ _).trans (le_of_eq hy)
    · -- a redundant direction cannot be a limit of minimisers, which are orthogonal to it
      have horth k : inner ℝ (u k ω) (η ω) = (0 : ℝ) := by
        have := inner_eq_zero_of_inner_ae_eq_zero (hint ω) (tikhonovWeight_pos (T k ω))
          (hθ (T k ω) ω) H
        rw [hu, real_inner_smul_left, hϑ, this, mul_zero]
      have h3 : inner ℝ (η ω) (η ω) = (0 : ℝ) :=
        eq_of_mapClusterPt_of_tendsto
          ((hηc ω).continuousAt_comp (f := fun v : F ↦ inner ℝ v (η ω))
            (continuous_id.inner continuous_const :
              Continuous fun v : F ↦ inner ℝ v (η ω)).continuousAt)
          (by simp only [Function.comp_def, horth]; exact tendsto_const_nhds)
      rw [real_inner_self_eq_norm_sq, h1] at h3
      norm_num at h3

/-- **Limit.** If `θ n ω` stays bounded off `A`, a measurable `θ₀` solves the unregularised
first-order condition `∫ σ⟪θ₀ ω, y⟫ • y ∂κ ω = 0` at every `ω` off `A`: it is a cluster point
of `θ n ω`, and `ε_n θ n ω → 0` along a bounded sequence. -/
theorem exists_measurable_integral_logistic_eq_zero (hκ : ∀ ω, ∀ᵐ y ∂κ ω, ‖y‖ ≤ 1)
    {θ : ℕ → Ω → F} (hθm : ∀ n, Measurable (θ n)) (hθ : IsTikhonovMinimiser κ θ)
    {A : Set Ω} (hA : MeasurableSet A) (hb : ∀ ω, ω ∉ A → ∃ K : ℝ, ∀ n, ‖θ n ω‖ ≤ K) :
    ∃ θ₀ : Ω → F, Measurable θ₀ ∧ ∀ ω, ω ∉ A → ∫ y, logistic (inner ℝ (θ₀ ω) y) • y ∂κ ω = 0 := by
  classical
  have hint ω : Integrable (fun y : F ↦ y) (κ ω) := integrable_id_of_norm_le_one (hκ ω)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Ω → F, ∀ n ω, u n ω = if ω ∈ A then 0 else θ n ω :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hum n : Measurable (u n) := by
    have : u n = fun ω ↦ if ω ∈ A then 0 else θ n ω := funext (hu n)
    rw [this]
    exact Measurable.ite hA measurable_const (hθm n)
  have hub ω : Bornology.IsBounded (Set.range fun n ↦ u n ω) := by
    by_cases hω : ω ∈ A
    · simp [hu, hω]
    · obtain ⟨K, hK⟩ := hb ω hω
      refine (Metric.isBounded_closedBall (x := (0 : F)) (r := K)).subset ?_
      rintro _ ⟨n, rfl⟩
      simpa [hu, hω] using hK n
  obtain ⟨θ₀, hθ₀m, hθ₀c⟩ := exists_measurable_mapClusterPt u hum hub
  refine ⟨θ₀, hθ₀m, fun ω hω ↦ ?_⟩
  obtain ⟨K, hK⟩ := hb ω hω
  have hfoc n : ∫ y, logistic (inner ℝ (u n ω) y) • y ∂κ ω = -(tikhonovWeight n • θ n ω) := by
    have := integral_logistic_smul_add_smul_eq_zero (hint ω) (hθ n ω)
    rw [hu, if_neg hω]
    exact eq_neg_of_add_eq_zero_left this
  have hlim : Tendsto (fun n ↦ ∫ y, logistic (inner ℝ (u n ω) y) • y ∂κ ω) atTop (𝓝 0) := by
    simp only [hfoc]
    refine squeeze_zero_norm (a := fun n ↦ tikhonovWeight n * K) (fun n ↦ ?_) ?_
    · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (tikhonovWeight_pos n)]
      exact mul_le_mul_of_nonneg_left (hK n) (tikhonovWeight_pos n).le
    · simpa using tendsto_tikhonovWeight.mul_const K
  exact eq_of_mapClusterPt_of_tendsto
    ((hθ₀c ω).continuousAt_comp
      (f := fun θ' : F ↦ ∫ y, logistic (inner ℝ θ' y) • y ∂κ ω)
      (continuous_integral_logistic_smul (hint ω)).continuousAt) hlim

/-- The regularised potential of the fibres is measurable in the base point. -/
lemma measurable_tikhonovPotential (ε : ℝ) (θ : F) :
    Measurable fun ω ↦ tikhonovPotential (κ ω) ε θ := by
  have h : Measurable fun p : Ω × F ↦ softplus (inner ℝ θ p.2) :=
    continuous_softplus.measurable.comp (measurable_const.inner measurable_snd)
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    h.stronglyMeasurable).measurable.add measurable_const

/-- **Measurable minimisers.** The regularised potentials of fibres in the unit ball have
minimisers `θ n ω` that are measurable in `ω`. -/
theorem exists_tikhonovMinimiser (hκ : ∀ ω, ∀ᵐ y ∂κ ω, ‖y‖ ≤ 1) :
    ∃ θ : ℕ → Ω → F, (∀ n, Measurable (θ n)) ∧ IsTikhonovMinimiser κ θ := by
  have hint ω : Integrable (fun y : F ↦ y) (κ ω) := integrable_id_of_norm_le_one (hκ ω)
  choose θ hθm hθ using fun n : ℕ ↦ exists_measurable_isMinOn
    (f := fun ω θ ↦ tikhonovPotential (κ ω) (tikhonovWeight n) θ)
    (fun θ ↦ measurable_tikhonovPotential (tikhonovWeight n) θ)
    (fun ω ↦ continuous_tikhonovPotential (hint ω) _)
    (fun ω ↦ tendsto_tikhonovPotential_cocompact (tikhonovWeight_pos n))
  exact ⟨θ, hθm, fun n ω θ' ↦ isMinOn_univ_iff.mp (hθ n ω) θ'⟩

open Classical in
/-- The integrand `ω, y ↦ 1_A(ω) φ⟪η ω, y⟫` is jointly measurable. -/
lemma stronglyMeasurable_uncurry_ite {A : Set Ω} (hA : MeasurableSet A) {η : Ω → F}
    (hη : Measurable η) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    StronglyMeasurable (Function.uncurry fun ω y ↦
      if ω ∈ A then φ (inner ℝ (η ω) y) else 0) :=
  (Measurable.ite (measurable_fst hA) (hφ.comp ((hη.comp measurable_fst).inner measurable_snd))
    measurable_const).stronglyMeasurable

/-- The integrand `ω, y ↦ g ω • σ⟪θ₀ ω, y⟫ • y` is jointly measurable. -/
lemma stronglyMeasurable_uncurry_logistic {g : Ω → ℝ} (hg : Measurable g) {θ₀ : Ω → F}
    (hθ₀ : Measurable θ₀) :
    StronglyMeasurable (Function.uncurry fun ω y ↦
      g ω • (logistic (inner ℝ (θ₀ ω) y) • y)) :=
  ((hg.comp measurable_fst).smul
    ((continuous_logistic.measurable.comp ((hθ₀.comp measurable_fst).inner measurable_snd)).smul
      measurable_snd)).stronglyMeasurable

end Fibre

end MathFin.OnePeriodVector
