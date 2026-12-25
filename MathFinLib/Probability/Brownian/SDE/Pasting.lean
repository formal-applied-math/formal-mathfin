/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
public import MathFinLib.Probability.Brownian.SDE.WeakSolution

/-!
# From solutions on `[0, T]` with a square-integrable start to all solutions

An existence proof by iteration gives a solution on one interval `[0, T]`, from a start with a
second moment. Three steps lead from there to a solution on `[0, ∞)` from any start, and to a weak
solution from any initial law. No Lipschitz or Hölder condition is used. The second step asks that
the coefficients be integrable along continuous paths and that two solutions on one horizon agree.

* **Starts.** The start is cut into countably many bounded pieces, which are known at time zero, and
  the solutions are pasted.
* **Horizons.** Solutions on `[0, n]` for all `n` that agree with each other give one process, on a
  filtration that contains the null sets at time zero.
* **Laws.** Some space carries a Brownian family and a start with a given law, so a solution from
  every start gives a weak solution from every initial law.

## Main results

* `IsSDESolution.piecewise`, `SolvesSDE.piecewise`: countably many solutions may be pasted
  along a variable that is known at time zero.
* `exists_isSDESolution_of_forall_lintegral_sq_ne_top`: from square-integrable starts to all starts.
* `exists_path_of_forall_nat`: continuous adapted processes on `[0, n]` that agree with each other
  are glued to one random path.
* `exists_solvesSDE_of_forall_nat`: from each horizon to `[0, ∞)`.
* `exists_isWeakSolutionLaw_of_exists_solvesSDE`: from solutions to weak solutions with a given
  initial law.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.2.9

## Tags

stochastic differential equation, strong solution, weak solution, existence, pasting, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoLocalMartingale (nullsAlg exists_nullsAlg_of_ae)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonStopping
open scoped NNReal ENNReal

universe u v

section Vector

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0}
  {y : Ω → ι → ℝ}

/-! ### Pasting -/

section Paste

variable {I : Type*} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [IsProbabilityMeasure μ] in
/-- Integrands may be pasted along a variable with countably many values that is known at time
zero. -/
theorem LocalIto.PathwiseSquareIntegrable.piecewise {κ : Ω → I} (hκ : Measurable[ℱ 0] κ)
    {f : I → ℝ≥0 → Ω → ℝ} (hf : ∀ k, PathwiseSquareIntegrable ℱ T (f k)) :
    PathwiseSquareIntegrable ℱ T fun t ω ↦ f (κ ω) t ω where
  predictable := by
    have h1 : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ κ p.2 := by
      intro S hS
      have h2 := (measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) (hκ hS)).union
        (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := 0) (hκ hS))
      convert h2 using 1
      ext p
      have h3 : p.1 = 0 ∨ 0 < p.1 := (zero_le (a := p.1)).eq_or_lt.imp Eq.symm id
      simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, bot_eq_zero, mem_Ioi]
      tauto
    exact (LocalisationInMeasure.measurable_apply_countable (mΩ := ℱ.predictable)
      (f := fun k (p : ℝ≥0 × Ω) ↦ f k p.1 p.2) (fun k ↦ (hf k).predictable.measurable)
      h1).stronglyMeasurable
  integrable_sq ω := (hf (κ ω)).integrable_sq ω

/-- The integral of a pasted integrand is the pasted integral. -/
theorem LocalIto.localItoMod_piecewise {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {κ : Ω → I} (hκ : Measurable[ℱ 0] κ)
    {f : I → ℝ≥0 → Ω → ℝ} (hf : ∀ k, PathwiseSquareIntegrable ℱ T (f k))
    (hf' : PathwiseSquareIntegrable ℱ T fun t ω ↦ f (κ ω) t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hW hf' t ω = localItoMod hW (hf (κ ω)) t ω := by
  classical
  have hstop (k : I) : IsStop ℱ fun ω ↦ if κ ω = k then T else 0 := fun s ↦ by
    have h1 : MeasurableSet[ℱ s] {ω | κ ω = k} :=
      ℱ.mono zero_le _ (hκ (measurableSet_singleton k))
    by_cases hs : T ≤ s
    · convert @MeasurableSet.univ _ (ℱ s) using 1
      ext ω
      by_cases h : κ ω = k <;> simp [h, hs]
    · convert h1.compl using 1
      ext ω
      by_cases h : κ ω = k <;> simp [h, hs]
  filter_upwards [ae_all_iff.2 fun k ↦ localItoMod_eq_until hW hWc hf' (hf k) (hstop k)
    (ae_of_all _ fun ω t ht hle ↦ by
      by_cases h : κ ω = k
      · rw [h]
      · rw [ite_eq_right h] at hle
        exact absurd ht.1 hle.not_gt)] with ω h t ht
  exact h (κ ω) t ht (by rwa [ite_eq_left rfl])

/-- **Pasting.** Countably many solutions of one equation, pasted along a variable that is known at
time zero, are a solution. -/
theorem IsSDESolution.piecewise [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {κ : Ω → I} (hκ : Measurable[ℱ 0] κ)
    {y : I → Ω → ι → ℝ} {X : I → ℝ≥0 → Ω → ι → ℝ} (h : ∀ k, IsSDESolution hB b σ T (y k) (X k)) :
    IsSDESolution hB b σ T (fun ω ↦ y (κ ω) ω) (fun t ω ↦ X (κ ω) t ω) where
  adapted t := by
    have := Fintype.ofFinite ι
    exact (LocalisationInMeasure.measurable_apply_countable (mΩ := ℱ t) (f := fun k ω ↦ X k t ω)
      (fun k ↦ ((h k).adapted t).measurable) (hκ.mono (ℱ.mono zero_le) le_rfl)).stronglyMeasurable
  continuous ω := (h (κ ω)).continuous ω
  drift i ω := (h (κ ω)).drift i ω
  diffusion i j := LocalIto.PathwiseSquareIntegrable.piecewise hκ fun k ↦ (h k).diffusion i j
  equation := by
    filter_upwards [ae_all_iff.2 fun k ↦ (h k).equation, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      LocalIto.localItoMod_piecewise (hB.filtered j) (hBc j) hκ (fun k ↦ (h k).diffusion i j)
        (LocalIto.PathwiseSquareIntegrable.piecewise hκ fun k ↦ (h k).diffusion i j)]
      with ω h1 h2 t ht i
    rw [h1 (κ ω) t ht i]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (h2 i j t ht).symm

/-- **Pasting on `[0, ∞)`.** Countably many solutions of one equation, pasted along a variable that
is known at time zero, are a solution. -/
theorem SolvesSDE.piecewise [Finite ι] {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {κ : Ω → I} (hκ : Measurable[ℱ 0] κ)
    {X : I → Ω → C(ℝ≥0, ι → ℝ)} (h : ∀ k, SolvesSDE hB b σ (X k)) :
    SolvesSDE hB b σ fun ω ↦ X (κ ω) ω := fun T ↦ .piecewise hBc hκ fun k ↦ h k T

end Paste

/-! ### All starts and all horizons -/

/-- **From square-integrable starts to all starts.** If there is a solution on `[0, T]` from every
square-integrable start that is measurable at time zero, there is one from every start that is
measurable at time zero: the start is cut into countably many bounded pieces. -/
theorem exists_isSDESolution_of_forall_lintegral_sq_ne_top [Fintype ι]
    {hB : IsBrownianFamily B ℱ μ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : ∀ y : Ω → ι → ℝ, Measurable[ℱ 0] y → ∫⁻ ω, ‖y ω‖ₑ ^ 2 ∂μ ≠ ∞ →
      ∃ X, IsSDESolution hB b σ T y X) (hy : Measurable[ℱ 0] y) :
    ∃ X, IsSDESolution hB b σ T y X := by
  classical
  let κ (ω : Ω) : ℕ := ⌊‖y ω‖⌋₊
  have hκ : Measurable[ℱ 0] κ := Nat.measurable_floor.comp (measurable_norm.comp hy)
  let y' (k : ℕ) (ω : Ω) : ι → ℝ := if κ ω = k then y ω else 0
  have hy' (k : ℕ) : Measurable[ℱ 0] (y' k) :=
    Measurable.ite (hκ (measurableSet_singleton k)) hy (@measurable_const _ _ _ (ℱ 0) 0)
  have hy2 (k : ℕ) : ∫⁻ ω, ‖y' k ω‖ₑ ^ 2 ∂μ ≠ ∞ := by
    have hle (ω : Ω) : ‖y' k ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((k : ℝ) + 1) ^ 2 := by
      refine pow_le_pow_left₀ zero_le ?_ 2
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h : κ ω = k
      · simp only [y', ite_eq_left h]
        rw [← h]
        exact (Nat.lt_floor_add_one _).le
      · simp only [y', ite_eq_right h, norm_zero]
        positivity
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_const, measure_univ, mul_one]
    finiteness
  choose X hX using fun k ↦ h (y' k) (hy' k) (hy2 k)
  refine ⟨fun t ω ↦ X (κ ω) t ω, ?_⟩
  have h := IsSDESolution.piecewise hBc hκ hX
  have he : (fun ω ↦ y' (κ ω) ω) = y := by
    funext ω
    simp only [y', ite_true]
  rwa [he] at h

omit [IsProbabilityMeasure μ] in
/-- **Gluing processes from the horizons.** Let `Z n` be continuous adapted processes such that any
two of them agree almost surely on the smaller of their horizons `[0, n]`. On a filtration that
contains the null sets at time zero there is a continuous adapted process, given as a random path,
that agrees almost surely with `Z n` on `[0, n]` for every `n`. -/
theorem exists_path_of_forall_nat {F : Type*} [TopologicalSpace F] [Inhabited F]
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) {Z : ℕ → ℝ≥0 → Ω → F} (hZ : ∀ n, StronglyAdapted ℱ (Z n))
    (hZc : ∀ n ω, Continuous fun t ↦ Z n t ω)
    (h : ∀ m n : ℕ, m ≤ n → ∀ᵐ ω ∂μ, ∀ t ≤ (m : ℝ≥0), Z m t ω = Z n t ω) :
    ∃ X : Ω → C(ℝ≥0, F), StronglyAdapted ℱ (fun t ω ↦ X ω t) ∧
      ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0), X ω t = Z n t ω := by
  classical
  obtain ⟨S, hS, hSc, hSZ⟩ := exists_nullsAlg_of_ae (μ := μ)
    (p := fun ω ↦ ∀ m n : ℕ, m ≤ n → ∀ t ≤ (m : ℝ≥0), Z m t ω = Z n t ω)
    (ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun hmn ↦ h m n hmn)
  let X (t : ℝ≥0) (ω : Ω) : F := if ω ∈ S then Z ⌈t⌉₊ t ω else default
  have hXZ (ω : Ω) (hω : ω ∈ S) (n : ℕ) (t : ℝ≥0) (ht : t ≤ n) : X t ω = Z n t ω := by
    simp only [X, ite_eq_left hω]
    exact hSZ ω hω _ _ (Nat.ceil_le.2 ht) t (Nat.le_ceil t)
  have hXc (ω : Ω) : Continuous fun t ↦ X t ω := by
    by_cases hω : ω ∈ S
    · refine continuous_iff_continuousAt.2 fun t ↦ ((hZc (⌈t⌉₊ + 1) ω).continuousAt).congr ?_
      have ht : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ≥0) := by
        push_cast
        exact (Nat.le_ceil t).trans_lt (lt_add_one _)
      filter_upwards [Iio_mem_nhds ht] with s hs using (hXZ ω hω _ s hs.le).symm
    · simp only [X, ite_eq_right hω]
      exact continuous_const
  refine ⟨fun ω ↦ ⟨fun t ↦ X t ω, hXc ω⟩, fun t ↦ StronglyMeasurable.ite
    (ℱ.mono zero_le _ (h0 _ hS)) (hZ _ t) stronglyMeasurable_const, ?_⟩
  filter_upwards [mem_ae_iff.2 hSc] with ω hω using hXZ ω hω

/-- **Gluing the horizons.** Let the equation have a solution from `y` on each `[0, n]`, and let any
two of them agree. On a filtration that contains the null sets at time zero one continuous adapted
process then solves the equation on every horizon, and starts from `y` almost surely. -/
theorem exists_solvesSDE_of_forall_nat [Finite ι] (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {hB : IsBrownianFamily B ℱ μ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : IsPathIntegrableCoeff b σ)
    (hex : ∀ n : ℕ, ∃ X, IsSDESolution hB b σ n y X)
    (hu : ∀ (n : ℕ) (X X' : ℝ≥0 → Ω → ι → ℝ), IsSDESolution hB b σ n y X →
      IsSDESolution hB b σ n y X' → ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), X t ω = X' t ω) :
    ∃ X, SolvesSDE hB b σ X ∧ ∀ᵐ ω ∂μ, X ω 0 = y ω := by
  choose Z hZ using hex
  obtain ⟨X, hX, hXZ⟩ := exists_path_of_forall_nat h0 (fun n ↦ (hZ n).adapted)
    (fun n ↦ (hZ n).continuous) fun m n hmn ↦
      hu m _ _ (hZ m) ((hZ n).mono_horizon hBc (Nat.cast_le.2 hmn))
  refine ⟨X, (forall_isSDESolution_iff hBc).1 fun T ↦ ?_⟩
  exact ((hZ ⌈T⌉₊).congr hBc (hc _) hX (fun ω ↦ (X ω).continuous) (hXZ.mono fun ω h t ht ↦
    h _ t ht)).mono_horizon hBc (Nat.le_ceil T)

end Vector

/-! ### All initial laws -/

/-- **From solutions to weak solutions.** If on every filtered space that contains the null sets at
time zero there is a solution from every start that is known at time zero, then for each probability
measure `μ₀` on the state space there is a weak solution whose start has the law `μ₀`. -/
theorem exists_isWeakSolutionLaw_of_exists_solvesSDE {ι : Type u} {J : Type v} [Finite ι]
    [Fintype J] {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    (h : ∀ (Ω : Type max u v) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℝ≥0 mΩ) (B : J → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B ℱ P),
      (∀ j ω, Continuous fun t ↦ B j t ω) → nullsAlg mΩ P ≤ ℱ 0 → ∀ y : Ω → ι → ℝ,
        Measurable[ℱ 0] y → ∃ X, SolvesSDE hB b σ X ∧ ∀ᵐ ω ∂P, X ω 0 = y ω)
    (μ₀ : Measure (ι → ℝ)) [IsProbabilityMeasure μ₀] :
    ∃ Q, IsWeakSolutionLaw b σ Q ∧ Q.map (fun x ↦ x 0) = μ₀ := by
  obtain ⟨Ω, _, P, _, ℱ, B, ξ, hB, hBc, hξ, hξμ⟩ := exists_isBrownianFamily_start J μ₀
  obtain ⟨X, hX, hX0⟩ := h Ω P _ B hB.nullAugmentation hBc le_sup_right ξ
    (hξ.mono le_sup_left le_rfl)
  refine ⟨P.map X, ⟨Ω, _, P, _, _, B, _, X, hBc, hX, rfl⟩, ?_⟩
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) hX.measurable, ← hξμ]
  exact Measure.map_congr hX0

end MathFinLib.FilteredIto
