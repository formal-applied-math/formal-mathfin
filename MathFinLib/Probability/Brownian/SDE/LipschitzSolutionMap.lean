/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.MeasurableCluster
public import MathFinLib.Probability.Brownian.SDE.YamadaWatanabe
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# One solution map for all starts of a Lipschitz equation

Let the coefficients of `dX = b(t, X) dt + σ(t, X) dB` be Lipschitz, with a state in `ι → ℝ`, `ι`
finite, and a finite Brownian family `B`. There is one measurable `F` with `X = F (X₀, B)` almost
surely for every solution `X` on a space of a given universe, for every filtration and from every
start (`IsLipschitzCoeff.exists_solutionMap`). The Yamada–Watanabe theorem
(`SDEPathwiseUniqueOn.exists_solutionMap`) gives one `F` for each law of the start. To pass to all
starts, the maps for the points of a dense sequence are pasted: with starts at distance at most
`2 ^ (-n)` from `X₀`, taken from the sequence, the solutions converge almost surely to `X`, by the
stability bound `IsSDESolution.lintegral_iSup_sub_sq_le`.

`F (x, w)` is not claimed to be continuous in `x` for a fixed `w`. Solutions that are continuous in
the point they start from, on every path, are in `Probability/Brownian/SDE/ContinuousFlow.lean`
(`IsLipschitzCoeff.exists_continuous_solutions`), and their derivative in the point is in
`Probability/Brownian/SDE/FlowDerivative.lean`. For the continuity of the law in `x` see
`continuous_integral_solutionKernel` in `Probability/Brownian/SDE/LipschitzMarkov.lean`.

## Main results

* `SolvesSDE.ae_tendsto`: almost sure convergence of the solutions from starts that converge fast.
* `IsLipschitzCoeff.exists_solutionMap`: one solution map for all starts.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Sections 5.2 and 5.3

## Tags

stochastic differential equation, Lipschitz coefficients, solution map, strong solution,
dependence on the initial condition, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open TopologicalSpace (denseSeq denseRange_denseSeq)
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal

universe u v w

variable {Ω : Type w} {ι : Type u} {J : Type v} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {X : Ω → C(ℝ≥0, ι → ℝ)}

/-! ### Convergence of the paths -/

/-- **Almost sure convergence of the solutions.** If the start of `Z n` is within `2 ^ (-n)` of the
start of `X`, almost surely, then the paths of `Z n` converge almost surely to the path of `X`,
uniformly on each `[0, T]`. -/
theorem SolvesSDE.ae_tendsto (hc : IsLipschitzCoeff b σ) {hB : IsBrownianFamily B ℱ P}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {Z : ℕ → Ω → C(ℝ≥0, ι → ℝ)}
    (hZ : ∀ n, SolvesSDE hB b σ (Z n)) (hX : SolvesSDE hB b σ X)
    (h : ∀ n, ∀ᵐ ω ∂P, ‖Z n ω 0 - X ω 0‖ₑ ≤ 2⁻¹ ^ n) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (X ω)) := by
  have hsum : ∑' n, ∫⁻ ω, ‖Z n ω 0 - X ω 0‖ₑ ^ 2 ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, 2⁻¹ ^ n) ?_ (tsum_le_tsum fun n ↦ ?_)
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · refine (lintegral_mono_ae (g := fun _ ↦ 2⁻¹ ^ n) ((h n).mono fun ω hω ↦ ?_)).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
      have h1 : (2⁻¹ : ℝ≥0∞) ^ n ≤ 1 := pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)
      exact (pow_le_of_le_one zero_le (hω.trans h1) two_ne_zero).trans hω
  have h1 (N : ℕ) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ runningSup (fun t ↦ Z n ω t - X ω t) N ^ 2) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := hc N
    refine ae_tendsto_zero_of_tsum_lintegral_ne_top (fun n ↦ ?_) ?_
    · exact (aemeasurable_runningSup (fun s ↦
        (((hZ n).measurable_apply s).sub (hX.measurable_apply s)).mono
          (ℱ.le s) le_rfl |>.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ((Z n ω).continuous.sub (X ω).continuous).continuousOn)).pow_const 2
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := sdeConst ι J N K))
        hsum) ((tsum_le_tsum fun n ↦ (hZ n N).lintegral_iSup_sub_sq_le hBc hK.lipschitz_drift
          hK.lipschitz_diffusion (hX N)).trans_eq ENNReal.tsum_mul_left)
  filter_upwards [ae_all_iff.2 h1] with ω hω
  refine tendsto_of_runningSup_sub fun N ↦ ?_
  have h2 := (hω N).ennrpow_const ((2 : ℕ) : ℝ)⁻¹
  simpa only [ENNReal.pow_rpow_inv_natCast two_ne_zero,
    ENNReal.zero_rpow_of_pos (show (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹ by positivity)] using h2

/-! ### The solution map -/

/-- **One solution map for all starts.** For Lipschitz coefficients there is one measurable `F` such
that, on every space `Ω` of the universe `w`, for every filtration and every Brownian family `B`
with continuous paths,

* every solution `X` is `F (X₀, B)` almost surely, and
* for every start `y` that is known at time zero `F (y, B)` is almost surely the path of a solution
  from `y`, on the filtration with the null sets added.

Nothing is asked of the filtration, and no moment of the starts. -/
theorem IsLipschitzCoeff.exists_solutionMap (hc : IsLipschitzCoeff b σ) :
    ∃ F : (ι → ℝ) × C(ℝ≥0, J → ℝ) → C(ℝ≥0, ι → ℝ), Measurable F ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : J → ℝ≥0 → Ω → ℝ)
        (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω),
        (∀ X, SolvesSDE hB b σ X → ∀ᵐ ω ∂P, X ω = F (X ω 0, brownianPath hBc ω)) ∧
        ∀ y, Measurable[ℱ 0] y → ∃ Y, SolvesSDE hB.nullAugmentation b σ Y ∧
          ∀ᵐ ω ∂P, Y ω 0 = y ω ∧ Y ω = F (y ω, brownianPath hBc ω) := by
  suffices h : ∃ F : (ι → ℝ) × C(ℝ≥0, J → ℝ) → C(ℝ≥0, ι → ℝ), Measurable F ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : J → ℝ≥0 → Ω → ℝ)
        (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
        (X : Ω → C(ℝ≥0, ι → ℝ)), SolvesSDE hB b σ X →
          ∀ᵐ ω ∂P, X ω = F (X ω 0, brownianPath hBc ω) by
    obtain ⟨F, hF, hFX⟩ := h
    refine ⟨F, hF, fun Ω _ P _ ℱ B hB hBc ↦ ⟨hFX Ω P ℱ B hB hBc, fun y hy ↦ ?_⟩⟩
    obtain ⟨Y, hY, hY0⟩ := hc.exists_solvesSDE le_sup_right hB.nullAugmentation hBc
      (hy.mono le_sup_left le_rfl)
    refine ⟨Y, hY, ?_⟩
    filter_upwards [hFX Ω P _ B hB.nullAugmentation hBc Y hY, hY0] with ω h1 h2
    exact ⟨h2, by rw [← h2]; exact h1⟩
  -- for each point of a dense sequence one map, and for each `n` a near point of the sequence
  choose G hG hGX using fun k : ℕ ↦ hc.sdePathwiseUnique.exists_solutionMap.{u, v, w}
    hc.isPathIntegrableCoeff .univ (Measure.dirac (denseSeq (ι → ℝ) k))
  have hd (n : ℕ) (x : ι → ℝ) :
      ∃ k, ‖denseSeq (ι → ℝ) k - x‖ₑ < 2⁻¹ ^ n := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := EMetric.mem_closure_iff.1
      ((denseRange_denseSeq (ι → ℝ)) x) (2⁻¹ ^ n) (ENNReal.pow_pos (by norm_num) n)
    exact ⟨k, by rwa [← eDist_eq_eNorm_sub, edist_comm]⟩
  choose κ hκ hκx using fun n : ℕ ↦ exists_measurable_nat_find
    (fun (x : ι → ℝ) k ↦ ‖denseSeq (ι → ℝ) k - x‖ₑ < 2⁻¹ ^ n)
    fun k ↦ measurableSet_lt (by fun_prop) measurable_const
  let Φ (n : ℕ) (p : (ι → ℝ) × C(ℝ≥0, J → ℝ)) : C(ℝ≥0, ι → ℝ) :=
    G (κ n p.1) (denseSeq (ι → ℝ) (κ n p.1), p.2)
  have hΦ (n : ℕ) : Measurable (Φ n) := by
    have h1 : Measurable fun q : ℕ × C(ℝ≥0, J → ℝ) ↦
        G q.1 (denseSeq (ι → ℝ) q.1, q.2) :=
      measurable_from_prod_countable_right fun k ↦
        (hG k).comp (measurable_prodMk_left (x := denseSeq (ι → ℝ) k))
    exact h1.comp (((hκ n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p ↦ limUnder atTop fun n ↦ Φ n p,
    (StronglyMeasurable.limUnder fun n ↦ (hΦ n).stronglyMeasurable).measurable,
    fun Ω _ P _ ℱ B hB hBc X hX ↦ ?_⟩
  -- the null sets are added, so that there is a solution from each point of the sequence
  have hX' := hX.nullAugmentation hBc
  choose Y hY hY0 using fun k : ℕ ↦ hc.exists_solvesSDE le_sup_right hB.nullAugmentation hBc
    (y := fun _ ↦ denseSeq (ι → ℝ) k) measurable_const
  have hYG (k : ℕ) : ∀ᵐ ω ∂P,
      Y k ω = G k (denseSeq (ι → ℝ) k, brownianPath hBc ω) := by
    filter_upwards [(hGX k Ω P _ B _ hBc (Y k) (hY k) (ae_of_all _ fun _ ↦ mem_univ _)
      (hasLaw_dirac_of_ae_eq (hY0 k)).map_eq).1, hY0 k] with ω h1 h2
    rw [h1, h2]
  have hlim := SolvesSDE.ae_tendsto hc hBc (Z := fun n ω ↦ Y (κ n (X ω 0)) ω)
    (fun n ↦ .piecewise hBc ((hκ n).comp (hX'.measurable_apply 0)) hY) hX' fun n ↦
      (ae_all_iff.2 hY0).mono fun ω h ↦ by rw [h]; exact (hκx n _ (hd n _)).le
  filter_upwards [hlim, ae_all_iff.2 hYG] with ω h1 h2
  have h3 : (fun n ↦ Φ n (X ω 0, brownianPath hBc ω)) = fun n ↦ Y (κ n (X ω 0)) ω :=
    funext fun n ↦ (h2 _).symm
  simp only [h3]
  exact h1.limUnder_eq.symm

end MathFinLib.FilteredIto
