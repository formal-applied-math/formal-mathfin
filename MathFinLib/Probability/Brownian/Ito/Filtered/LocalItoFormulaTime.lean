/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Probability.Analysis.PartialDerivatives
public import MathFinLib.Probability.Martingales.Semimartingale.PathwiseIto
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Itô's formula in time and space for several Brownian drivers

Let `Y = localState hB y a hL` be the state with continuous adapted coefficients and an initial
value known at time zero. Let `f(t, x)` be once continuously differentiable in time and twice in
space for `x` in an open set `D`, and let almost every path of `Y` stay in `D` up to `T`. Then
almost surely, at every `t ≤ T`,

`f(t,Y_t) = f(0,y) + ∫₀ᵗ (∂ₜf + ∑ᵢ ∂ᵢf aᵢ + ½ ∑ᵢₖ ∂ᵢ∂ₖf ∑ₘ bᵢₘ bₖₘ) ds + ∑ᵢⱼ ∫₀ᵗ ∂ᵢf bᵢⱼ dBʲ`,

with all derivatives at `(s, Y_s)` and the stochastic integrals taken as `localItoMod`. The initial
σ-algebra of the filtration is assumed to contain the `μ`-null sets.

The proof goes path by path, by Föllmer's formula (`HasCovariationAlong.ito_formula`). Along a
subsequence of the grids `T i 2⁻ᵐ` almost every path of `Y` has the covariation
`∫₀ᵗ ∑ₘ bᵢₘ bₖₘ ds`, by the formula for the products of two coordinates
(`ito_formula_localState_gradient`). Föllmer's formula then gives the limit of the sums with left
end points of `∂ᵢf(s, Y_s)` against `Yᵢ`. In probability these sums converge to the drift integrals
and the stochastic integrals.

Compared with the Itô formulas on the natural filtration of one Brownian motion (such as
`ito_formula_unrestricted` and `ito_formula_adapted_unbounded_process`), these ask for the null
sets at time zero and for coefficients with continuous paths, and write the stochastic term with
`localItoMod` instead of an `L²` Itô integral.  They allow a random start, several drivers and, in
the first form, a function that is given on an open set only.

## Main results

* `tendstoInMeasure_pathLeftSum_localItoMod`: the sums with left end points of a continuous adapted
  process against `∫ b dB` converge in probability to `∫ σ b dB`.
* `exists_hasCovariationAlong_localState`: the covariation of the state along a subsequence of the
  grids.
* `ito_formula_localState_of_isC12On`: the formula on an open set.
* `ito_formula_localState_c12`: the formula for a function with continuous partial derivatives on
  the whole space.
* `exists_isLocalMartingale_of_localState_time_drift_eq_zero`

The case of one state and one driver is in `Filtered.LocalItoFormulaScalar`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6
* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981]

## Tags

Itô formula, time-dependent, local martingale, pathwise Itô calculus, open set, MSC 60H05,
MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.CommonClock
  MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonRiemann
  MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonProcessGeneral
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- The local integral of the constant `0` is zero at all times of `[0,T]` at once. -/
theorem localItoMod_eq_zero {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (h : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (0 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB h t ω = 0 := by
  filter_upwards [localItoMod_eq_continuousMod hB hBc h 0 (Lp.coeFn_zero _ _ _),
    itoContinuousMod_zero_kernel hB hBc T] with ω h₁ h₂ t ht
  exact (h₁ t ht).trans (h₂ t ht)

/-! ### Left-point sums against a local Itô integral -/

section LeftSums

variable {B σ b : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}

/-- The sum with left end points over the grid `T i 2⁻ᵐ`, `i ≤ m 2ᵐ`, stopped at `t ≤ T`, is the sum
over the partition of `[0, T]` into `2ᵐ` equal parts. -/
private lemma pathLeftSum_eq_sum_unifPart (x z : ℝ≥0 → ℝ) (ht : t ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    pathLeftSum z x (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t
      = ∑ k ∈ Finset.range (2 ^ m), z (unifPart T (2 ^ m) k)
        * (x (min (unifPart T (2 ^ m) (k + 1)) t) - x (min (unifPart T (2 ^ m) k) t)) := by
  have hn (i : ℕ) : T * ((i : ℝ≥0) / 2 ^ m) = unifPart T (2 ^ m) i := by
    rw [unifPart, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
  simp only [pathLeftSum, hn]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_mul_of_pos_left _ hm))
    fun i _ hi ↦ ?_).symm
  have h1 : t ≤ unifPart T (2 ^ m) i := ht.trans <| (unifPart_self T (by positivity)).symm.trans_le
    (unifPart_mono T _ (not_lt.1 fun h ↦ hi (Finset.mem_range.2 h)))
  rw [min_eq_right h1, min_eq_right (h1.trans (unifPart_mono T _ i.le_succ)), sub_self, mul_zero]

/-- The bounded case of `tendstoInMeasure_pathLeftSum_localItoMod`. -/
private lemma tendstoInMeasure_pathLeftSum_of_bounded (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω) {C C' : ℝ} (hC : ∀ t ω, |σ t ω| ≤ C)
    (hC' : ∀ t ω, |b t ω| ≤ C') (hb : PathwiseSquareIntegrable ℱ T b)
    (h : PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω * b s ω) (ht : t ≤ T) :
    TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (localItoMod hB hb · ω)
      (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB h t) := by
  have hBm := hB.measurable_eval
  have hσm (s : ℝ≥0) : Measurable[ℱ s] (σ s) := (hσ s).measurable
  have hσP : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 :=
    (PathwiseSquareIntegrable.ofContinuous (T := T) hσ hσc).predictable.measurable
  have hτ : IsStop ℱ fun _ : Ω ↦ t := fun r ↦ MeasurableSet.const _
  -- the kernel of `b`, and the one stopped at `t`
  let φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) := mulKernel T hb.predictable.measurable hC'
    (oneKernel T)
  let ψ := stopKernel T hτ φ
  have h1 : ⇑φ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry b := by
    filter_upwards [coeFn_mulKernel T hb.predictable.measurable hC' (oneKernel (μ := μ) T),
      coeFn_oneKernel (μ := μ) (ℱ := ℱ) T] with p h1 h2
    rw [h1, h2, mul_one]
    rfl
  have h2 : ∀ᵐ ω ∂μ, ∀ s ≤ T, itoContinuousMod T hBm ψ s ω = localItoMod hB hb (min s t) ω := by
    filter_upwards [localItoMod_eq_continuousMod hB hBc hb φ h1,
      itoContinuousMod_stopKernel hB T hBm hBc hτ φ] with ω h1 h2 s hs
    rw [h2 s hs, h1 _ ((min_le_left s t).trans hs)]
  -- the limit of the sums
  have h3 : mulKernel T hσP hC ψ = stopKernel T hτ (mulKernel T hσP hC φ) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_mulKernel T hσP hC ψ, coeFn_stopKernel T hτ (mulKernel T hσP hC φ),
      coeFn_mulKernel T hσP hC φ, coeFn_stopKernel T hτ φ] with p a b c d
    rw [a, b, c, d]
    ring
  have h4 : ⇑(mulKernel T hσP hC φ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry fun s ω ↦ σ s ω * b s ω := by
    filter_upwards [coeFn_mulKernel T hσP hC φ, h1] with p a b
    rw [a, b]
    rfl
  have h5 : itoIntegralCLMT hB T (mulKernel T hσP hC ψ) =ᵐ[μ] localItoMod hB h t := by
    rw [← itoProcessCLM_terminal_eq, h3]
    filter_upwards [itoContinuousMod_modification hB T hBm hBc
      (stopKernel T hτ (mulKernel T hσP hC φ)) le_rfl,
      itoContinuousMod_stopKernel hB T hBm hBc hτ (mulKernel T hσP hC φ),
      localItoMod_eq_continuousMod hB hBc h _ h4] with ω a b c
    rw [← a, b T le_rfl, min_eq_right ht, c t ht]
  have h6 : TendstoInMeasure μ (fun n ↦ ⇑(itoIntegralCLMT hB T (frozenKernel T n hBm σ hσm C hC ψ)))
      atTop (localItoMod hB h t) :=
    (tendstoInMeasure_of_tendsto_Lp (((itoIntegralCLMT hB T).continuous.tendsto _).comp
      (tendsto_frozenKernel T hBm hσm hσP hC (ae_of_all _ fun ω ↦ (hσc ω).continuousOn)
        ψ))).congr_right h5
  refine (h6.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr' ?_ ae_eq_rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  filter_upwards [frozenSum_eq_itoIntegral hB T (2 ^ m) hBm hBc σ hσm C hC ψ, h2] with ω a b
  rw [pathLeftSum_eq_sum_unifPart _ _ ht hm]
  refine a.symm.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk := Finset.mem_range.1 hk
  rw [b _ (unifPart_le_T hk), b _ (unifPart_le_T hk.le)]

/-- **Left-point sums against a local Itô integral.** Let `σ` and `b` be adapted with continuous
paths and `N = ∫ b dB`. The sums `∑ σ(tₖ) (N(tₖ₊₁ ∧ t) - N(tₖ ∧ t))` over the grids `T i 2⁻ᵐ`
converge in probability to `∫₀ᵗ σ b dB`, at each time `t ≤ T`. For `b = 1` these are the sums
against the Brownian motion. -/
theorem tendstoInMeasure_pathLeftSum_localItoMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω) (hb : StronglyAdapted ℱ b)
    (hbc : ∀ ω, Continuous fun t ↦ b t ω) (hbL : PathwiseSquareIntegrable ℱ T b)
    (h : PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω * b s ω) (hT : 0 < T) (ht : t ≤ T) :
    TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (localItoMod hB hbL · ω)
      (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB h t) := by
  -- cut both processes to `[-N, N]`
  have hc {u : ℝ≥0 → Ω → ℝ} (hu : StronglyAdapted ℱ u) (N : ℕ) :
      StronglyAdapted ℱ fun s ω ↦ clampM N (u s ω) :=
    fun s ↦ (continuous_clampM N).comp_stronglyMeasurable (hu s)
  have hcc {u : ℝ≥0 → Ω → ℝ} (hu : ∀ ω, Continuous fun t ↦ u t ω) (N : ℕ) (ω : Ω) :
      Continuous fun s ↦ clampM N (u s ω) := (continuous_clampM N).comp (hu ω)
  have hbN (N : ℕ) : PathwiseSquareIntegrable ℱ T fun s ω ↦ clampM N (b s ω) :=
    .ofContinuous (hc hb N) (hcc hbc N)
  have hσbN (N : ℕ) :
      PathwiseSquareIntegrable ℱ T fun s ω ↦ clampM N (σ s ω) * clampM N (b s ω) :=
    .ofContinuous (fun s ↦ (hc hσ N s).mul (hc hb N s)) fun ω ↦ (hcc hσc N ω).mul (hcc hbc N ω)
  have hEc (ω : Ω) : Continuous fun s ↦ |σ s ω| + |b s ω| := (hσc ω).abs.add (hbc ω).abs
  obtain ⟨τ, hτ, -, hτE, hτT⟩ := exists_isStop_abs_le (ℱ := ℱ) (E := fun s ω ↦ |σ s ω| + |b s ω|)
    (fun s ↦ (continuous_abs.comp_stronglyMeasurable (hσ s)).add
      (continuous_abs.comp_stronglyMeasurable (hb s))) hEc T
  have hE (N : ℕ) (ω : Ω) (s : ℝ≥0) (h : |(|σ s ω| + |b s ω|)| ≤ N) :
      clampM N (σ s ω) = σ s ω ∧ clampM N (b s ω) = b s ω := by
    have h1 := (le_abs_self _).trans h
    exact ⟨clampM_eq_self (by linarith [abs_nonneg (b s ω)]),
      clampM_eq_self (by linarith [abs_nonneg (σ s ω)])⟩
  -- on the event `τ N = T` nothing is cut on `[0, T]`
  have hA : Tendsto (fun N ↦ μ {ω | τ N ω = T}ᶜ) atTop (𝓝 0) := by
    have hm (N : ℕ) : MeasurableSet {ω | τ N ω = T}ᶜ := by
      have : Measurable (τ N) := measurable_of_Iic fun r ↦ ℱ.le r _ (hτ N r)
      exact (this (measurableSet_singleton T)).compl
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      (A := (∅ : Set Ω)) MeasurableSet.empty hm
      (ae_of_all _ fun ω ↦ (hτT ω).mono fun N hN ↦ by simp [hN])
  have h0 (N : ℕ) (ω : Ω) (hω : τ N ω = T) (s : ℝ≥0) (hs : s ≤ T) :
      |(|σ s ω| + |b s ω|)| ≤ N := by
    rcases eq_or_ne s 0 with rfl | hs0
    · refine le_of_tendsto ((hEc ω).abs.continuousWithinAt.tendsto (s := Ioi 0) (x := 0)) ?_
      filter_upwards [Ioc_mem_nhdsGT hT] with s hs using hτE N ω s hs.1 (hω ▸ hs.2)
    · exact hτE N ω s (pos_iff_ne_zero.2 hs0) (hω ▸ hs)
  refine LocalisationInMeasure.tendstoInMeasure_of_ae_eqOn hA (fun N ↦
    tendstoInMeasure_pathLeftSum_of_bounded hB hBc (hc hσ N) (hcc hσc N)
      (fun s ω ↦ clampM_abs_le N.cast_nonneg _) (fun s ω ↦ clampM_abs_le N.cast_nonneg _)
      (hbN N) (hσbN N) ht) (fun N m ↦ ?_) fun N ↦ ?_
  · filter_upwards [localItoMod_eq_until hB hBc hbL (hbN N) (hτ N) (ae_of_all _ fun ω s hs hsτ ↦
      (hE N ω s (hτE N ω s hs.1 hsτ)).2.symm)] with ω h1 (hω : τ N ω = T)
    have h2 (s : ℝ≥0) : localItoMod hB hbL (min s t) ω = localItoMod hB (hbN N) (min s t) ω :=
      h1 _ ((min_le_right _ _).trans ht) (hω ▸ (min_le_right _ _).trans ht)
    rw [pathLeftSum_congr (fun i j hij ↦ by gcongr) fun s hs ↦
      (hE N ω s (h0 N ω hω s (hs.trans ht))).1.symm]
    simp only [pathLeftSum, h2]
  · filter_upwards [localItoMod_eq_until hB hBc h (hσbN N) (hτ N) (ae_of_all _ fun ω s hs hsτ ↦ by
      rw [(hE N ω s (hτE N ω s hs.1 hsτ)).1, (hE N ω s (hτE N ω s hs.1 hsτ)).2])]
      with ω h1 (hω : τ N ω = T)
    exact h1 t ht (hω ▸ ht)

end LeftSums

/-! ### Left-point sums against a primitive -/

section Primitive

variable {a z : ℝ≥0 → ℝ} {t : ℝ≥0}

/-- **An integral against a measure with a continuous density.** If a signed measure `ν` of finite
variation gives `(0, s]` the mass `∫₀ˢ a dr` for `s ≤ t`, then `∫_{(0,t]} z dν = ∫₀ᵗ z a ds` for a
continuous `z`. Both sides are the limit of the same sums with left end points. -/
theorem setIntegral_vectorMeasure_of_density (ha : Continuous a) (hz : Continuous z)
    {ν : VectorMeasure ℝ≥0 ℝ} [IsFiniteMeasure ν.variation]
    (hν : ∀ s ≤ t, ν (Ioc 0 s) = ∫ r in Ioc 0 s, a r ∂timeMeasure) :
    ∫ᵛ s in Ioc 0 t, z s ∂•ν = ∫ s in Ioc 0 t, z s * a s ∂timeMeasure := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h1 := (isGridSequence_dyadic.const_mul (pos_iff_ne_zero.2 ht)).tendsto_pathLeftSum
    (y := fun s ↦ ∫ r in Ioc 0 s, a r ∂timeMeasure) (t := t) hz.isCadlag (μ := ν) fun s hs ↦ by
      rw [hν s hs]; simp
  simp only [fun s ↦ (hz.continuousAt (x := s)).continuousWithinAt.leftLim_eq] at h1
  -- the density stopped at `t` is bounded
  let a' : ℝ≥0 → Unit → ℝ := fun s _ ↦ a (min s t)
  have e (s : ℝ≥0) (hs : s ≤ t) : ∫ r in Ioc 0 s, a r ∂timeMeasure = driftPath a' s () :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [a', min_eq_left (hr.2.trans hs)]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hz.continuousOn
  have h2 := (AdaptedDrift.tendsto_sum_mul_driftPath_sub (b := a') (ω := ())
    (ha.comp (continuous_id.min continuous_const)) (fun s ↦ hC _ ⟨zero_le, min_le_right s t⟩) t
    hz.continuousOn hC').comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine (tendsto_nhds_unique h1 (h2.congr' ?_)).trans
    (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [a', min_eq_left hs.2])
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [pathLeftSum_eq_sum_unifPart _ _ le_rfl hm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk := Finset.mem_range.1 hk
  rw [min_eq_left (unifPart_le_T hk), min_eq_left (unifPart_le_T hk.le),
    e _ (unifPart_le_T hk), e _ (unifPart_le_T hk.le)]

/-- The sums with left end points of `z` against `∫ a ds` converge to `∫ z a ds`, along every
sequence of grids whose steps tend to `0`. -/
theorem _root_.MathFinLib.IsGridSequence.tendsto_pathLeftSum_primitive {g : ℕ → ℕ → ℝ≥0}
    {n : ℕ → ℕ} (hg : IsGridSequence g n) (ha : Continuous a) (hz : Continuous z) :
    Tendsto (fun m ↦ pathLeftSum z (fun s ↦ ∫ r in Ioc 0 s, a r ∂timeMeasure) (g m) (n m) t) atTop
      (𝓝 (∫ s in Ioc 0 t, z s * a s ∂timeMeasure)) := by
  have hi : Integrable a (timeMeasure.restrict (Ioc 0 t)) := ha.integrableOn_Ioc
  let ν := (timeMeasure.restrict (Ioc 0 t)).withDensityᵥ a
  have : IsFiniteMeasure ν.variation := by
    rw [Measure.variation_withDensityᵥ hi]
    exact isFiniteMeasure_withDensity hi.2.ne
  have hν (s : ℝ≥0) (hs : s ≤ t) : ν (Ioc 0 s) = ∫ r in Ioc 0 s, a r ∂timeMeasure := by
    rw [withDensityᵥ_apply hi measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc, sup_idem, min_eq_left hs]
  rw [← setIntegral_vectorMeasure_of_density ha hz hν]
  simpa only [fun s ↦ (hz.continuousAt (x := s)).continuousWithinAt.leftLim_eq] using
    hg.tendsto_pathLeftSum (t := t) hz.isCadlag (μ := ν) fun s hs ↦ by rw [hν s hs]; simp

end Primitive

variable {ι J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}

/-! ### The covariation of the state along the grids -/

section Covariation

/-- For one path, the sums against a coordinate of the state converge if those against its
stochastic integrals do. -/
private lemma tendsto_pathLeftSum_localState {hB : IsBrownianFamily B ℱ μ}
    {hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j)} {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) {ω : Ω} {i : ι} (ha : Continuous fun s ↦ a i s ω) {z : ℝ≥0 → ℝ}
    (hz : Continuous z) {t : ℝ≥0} {c : J → ℝ} (h : ∀ j, Tendsto (fun m ↦ pathLeftSum z
      (localItoMod (hB.filtered j) (hL i j) · ω) (g m) (n m) t) atTop (𝓝 (c j))) :
    Tendsto (fun m ↦ pathLeftSum z (localState hB y a hL i · ω) (g m) (n m) t) atTop
      (𝓝 (driftPath (fun s ω ↦ z s * a i s ω) t ω + ∑ j, c j)) := by
  refine ((hg.tendsto_pathLeftSum_primitive ha hz).add
    (tendsto_finsetSum Finset.univ fun j _ ↦ h j)).congr fun m ↦ ?_
  simp only [pathLeftSum, localState, driftPath]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← mul_add, Finset.sum_sub_distrib]
  ring

/-- The first and second partial derivatives of the product of two coordinates. -/
private lemma pd_pd2_mul_coord [Finite ι] [DecidableEq ι] (i k l m : ι) (x : ι → ℝ) :
    pd (fun x : ι → ℝ ↦ x i * x k) l x
        = ((if l = i then x k else 0) + if l = k then x i else 0) ∧
      pd2 (fun x : ι → ℝ ↦ x i * x k) l m x = (if l = i then 1 else 0) * (if m = k then 1 else 0)
        + (if l = k then 1 else 0) * if m = i then 1 else 0 := by
  have := Fintype.ofFinite ι
  let p (i : ι) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have h (x : ι → ℝ) : fderiv ℝ (fun x : ι → ℝ ↦ x i * x k) x
      = ((p i).smulRight (p k) + (p k).smulRight (p i)) x :=
    (((hasFDerivAt_apply (𝕜 := ℝ) i x).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) k x)).congr_fderiv
      (by ext v; simp [p])).fderiv
  constructor
  · rw [pd, h]
    simp [p, Pi.single_apply, eq_comm, add_comm]
  · rw [pd2, funext h, ContinuousLinearMap.fderiv]
    simp only [p, _root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, eq_comm]

variable [Fintype ι] [DecidableEq ι]

private lemma sum_pd2_mul_coord (i k : ι) (x : ι → ℝ) (c : ι → ι → ℝ) :
    ∑ l, ∑ m, pd2 (fun x : ι → ℝ ↦ x i * x k) l m x * c l m = c i k + c k i := by
  simp [fun l m ↦ (pd_pd2_mul_coord i k l m x).2, add_mul, Finset.sum_add_distrib]

/-- If the sums with left end points that belong to Itô's formula for the product of two
coordinates converge, then so do the sums of the products of the increments, by summation by
parts. -/
private lemma tendsto_pathProductSum_of_pathLeftSum {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) {z Y : ι → ℝ≥0 → ℝ} {t : ℝ≥0} (hzY : ∀ l, ∀ s ≤ t, z l s = Y l s)
    (i k : ι) {c : ι → ℝ} (h : ∀ l, Tendsto (fun m ↦
      pathLeftSum (fun s ↦ pd (fun x : ι → ℝ ↦ x i * x k) l (z · s)) (Y l) (g m) (n m) t) atTop
      (𝓝 (c l))) :
    Tendsto (fun m ↦ pathProductSum (z i) (z k) (g m) (n m) t) atTop
      (𝓝 (z i t * z k t - z i 0 * z k 0 - ∑ l, c l)) := by
  refine (tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun l _ ↦ h l)).congr' ?_
  filter_upwards [hg.tendsto_last.eventually_ge_atTop t] with m hm
  rw [pathProductSum_eq _ _ (hg.mono m) (hg.zero m), min_eq_right hm,
    sub_sub _ (pathLeftSum _ _ _ _ _)]
  congr 1
  simp only [pathLeftSum, fun l x ↦ (pd_pd2_mul_coord i k l l x).1]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [← hzY _ _ (min_le_right _ t), add_mul, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
/-- **The covariation of the state along the grids.** Let `Z` be a version of the state with
continuous paths. Along a subsequence of the grids `T i 2⁻ᵐ`, almost every path of `Z` has the
covariation `∫₀ᵗ ∑ⱼ bᵢⱼ bₖⱼ ds` on `[0, T]`. By summation by parts the sums of the products of the
increments are sums with left end points, and their limit is read off Itô's formula for the
product of two coordinates. -/
theorem exists_hasCovariationAlong_localState [Finite ι] (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {Z : ι → ℝ≥0 → Ω → ℝ} (hZa : ∀ i, StronglyAdapted ℱ (Z i))
    (hZc : ∀ i ω, Continuous fun t ↦ Z i t ω) (hT : 0 < T) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ i, ∀ s ≤ T, Z i s ω = Y i s ω) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ,
        HasCovariationAlong (fun m i ↦ T * ((i : ℝ≥0) / 2 ^ φ m)) (fun m ↦ φ m * 2 ^ φ m) T
          (fun s i ↦ Z i s ω)
          fun i k t ↦ driftPath (fun s ω ↦ ∑ j, b i j s ω * b k j s ω) t ω := by
  classical
  have := Fintype.ofFinite ι
  intro hL Y hZ
  -- the integrands of Itô's formula for the products of two coordinates
  let w (p : ι × ι) (l : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    pd (fun x : ι → ℝ ↦ x p.1 * x p.2) l (fun k ↦ Z k s ω)
  have hwa (p : ι × ι) (l : ι) : StronglyAdapted ℱ (w p l) := fun s ↦ by
    simp only [w, fun x ↦ (pd_pd2_mul_coord p.1 p.2 l l x).1]
    refine StronglyMeasurable.add ?_ ?_ <;> split_ifs
    exacts [hZa _ s, stronglyMeasurable_const, hZa _ s, stronglyMeasurable_const]
  have hwc (p : ι × ι) (l : ι) (ω : Ω) : Continuous fun s ↦ w p l s ω := by
    simp only [w, fun x ↦ (pd_pd2_mul_coord p.1 p.2 l l x).1]
    refine Continuous.add ?_ ?_ <;> split_ifs
    exacts [hZc _ ω, continuous_const, hZc _ ω, continuous_const]
  have hg (p : ι × ι) (l : ι) (j : J) :
      PathwiseSquareIntegrable ℱ T fun s ω ↦ w p l s ω * b l j s ω :=
    .ofContinuous (fun s ↦ (hwa p l s).mul (hb l j s)) fun ω ↦ (hwc p l ω).mul (hbCont l j ω)
  -- one subsequence for all of them and for a countable dense set of times
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have := hDc.to_subtype
  obtain ⟨φ, hφ, h1⟩ := exists_subseq_ae_tendsto fun q : D × (ι × ι) × ι × J ↦
    tendstoInMeasure_pathLeftSum_localItoMod (hB.filtered q.2.2.2) (hBc q.2.2.2)
      (hwa q.2.1 q.2.2.1) (hwc q.2.1 q.2.2.1) (hb q.2.2.1 q.2.2.2) (hbCont q.2.2.1 q.2.2.2)
      (hL q.2.2.1 q.2.2.2) (hg q.2.1 q.2.2.1 q.2.2.2) hT (min_le_right (q.1 : ℝ≥0) T)
  have h2 (p : ι × ι) := ito_formula_localState_gradient h0 hB hBc hy ha haCont hb hbCont
    (f := fun x ↦ x p.1 * x p.2) (by fun_prop) (hg p) (by
      filter_upwards [hZ] with ω h i j s hs
      simp only [w, fun k ↦ h k s hs]
      rfl)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h1, ae_all_iff.2 h2, hZ, ae_all_iff.2 fun p ↦ ae_all_iff.2 fun l ↦
    ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hg p l j)] with ω h1 h2 hZ h3
  have hG := (isGridSequence_dyadic.const_mul hT).comp hφ.tendsto_atTop
  have hbb (i k : ι) : Continuous fun s ↦ ∑ j, b i j s ω * b k j s ω :=
    continuous_finsetSum _ fun j _ ↦ (hbCont i j ω).mul (hbCont k j ω)
  refine HasCovariationAlong.of_dense hG (continuous_pi fun i ↦ hZc i ω).isCadlag
    (fun i k ↦ continuous_timeMeasure_primitive (hbb i k)) (fun i k ↦ by simp [driftPath]) hD
    fun i k d hd ↦ ?_
  have ht : min d T ≤ T := min_le_right d T
  refine Eq.mp (congrArg (fun q ↦ Tendsto _ atTop (𝓝 q)) ?_)
    (tendsto_pathProductSum_of_pathLeftSum hG (z := fun l s ↦ Z l s ω)
      (fun l s hs ↦ hZ l s (hs.trans ht)) i k fun l ↦ tendsto_pathLeftSum_localState (y := y)
        (hB := hB) (hL := hL) hG (haCont l ω) (hwc (i, k) l ω) fun j ↦
          h1 (⟨d, hd⟩, (i, k), l, j))
  -- the limit, by Itô's formula at the times `min d T` and `0`
  have h4 := h2 (i, k) _ ht
  have h5 := h2 (i, k) 0 zero_le
  simp only [h3 (i, k), Pi.zero_apply, Finset.sum_const_zero, Ioc_self, Measure.restrict_empty,
    integral_zero_measure, add_zero] at h5
  have h6 (l : ι) : Continuous fun s ↦ w (i, k) l s ω * a l s ω :=
    (hwc (i, k) l ω).mul (haCont l ω)
  rw [setIntegral_congr_fun (g := fun s ↦ ∑ l, w (i, k) l s ω * a l s ω
      + ∑ j, b i j s ω * b k j s ω) measurableSet_Ioc fun s hs ↦ by
      simp only [w, sum_pd2_mul_coord, mul_comm (b k _ s ω), fun l ↦ hZ l s (hs.2.trans ht)]
      exact congrArg _ (by ring),
    integral_add (continuous_finsetSum _ fun l _ ↦ h6 l).integrableOn_Ioc
      (hbb i k).integrableOn_Ioc, integral_finsetSum _ fun l _ ↦ (h6 l).integrableOn_Ioc] at h4
  rw [hZ i _ ht, hZ k _ ht, hZ i 0 zero_le, hZ k 0 zero_le, h4, h5, Finset.sum_add_distrib]
  simp only [driftPath]
  ring

end Covariation

/-! ### The formula -/

section Formula

variable [Fintype ι] [DecidableEq ι]

/-- **Föllmer's formula for a continuous path whose covariation has continuous densities.** There
are no jumps, and the terms of second order are ordinary integrals. -/
private lemma eq_add_of_hasCovariationAlong {x : ℝ≥0 → ι → ℝ} (hx : Continuous x)
    {β : ι → ι → ℝ≥0 → ℝ} (hβ : ∀ i k, Continuous (β i k)) {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n)
    (h : HasCovariationAlong g n T x fun i k t ↦ ∫ s in Ioc 0 t, β i k s ∂timeMeasure) {t : ℝ≥0}
    (ht : t ≤ T) {D : Set (ι → ℝ)} (hD : IsOpen D) (hxD : ∀ s ≤ t, x s ∈ D)
    {f f_t : ℝ × (ι → ℝ) → ℝ} (hf : IsC12On f f_t D t) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {L : ℝ} (hL : Tendsto (fun m ↦ ∑ i, pathLeftSum (fun s ↦ pd (fun y ↦ f (s, y)) i (x s)) (x · i)
      (g (ψ m)) (n (ψ m)) t) atTop (𝓝 L)) :
    f (t, x t) = f (0, x 0) + (∫ s in Ioc 0 t, f_t (s, x s) ∂timeMeasure
      + (1 / 2) * ∑ i, ∑ k, ∫ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i k (x s) * β i k s
        ∂timeMeasure) + L := by
  have hl (s : ℝ≥0) : Function.leftLim x s = x s :=
    (hx.continuousAt (x := s)).continuousWithinAt.leftLim_eq
  have h1 := (h.ito_formula hg hx.isCadlag ht hD (fun s hs ↦ by simpa [hl] using hxD s hs) hf).2
  have h2 := tendsto_nhds_unique hL (h1.comp hψ)
  have h3 (i k : ι) : ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i k (x s)
      ∂•(h.boundedVariationOn hg hx.isCadlag i k).vectorMeasure
        = ∫ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i k (x s) * β i k s ∂timeMeasure := by
    -- the second derivatives along the path, stopped at `t`
    have hz : Continuous fun s ↦ pd2 (fun y ↦ f ((min s t : ℝ≥0), y)) i k (x (min s t)) :=
      (continuousOn_clamp (hf.continuousOn_pd2 i k)).comp_continuous
        (continuous_id.prodMk (hx.comp (continuous_id.min continuous_const)))
        fun s ↦ ⟨mem_univ _, hxD _ (min_le_right s t)⟩
    rw [VectorMeasure.setIntegral_congr_fun (g := fun s ↦
        pd2 (fun y ↦ f ((min s t : ℝ≥0), y)) i k (x (min s t))) fun s hs ↦ by
          simp only [min_eq_left hs.2],
      setIntegral_vectorMeasure_of_density (hβ i k) hz fun s hs ↦
        h.vectorMeasure_Ioc hg hx.isCadlag i k (hs.trans ht)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [min_eq_left hs.2]
  have h4 (F : (ι → ℝ) → ℝ) (u : ι → ℝ) : taylorRemainder F u u = 0 := by simp [taylorRemainder]
  simp only [hl, h3, h4, tsum_zero, sub_zero] at h2
  rw [h2]
  ring

/-- **Itô's formula in time and space on an open set.** Let `f(s, y)` be once continuously
differentiable in time and twice in space for `0 ≤ s ≤ T` and `y` in the open set `D`, and let
almost every path of the state stay in `D` up to `T`. The formula holds for every predictable
family `g` of finite pathwise energy that agrees almost surely with `∂ᵢf(s, Y_s) bᵢⱼ`. Outside `D`
nothing is assumed about `f`. -/
theorem ito_formula_localState_of_isC12On (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {D : Set (ι → ℝ)} (hD : IsOpen D) {f f_t : ℝ × (ι → ℝ) → ℝ} (hf : IsC12On f f_t D T)
    {g : ι → J → ℝ≥0 → Ω → ℝ} (hg : ∀ i j, PathwiseSquareIntegrable ℱ T (g i j)) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ≤ T, (fun i ↦ Y i s ω) ∈ D) →
    (∀ᵐ ω ∂μ, ∀ i j, ∀ s ≤ T,
      g i j s ω = pd (fun x ↦ f (s, x)) i (fun k ↦ Y k s ω) * b i j s ω) →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f (t, fun i ↦ Y i t ω) = f (0, fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 t, (f_t (s, fun k ↦ Y k s ω)
          + ∑ i, pd (fun x ↦ f (s, x)) i (fun k ↦ Y k s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 (fun x ↦ f (s, x)) i k (fun k ↦ Y k s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
        + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) t ω := by
  intro hL Y hYD hgEq
  have hg0 : ∀ᵐ ω ∂μ, ∀ i j, localItoMod (hB.filtered j) (hg i j) 0 ω = 0 :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hg i j)
  have hY0 : ∀ᵐ ω ∂μ, ∀ i, Y i 0 ω = y i ω := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hL i j)] with ω h i
    simp [Y, localState, driftPath, h i]
  rcases eq_zero_or_pos T with rfl | hT
  · filter_upwards [hg0, hY0] with ω h1 h2 t ht
    obtain rfl := nonpos_iff_eq_zero.1 ht
    simp [h1, h2]
  -- versions of the state and of the first derivatives with every path continuous
  have hY (i : ι) : ContProcess ℱ μ T (Y i) := localState_contProcess hB hBc hy ha haCont hL i
  choose Z hZa hZc hZ using fun i ↦ exists_continuous_version (T := T) (μ := μ) h0
    (X := Y i) (fun t ↦ ((hY i).adapted t).stronglyMeasurable) (hY i).cont
  have hZY : ∀ᵐ ω ∂μ, ∀ i, ∀ s ≤ T, Z i s ω = Y i s ω := ae_all_iff.2 hZ
  let w (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    D.indicator (pd (fun x ↦ f ((min s T : ℝ≥0), x)) i) fun k ↦ Z k s ω
  have hwa (i : ι) : StronglyAdapted ℱ (w i) := fun s ↦ by
    classical
    let : MeasurableSpace Ω := ℱ s
    have h1 : ContinuousOn (pd (fun x ↦ f ((min s T : ℝ≥0), x)) i) D :=
      (continuousOn_clamp (hf.continuousOn_pd i)).comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨mem_univ s, hx⟩
    exact ((h1.measurable_piecewise continuousOn_const hD.measurableSet).comp
      (Measurable.of_eval fun k ↦ (hZa k s).measurable)).stronglyMeasurable
  have hwD {ω : Ω} (h : ∀ s ≤ T, (fun i ↦ Z i s ω) ∈ D) (i : ι) (s : ℝ≥0) (hs : s ≤ T) :
      w i s ω = pd (fun x ↦ f (s, x)) i fun k ↦ Z k s ω := by
    simp only [w, min_eq_left hs, indicator_of_mem (h s hs)]
  have hpath {ω : Ω} (h : ∀ s ≤ T, (fun i ↦ Z i s ω) ∈ D) {u : ℝ × (ι → ℝ) → ℝ}
      (hu : ContinuousOn u (Icc 0 (T : ℝ) ×ˢ D)) :
      ContinuousOn (fun s : ℝ≥0 ↦ u (s, fun k ↦ Z k s ω)) (Icc 0 T) :=
    hu.comp (NNReal.continuous_coe.prodMk (continuous_pi fun k ↦ hZc k ω)).continuousOn
      fun s hs ↦ ⟨⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs.2⟩, h s hs.2⟩
  have hZD : ∀ᵐ ω ∂μ, ∀ s ≤ T, (fun i ↦ Z i s ω) ∈ D := by
    filter_upwards [hYD, hZY] with ω h1 h2 s hs
    simpa only [h2 _ s hs] using h1 s hs
  choose W hWa hWc hW using fun i ↦ exists_continuous_version (T := T) (μ := μ) h0 (hwa i) (by
    filter_upwards [hZD] with ω h
    exact (hpath h (hf.continuousOn_pd i)).congr fun s hs ↦ hwD h i s hs.2)
  have hWi (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T fun s ω ↦ W i s ω * b i j s ω :=
    .ofContinuous (fun s ↦ (hWa i s).mul (hb i j s)) fun ω ↦ (hWc i ω).mul (hbCont i j ω)
  -- the drift of `f (s, Y_s)`
  let c (i k : ι) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ m, b i m s ω * b k m s ω
  have hcc (i k : ι) (ω : Ω) : Continuous fun s ↦ c i k s ω :=
    continuous_finsetSum _ fun m _ ↦ (hbCont i m ω).mul (hbCont k m ω)
  let A (s : ℝ≥0) (ω : Ω) : ℝ := f_t (s, fun k ↦ Z k s ω)
    + ∑ i, pd (fun x ↦ f (s, x)) i (fun k ↦ Z k s ω) * a i s ω
    + (1 / 2) * ∑ i, ∑ k, pd2 (fun x ↦ f (s, x)) i k (fun k ↦ Z k s ω) * c i k s ω
  have hA1 {ω : Ω} (h : ∀ s ≤ T, (fun i ↦ Z i s ω) ∈ D) (i : ι) :
      ContinuousOn (fun s : ℝ≥0 ↦ pd (fun x ↦ f (s, x)) i (fun k ↦ Z k s ω) * a i s ω)
        (Icc 0 T) := (hpath h (hf.continuousOn_pd i)).mul (haCont i ω).continuousOn
  have hA2 {ω : Ω} (h : ∀ s ≤ T, (fun i ↦ Z i s ω) ∈ D) (i k : ι) :
      ContinuousOn (fun s : ℝ≥0 ↦ pd2 (fun x ↦ f (s, x)) i k (fun k ↦ Z k s ω) * c i k s ω)
        (Icc 0 T) := (hpath h (hf.continuousOn_pd2 i k)).mul (hcc i k ω).continuousOn
  -- the formula at one time, along a subsequence of the grids
  obtain ⟨φ, hφ, hcov⟩ :=
    exists_hasCovariationAlong_localState h0 hB hBc hy ha haCont hb hbCont hZa hZc hT hZY
  have hfix (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ f (t, fun k ↦ Z k t ω) - f (0, fun k ↦ Z k 0 ω)
      - ∫ s in Ioc 0 t, A s ω ∂timeMeasure) =ᵐ[μ]
        fun ω ↦ ∑ i, ∑ j, localItoMod (hB.filtered j) (hWi i j) t ω := by
    obtain ⟨ψ, hψ, h1⟩ := exists_subseq_ae_tendsto fun k : ι × J ↦
      (tendstoInMeasure_pathLeftSum_localItoMod (hB.filtered k.2) (hBc k.2) (hWa k.1) (hWc k.1)
        (hb k.1 k.2) (hbCont k.1 k.2) (hL k.1 k.2) (hWi k.1 k.2) hT ht).comp hφ.tendsto_atTop
    filter_upwards [h1, hcov, hZY, hZD, ae_all_iff.2 hW] with ω h1 h2 h3 h4 h5
    have hG := (isGridSequence_dyadic.const_mul hT).comp hφ.tendsto_atTop
    have hi {u : ℝ≥0 → ℝ} (hu : ContinuousOn u (Icc 0 T)) : IntegrableOn u (Ioc 0 t) timeMeasure :=
      (hu.integrableOn_compact isCompact_Icc).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht))
    have h6 := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_pathLeftSum_localState (y := y)
      (hB := hB) (hL := hL) (hG.comp hψ.tendsto_atTop) (haCont i ω) (hWc i ω) fun j ↦ h1 (i, j)
    have h7 := eq_add_of_hasCovariationAlong (continuous_pi fun k ↦ hZc k ω)
      (fun i k ↦ hcc i k ω) hG h2 ht hD (fun s hs ↦ h4 s (hs.trans ht)) (hf.mono ht)
      hψ.tendsto_atTop (h6.congr fun m ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [pathLeftSum_congr (hG.mono _) fun s hs ↦
          (h5 i s (hs.trans ht)).trans (hwD h4 i s (hs.trans ht))]
        simp only [pathLeftSum, fun r ↦ h3 i (min r t) ((min_le_right r t).trans ht)]
        rfl)
    have h8 : ∫ s in Ioc 0 t, A s ω ∂timeMeasure = ∫ s in Ioc 0 t, f_t (s, fun k ↦ Z k s ω)
        ∂timeMeasure + ∑ i, ∫ s in Ioc 0 t, W i s ω * a i s ω ∂timeMeasure
        + (1 / 2) * ∑ i, ∑ k, ∫ s in Ioc 0 t,
          pd2 (fun x ↦ f (s, x)) i k (fun k ↦ Z k s ω) * c i k s ω ∂timeMeasure := by
      have h9 (i : ι) (k : ι) (_ : k ∈ Finset.univ) := hi (hA2 h4 i k)
      have h10 := integrable_finsetSum Finset.univ fun i _ ↦ hi (hA1 h4 i)
      have h11 := hi (hpath h4 hf.continuousOn_deriv)
      refine (integral_add (h11.add h10) ((integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ (h9 i)).const_mul _)).trans ?_
      rw [integral_add' h11 h10, integral_finsetSum _ fun i _ ↦ hi (hA1 h4 i), integral_const_mul,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ (h9 i)]
      simp only [fun i ↦ integral_finsetSum _ (h9 i)]
      refine congrArg (_ + · + _) (Finset.sum_congr rfl fun i _ ↦
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
      simp only [h5 i s (hs.2.trans ht), hwD h4 i s (hs.2.trans ht)]
    simp only [driftPath, Finset.sum_add_distrib] at h7
    rw [h7, h8]
    ring
  -- both sides are continuous in time, and the stochastic integrals are the given ones
  have hR : ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ f (t, fun k ↦ Z k t ω) - f (0, fun k ↦ Z k 0 ω)
      - ∫ s in Ioc 0 t, A s ω ∂timeMeasure) (Icc 0 T) := by
    filter_upwards [hZD] with ω h
    exact ((hpath h hf.continuousOn).sub continuousOn_const).sub (continuousOn_primitive
      (((hpath h hf.continuousOn_deriv).add (continuousOn_finsetSum _ fun i _ ↦ hA1 h i)).add
        (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
          continuousOn_finsetSum _ fun k _ ↦ hA2 h i k))))
  have hI : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ ∑ i, ∑ j, localItoMod (hB.filtered j) (hWi i j) t ω)
      (Icc 0 T) := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_continuousOn (hB.filtered j) (hBc j) (hWi i j)] with ω h
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ h i j
  have hsame : ∀ᵐ ω ∂μ, ∀ i j, ∀ t ≤ T, t ≤ T →
      localItoMod (hB.filtered j) (hWi i j) t ω = localItoMod (hB.filtered j) (hg i j) t ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ localItoMod_eq_until (hB.filtered j) (hBc j)
      (hWi i j) (hg i j) (τ := fun _ ↦ T) (fun r ↦ MeasurableSet.const _) ?_
    filter_upwards [hgEq, hZY, hZD, hW i] with ω h1 h2 h3 h4 s hs _
    rw [h1 i j s hs.2, h4 s hs.2, hwD h3 i s hs.2]
    simp only [fun k ↦ h2 k s hs.2]
  filter_upwards [ae_forall_eq_of_continuousOn T hR hI hfix, hsame, hZY, hY0]
    with ω h1 h2 h3 h4 t ht
  have h5 : ∫ s in Ioc 0 t, A s ω ∂timeMeasure = _ :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [A, fun k ↦ h3 k s (hs.2.trans ht)]; rfl
  have h6 := h1 t ht
  simp only [fun k ↦ h3 k t ht, fun k ↦ h3 k 0 zero_le, h4, h2 _ _ t ht ht, h5] at h6
  rw [← h6]
  ring

/-- **Itô's formula in time and space, `C^{1,2}` test.** `f_t`, `f_x i` and `f_xx i k` are the
continuous derivatives of `f` along the time direction, the `i`-th coordinate, and of `f_x i`
along the `k`-th coordinate. The formula holds for every predictable family of finite pathwise
energy agreeing almost surely with `f_x i (s,Y_s) bᵢⱼ`; `exists_gradient_localState` provides
one. -/
theorem ito_formula_localState_c12 (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hf_t : ∀ p, HasLineDerivAt ℝ f (f_t p) p (1, 0))
    (hf_x : ∀ i p, HasLineDerivAt ℝ f (f_x i p) p (0, Pi.single i 1))
    (hf_xx : ∀ i k p, HasLineDerivAt ℝ (f_x i) (f_xx i k p) p (0, Pi.single k 1))
    (hfc : Continuous f) (hf_tc : Continuous f_t) (hf_xc : ∀ i, Continuous (f_x i))
    (hf_xxc : ∀ i k, Continuous (f_xx i k)) {g : ι → J → ℝ≥0 → Ω → ℝ}
    (hg : ∀ i j, PathwiseSquareIntegrable ℱ T (g i j)) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ i j, ∀ s ≤ T, g i j s ω = f_x i ((s : ℝ), fun k ↦ Y k s ω) * b i j s ω) →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f ((t : ℝ), fun i ↦ Y i t ω) = f (0, fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 t, (f_t ((s : ℝ), fun k ↦ Y k s ω)
          + ∑ i, f_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, f_xx i k ((s : ℝ), fun k ↦ Y k s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
        + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) t ω := by
  intro hL Y hgEq
  -- on each time slice the partial derivatives of second order are continuous
  have hs (s : ℝ) := contDiff_two_of_hasLineDerivAt (g := fun x ↦ f (s, x))
    (g' := fun i x ↦ f_x i (s, x)) (g'' := fun i k x ↦ f_xx i k (s, x))
    (fun i x ↦ by simpa [HasLineDerivAt] using hf_x i (s, x)) (fun i ↦ by fun_prop)
    (fun i k x ↦ by simpa [HasLineDerivAt] using hf_xx i k (s, x)) fun i k ↦ by fun_prop
  have h1 (s : ℝ) (i : ι) (x : ι → ℝ) : pd (fun x ↦ f (s, x)) i x = f_x i (s, x) := (hs s).2.1 i x
  have h2 (s : ℝ) (i k : ι) (x : ι → ℝ) : pd2 (fun x ↦ f (s, x)) i k x = f_xx k i (s, x) :=
    (hs s).2.2 i k x
  have hC : IsC12On f f_t univ T :=
    { continuousOn := hfc.continuousOn
      hasDerivAt := fun s _ x _ ↦ by
        have h := hf_t (s, x)
        rw [HasLineDerivAt, ← sub_self s] at h
        simpa using h.comp_sub_const s s
      continuousOn_deriv := hf_tc.continuousOn
      contDiffOn := fun s _ ↦ (hs s).1.contDiffOn
      continuousOn_pd := fun i ↦ by simpa only [h1] using (hf_xc i).continuousOn
      continuousOn_pd2 := fun i k ↦ by simpa only [h2] using (hf_xxc k i).continuousOn }
  filter_upwards [ito_formula_localState_of_isC12On h0 hB hBc hy ha haCont hb hbCont isOpen_univ hC
    hg (.of_forall fun _ _ _ ↦ mem_univ _) (by simpa only [h1] using hgEq)] with ω h t ht
  rw [h t ht]
  refine congrArg (_ + · + _) (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
  simp only [h1, h2]
  rw [Finset.sum_comm]
  exact congrArg (_ + 1 / 2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    congrArg (_ * ·) (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _))

/-- If the Itô drift of a `C^{1,2}` function vanishes along the state up to a time `S ≤ T`, then
`f(t,Y_t) - f(0,y)`, frozen at `S`, has a version that is a continuous local martingale. -/
theorem exists_isLocalMartingale_of_localState_time_drift_eq_zero (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hf_t : ∀ p, HasLineDerivAt ℝ f (f_t p) p (1, 0))
    (hf_x : ∀ i p, HasLineDerivAt ℝ f (f_x i p) p (0, Pi.single i 1))
    (hf_xx : ∀ i k p, HasLineDerivAt ℝ (f_x i) (f_xx i k p) p (0, Pi.single k 1))
    (hfc : Continuous f) (hf_tc : Continuous f_t) (hf_xc : ∀ i, Continuous (f_x i))
    (hf_xxc : ∀ i k, Continuous (f_xx i k)) {S : ℝ≥0} (hST : S ≤ T) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 S, f_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, f_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, f_xx i k ((s : ℝ), fun k ↦ Y k s ω)
          * ∑ m, b i m s ω * b k m s ω = 0) →
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      IsLocalMartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = f (((min t S : ℝ≥0) : ℝ), fun i ↦ Y i (min t S) ω) - f (0, fun i ↦ y i ω) := by
  intro hL Y hdrift
  obtain ⟨g, hg, hgEq⟩ := exists_gradient_localState (T := T) h0 hB hBc hy ha haCont hb hbCont
    hf_xc
  obtain ⟨M, hMc, hMa, hM, hMeq⟩ := exists_isLocalMartingale_sum_localItoMod (μ := μ) h0
    (κ := ι × J) (W := fun k ↦ B k.2) (σ := fun k ↦ g k.1 k.2) (fun k ↦ hB.filtered k.2)
    (fun k ↦ hBc k.2) (fun k ↦ hg k.1 k.2)
  refine ⟨fun t ↦ M (min t S), fun ω ↦ (hMc ω).comp (continuous_id.min continuous_const),
    fun t ↦ (hMa (min t S)).mono (ℱ.mono (min_le_left t S)),
    isLocalMartingale_min_const hM hMc S, ?_⟩
  filter_upwards [ito_formula_localState_c12 h0 hB hBc hy ha haCont hb hbCont hf_t hf_x hf_xx hfc
    hf_tc hf_xc hf_xxc hg hgEq, hMeq, hdrift] with ω h hm hd t
  have hS : min t S ≤ S := min_le_right _ _
  have ht : min t S ≤ T := hS.trans hST
  have hz : ∫ s in Set.Ioc 0 (min t S), (f_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, f_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, f_xx i k ((s : ℝ), fun k ↦ Y k s ω)
          * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hd s ⟨hs.1, hs.2.trans hS⟩
  rw [hm (min t S), min_eq_left ht, Fintype.sum_prod_type, h _ ht, hz]
  ring

end Formula

end MathFinLib.FilteredIto.CommonIto
