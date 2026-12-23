/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.FiniteVariationIntegral

/-!
# The stochastic integral against a continuous semimartingale

`X = X₀ + M + F` with `M` a continuous local martingale and `F` a continuous adapted process of
locally bounded variation, on a filtration complete for the probability. For a predictable
locally bounded `H`, `∫ H dX` is the sum of the
stochastic integral `∫ H dM` and the pathwise Stieltjes integral `∫ H dF`. It exists, does not
depend on the decomposition of `X`, is again a continuous semimartingale with these parts, is
linear in `H`, equals the elementary integral on simple integrands and is continuous under
dominated convergence, uniformly on `[0, T]` in probability. For `H` adapted, left-continuous and
locally bounded the sums `Σ H(tᵢ)(X_{tᵢ₊₁ ∧ t} − X_{tᵢ ∧ t})` over the grid `tᵢ = i 2⁻ᵏ`
converge to it, uniformly on `[0, T]` in probability.

Convergence of left-point sums is stated for left-continuous integrands only: it is false for
general predictable ones. Processes with jumps are not treated.

## Main definitions

* `IsSemimartingaleDecomposition`: `X = X₀ + M + F`.
* `IsSemimartingaleIntegral`: `Y` is `∫ H dX`.

## Main results

* `IsSemimartingaleDecomposition.exists_integral`: existence, with the parts of the integral.
* `IsSemimartingaleIntegral.ae_eq`: independence of the decomposition and uniqueness.
* `IsSemimartingaleIntegral.tendsto_measure_sub`: dominated convergence.
* `IsSemimartingaleIntegral.tendsto_measure_leftPointSum`: left-point Riemann sums.
* `IsSemimartingaleDecomposition.isSemimartingaleIntegral_indicator_countable`: a holding
  confined to countably many dates has integral `0`.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.3
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.2

## Tags

semimartingale, stochastic integral, Riemann sums, dominated convergence, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X M M' A A' F F' N N' Y Y' : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ}

/-! ### The martingale integral depends on the integrator only up to indistinguishability -/

/-- The `L²` integrals against indistinguishable martingales are indistinguishable. -/
theorem IsBracket.integralProcess_congr [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hA : IsBracket 𝓕 P M A) (hA' : IsBracket 𝓕 P M' A') (hM : Martingale M 𝓕 P)
    (hM' : Martingale M' 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P) (hL2' : ∀ t, MemLp (M' t) 2 P)
    (T : ℝ≥0) (hc : ∀ ω, Continuous fun t ↦ M t ω) (hc' : ∀ ω, Continuous fun t ↦ M' t ω)
    (hMM : ∀ᵐ ω ∂P, ∀ t, M t ω = M' t ω) {H : ℝ≥0 × Ω → ℝ} (h1 : MemLp H 2 (hA.doleans T))
    (h2 : MemLp H 2 (hA'.doleans T)) :
    ∀ᵐ ω ∂P, ∀ t, hA.integralProcess hM hL2 T hc (h1.toLp H) t ω
      = hA'.integralProcess hM' hL2' T hc' (h2.toLp H) t ω := by
  -- the two brackets agree
  have hA'' : IsBracket 𝓕 P M A' := by
    refine ⟨hA'.toIsIncreasingProcess, fun t ↦ ((hM.stronglyAdapted t).pow 2).sub (hA'.adapted t),
      fun s t hst ↦ ?_⟩
    have h (u : ℝ≥0) : (fun ω ↦ M u ω ^ 2 - A' u ω) =ᵐ[P] fun ω ↦ M' u ω ^ 2 - A' u ω :=
      hMM.mono fun ω hω ↦ by simp only [hω u]
    exact (condExp_congr_ae (h t)).trans
      ((hA'.martingale.condExp_ae_eq hst).trans (h s).symm)
  have hν : hA'.doleans T = hA.doleans T := by
    refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
    rw [hA'.doleans_apply T hS, hA.doleans_apply T hS]
    refine lintegral_congr_ae ((hA.ae_eq hA'').mono fun ω hω ↦ ?_)
    have e : hA'.pathMeasure T ω = hA.pathMeasure T ω := by
      refine Measure.ext_of_Iic _ _ fun x ↦ ?_
      rw [IsIncreasingProcess.pathMeasure_Iic, IsIncreasingProcess.pathMeasure_Iic, hω]
    simp only [e]
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  have := hA'.isFiniteMeasure_doleans_of_memLp T hL2'
  obtain ⟨V, hV⟩ := hA.exists_tendsto_simple T (h1.toLp H)
  have key (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable) [IsFiniteMeasure ν] (e : ν = hA.doleans T)
      (h : MemLp H 2 ν) :
      Tendsto (fun n ↦ simpleAssemblyOfMeasure T 𝓕 ν (V n)) atTop (𝓝 (h.toLp H)) := by
    subst e
    exact hV
  have t1 := hA.tendsto_lintegral_simple_sub hM hL2 T hc (h1.toLp H) V hV
  have t2 := hA'.tendsto_lintegral_simple_sub hM' hL2' T hc' (h2.toLp H) V (key _ hν h2)
  refine ae_eq_of_tendsto_lintegral_iSup
    (fun n ↦ (martingale_simpleIntegral hM (V n).val).stronglyAdapted)
    (fun n ω ↦ continuous_simpleIntegral (V n).val (hc ω))
    (hA.martingale_integralProcess hM hL2 T hc _).stronglyAdapted
    (hA.continuous_integralProcess hM hL2 T hc _)
    (hA'.martingale_integralProcess hM' hL2' T hc' _).stronglyAdapted
    (hA'.continuous_integralProcess hM' hL2' T hc' _) t1 (t2.congr fun n ↦ lintegral_congr_ae ?_)
  filter_upwards [hMM] with ω hω
  simp only [simpleIntegral_apply, hω]

/-- The stochastic integrals against indistinguishable local martingales are
indistinguishable. -/
theorem IsLocalMartingaleIntegral.congr_integrator [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {hI : IsIntegrandFor 𝓕 P M A H} {hI' : IsIntegrandFor 𝓕 P M' A' H}
    (hN : IsLocalMartingaleIntegral hI N) (hN' : IsLocalMartingaleIntegral hI' N')
    (hMM : ∀ᵐ ω ∂P, ∀ t, M t ω = M' t ω) : ∀ᵐ ω ∂P, ∀ t, N t ω = N' t ω := by
  obtain ⟨σ, c, hσ, d⟩ := hI.exists_localising
  obtain ⟨σ', c', hσ', d'⟩ := hI'.exists_localising
  set τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σ n ω) (σ' n ω) with hτ
  have hτs (n : ℕ) : IsStoppingTime 𝓕 (τ n) := (d n).stopping.min (d' n).stopping
  have d1 (n : ℕ) := (d n).of_le (hτs n) fun ω ↦ min_le_left _ _
  have d2 (n : ℕ) := (d' n).of_le (hτs n) fun ω ↦ min_le_right _ _
  have h (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stoppedProcess N (τ n) t ω = stoppedProcess N' (τ n) t ω := by
    have hint : ∀ᵐ ω ∂P, ∀ t, (d1 n).integral hI t ω = (d2 n).integral hI' t ω := by
      refine IsBracket.integralProcess_congr ((d1 n).isBracket hI) ((d2 n).isBracket hI')
        ((d1 n).martingale hI) ((d2 n).martingale hI') ((d1 n).memLp_integrator hI)
        ((d2 n).memLp_integrator hI') _ (continuous_stoppedProcess hI.continuous _)
        (continuous_stoppedProcess hI'.continuous _) ?_ ((d1 n).memLp hI) ((d2 n).memLp hI')
      filter_upwards [hMM] with ω hω t
      exact hω _
    filter_upwards [hN.stopped (d1 n), hN'.stopped (d2 n), hint] with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3 t]
  filter_upwards [ae_all_iff.2 h, (hσ.min hσ').tendsto_top] with ω h1 h2 t
  obtain ⟨n, hn⟩ := (h2.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have e := h1 n t
  have hn' : (t : WithTop ℝ≥0) ≤ τ n ω := hn.le
  rwa [stoppedProcess_eq_of_le hn', stoppedProcess_eq_of_le hn'] at e

/-! ### Semimartingales -/

/-- `X = X₀ + M + F` with `M` a continuous local martingale and `F` continuous, adapted and of
locally bounded variation, both started at `0`: a **continuous semimartingale**. -/
structure IsSemimartingaleDecomposition (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X M F : ℝ≥0 → Ω → ℝ) : Prop where
  localMartingale : IsLocalMartingale M 𝓕 P
  adapted : StronglyAdapted 𝓕 M
  continuous : ∀ ω, Continuous fun t ↦ M t ω
  zero : ∀ ω, M 0 ω = 0
  finiteVariation : IsFiniteVariationProcess 𝓕 F
  eq_add : ∀ t ω, X t ω = X 0 ω + M t ω + F t ω

/-- `Y` is **the integral `∫ H dX`**: continuous, adapted, and the sum of the stochastic integral
of `H` against the martingale part of a decomposition of `X` and the pathwise integral of `H`
against its finite-variation part. -/
structure IsSemimartingaleIntegral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] [𝓕.IsComplete P] (X : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 × Ω → ℝ)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 Y
  continuous : ∀ ω, Continuous fun t ↦ Y t ω
  parts : ∃ (M F A N : ℝ≥0 → Ω → ℝ) (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    (hI : IsIntegrandFor 𝓕 P M A H), IsLocalMartingaleIntegral hI N ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω + hX.finiteVariation.integral H t ω

namespace IsSemimartingaleDecomposition

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] (hX : IsSemimartingaleDecomposition 𝓕 P X M F)

include hX

/-- A predictable locally bounded process is an integrand against the martingale part. -/
theorem exists_isIntegrandFor (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : IsLocallyBounded 𝓕 P H) :
    ∃ A, IsIntegrandFor 𝓕 P M A H := by
  obtain ⟨A, hA, -⟩ := exists_isLocalBracket hX.localMartingale hX.adapted hX.continuous hX.zero
  exact ⟨A, ⟨hX.localMartingale, hX.adapted, hX.continuous, hX.zero, hA, hH, hHb⟩⟩

/-- **Existence of `∫ H dX`**: it is a continuous semimartingale whose parts are `∫ H dM` and
`∫ H dF`. -/
theorem exists_integral (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : IsLocallyBounded 𝓕 P H) :
    ∃ Y N J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X H Y ∧
      IsSemimartingaleDecomposition 𝓕 P Y N J ∧ (∀ ω, Y 0 ω = 0) ∧
      (∃ (A : ℝ≥0 → Ω → ℝ) (hI : IsIntegrandFor 𝓕 P M A H), IsLocalMartingaleIntegral hI N) ∧
      ∀ᵐ ω ∂P, ∀ t, J t ω = hX.finiteVariation.integral H t ω := by
  obtain ⟨A, hI⟩ := hX.exists_isIntegrandFor hH hHb
  obtain ⟨N, hN⟩ := hI.exists_isLocalMartingaleIntegral
  -- the finite-variation part, set to `0` on the null set where `H` is unbounded
  set G : Set Ω := {ω | IsPathBounded H ω} with hG
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := hHb.ae_isPathBounded
  have hG0 (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h : MeasurableSet[𝓕 t] Gᶜ :=
      Filtration.IsComplete.measurableSet_of_null (ae_iff.1 hGae) t
    simpa using h.compl
  set J : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator (hX.finiteVariation.integral H t) with hJ
  have hJon {ω : Ω} (hω : ω ∈ G) :
      (fun t ↦ J t ω) = fun t ↦ hX.finiteVariation.integral H t ω :=
    funext fun t ↦ indicator_of_mem hω _
  have hJoff {ω : Ω} (hω : ω ∉ G) : (fun t ↦ J t ω) = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ indicator_of_notMem hω _
  have hJfv : IsFiniteVariationProcess 𝓕 J := by
    refine ⟨fun t ↦ (hX.finiteVariation.stronglyAdapted_integral hH t).indicator (hG0 t),
      fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
    · by_cases hω : ω ∈ G
      · rw [hJon hω]
        exact hX.finiteVariation.continuous_integral hH hω
      · rw [hJoff hω]
        exact continuous_const
    · by_cases hω : ω ∈ G
      · exact (congrFun (hJon hω) 0).trans (hX.finiteVariation.integral_zero H ω)
      · exact congrFun (hJoff hω) 0
    · by_cases hω : ω ∈ G
      · rw [hJon hω]
        exact hX.finiteVariation.locallyBoundedVariationOn_integral hH hω
      · rw [hJoff hω]
        exact (monotone_const.monotoneOn _).locallyBoundedVariationOn
  have hJae : ∀ᵐ ω ∂P, ∀ t, J t ω = hX.finiteVariation.integral H t ω :=
    hGae.mono fun ω hω t ↦ indicator_of_mem hω _
  have hY0 (ω : Ω) : N 0 ω + J 0 ω = 0 := by rw [hN.zero, hJfv.zero, add_zero]
  refine ⟨N + J, N, J, ⟨hN.adapted.add hJfv.adapted,
    fun ω ↦ (hN.continuous ω).add (hJfv.continuous ω),
    M, F, A, N, hX, hI, hN, hJae.mono fun ω h t ↦ ?_⟩,
    ⟨hN.isLocalMartingale, hN.adapted, hN.continuous, hN.zero, hJfv, fun t ω ↦ ?_⟩,
    hY0, ⟨A, hI, hN⟩, hJae⟩
  · rw [Pi.add_apply, Pi.add_apply, h t]
  · simp only [Pi.add_apply, hY0, zero_add]

/-- Two decompositions of the same process are indistinguishable. -/
theorem ae_eq_parts (hX' : IsSemimartingaleDecomposition 𝓕 P X M' F') :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M' t ω ∧ F t ω = F' t ω :=
  ae_forall_eq_of_decomposition hX.localMartingale hX'.localMartingale hX.adapted hX'.adapted
    hX.continuous hX'.continuous hX.zero hX'.zero
    (.of_forall hX.finiteVariation.boundedVariation)
    (.of_forall hX'.finiteVariation.boundedVariation)
    (.of_forall fun ω t ↦ by linarith [hX.eq_add t ω, hX'.eq_add t ω])

end IsSemimartingaleDecomposition

/-- Pathwise integrals against finite-variation processes with the same path agree. -/
theorem IsFiniteVariationProcess.integral_congr (hF : IsFiniteVariationProcess 𝓕 F)
    (hF' : IsFiniteVariationProcess 𝓕 F') {ω : Ω} (h : ∀ t, F t ω = F' t ω)
    (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) : hF.integral H t ω = hF'.integral H t ω := by
  have hV : ∀ s, variationProcess F 0 s ω = variationProcess F' 0 s ω := fun s ↦ by
    have e : (fun u ↦ F u ω) = fun u ↦ F' u ω := funext h
    change variationOnFromTo (fun u ↦ F u ω) univ 0 s
      = variationOnFromTo (fun u ↦ F' u ω) univ 0 s
    rw [e]
  have h1 : hF.variation.pathMeasure t ω = hF'.variation.pathMeasure t ω := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [IsIncreasingProcess.pathMeasure_Iic, IsIncreasingProcess.pathMeasure_Iic, hV]
  have h2 : hF.variationSub.pathMeasure t ω = hF'.variationSub.pathMeasure t ω := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [IsIncreasingProcess.pathMeasure_Iic, IsIncreasingProcess.pathMeasure_Iic]
    simp only [Pi.sub_apply, hV, h]
  simp only [IsFiniteVariationProcess.integral, IsIncreasingProcess.pathIntegral, h1, h2]

namespace IsSemimartingaleIntegral

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- The integrand of a semimartingale integral is predictable. -/
theorem predictable (hY : IsSemimartingaleIntegral 𝓕 P X H Y) :
    StronglyMeasurable[𝓕.predictable] H :=
  have ⟨_, _, _, _, _, hI, _⟩ := hY.parts
  hI.predictable

/-- The integrand of a semimartingale integral is locally bounded. -/
theorem locallyBounded (hY : IsSemimartingaleIntegral 𝓕 P X H Y) : IsLocallyBounded 𝓕 P H :=
  have ⟨_, _, _, _, _, hI, _⟩ := hY.parts
  hI.locallyBounded

/-- The integral can be computed from any decomposition of `X`. -/
theorem eq_add_of_decomposition (hY : IsSemimartingaleIntegral 𝓕 P X H Y)
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    {hI : IsIntegrandFor 𝓕 P M A H} (hN : IsLocalMartingaleIntegral hI N) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω + hX.finiteVariation.integral H t ω := by
  obtain ⟨M', F', A', N', hX', hI', hN', h⟩ := hY.parts
  have hparts := hX'.ae_eq_parts hX
  have hNN := hN'.congr_integrator hN (hparts.mono fun ω h t ↦ (h t).1)
  filter_upwards [h, hNN, hparts] with ω h1 h2 h3 t
  rw [h1 t, h2 t, hX'.finiteVariation.integral_congr hX.finiteVariation (fun s ↦ (h3 s).2)]

/-- **The integral is unique**, whatever decompositions of `X` are used. -/
theorem ae_eq (hY : IsSemimartingaleIntegral 𝓕 P X H Y)
    (hY' : IsSemimartingaleIntegral 𝓕 P X H Y') :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Y' t ω := by
  obtain ⟨M, F, A, N, hX, hI, hN, h⟩ := hY'.parts
  filter_upwards [hY.eq_add_of_decomposition hX hN, h] with ω h1 h2 t
  rw [h1 t, h2 t]

/-- **Linearity**: `∫ (H + a G) dX = ∫ H dX + a ∫ G dX`. -/
theorem add_smul {a : ℝ} {Z : ℝ≥0 → Ω → ℝ} (hY : IsSemimartingaleIntegral 𝓕 P X H Y)
    (hZ : IsSemimartingaleIntegral 𝓕 P X G Z) :
    IsSemimartingaleIntegral 𝓕 P X (H + a • G) (Y + a • Z) := by
  obtain ⟨M, F, A, N, hX, hI, hN, h⟩ := hY.parts
  have hGb := hZ.locallyBounded
  have hIG : IsIntegrandFor 𝓕 P M A G :=
    ⟨hI.localMartingale, hI.adapted, hI.continuous, hI.zero, hI.bracket, hZ.predictable, hGb⟩
  have haG : StronglyMeasurable[𝓕.predictable] (a • G) :=
    hZ.predictable.const_smul a
  have hIaG : IsIntegrandFor 𝓕 P M A (a • G) :=
    ⟨hI.localMartingale, hI.adapted, hI.continuous, hI.zero, hI.bracket, haG, hGb.const_mul a⟩
  have hIS : IsIntegrandFor 𝓕 P M A (H + a • G) :=
    ⟨hI.localMartingale, hI.adapted, hI.continuous, hI.zero, hI.bracket,
      hI.predictable.add haG, hI.locallyBounded.add (hGb.const_mul a)⟩
  obtain ⟨K, hK⟩ := hIG.exists_isLocalMartingaleIntegral
  have hS := hN.add (hK.smul a hIaG) hIS
  refine ⟨hY.adapted.add fun t ↦ (hZ.adapted t).const_smul a,
    fun ω ↦ (hY.continuous ω).add ((hZ.continuous ω).const_smul a),
    M, F, A, _, hX, hIS, hS, ?_⟩
  filter_upwards [h, hZ.eq_add_of_decomposition hX hK,
    hI.locallyBounded.ae_isPathBounded,
    hGb.ae_isPathBounded] with ω h1 h2 hb hb' t
  have hba : IsPathBounded (a • G) ω := fun T ↦ (hb' T).imp' (fun c ↦ |a| * c) fun c hc s hs ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc s hs) (abs_nonneg a)
  rw [hX.finiteVariation.integral_add hI.predictable haG hb hba, hX.finiteVariation.integral_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1 t, h2 t]
  ring

/-- **On a simple integrand** `∫ V dX` is the elementary sum. -/
theorem of_simple (hX : IsSemimartingaleDecomposition 𝓕 P X M F) (V : SimpleProcess ℝ 𝓕) :
    IsSemimartingaleIntegral 𝓕 P X (Function.uncurry ⇑V)
      (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V X) := by
  have hV := V.isStronglyPredictable
  obtain ⟨A, hI⟩ := hX.exists_isIntegrandFor hV (isLocallyBounded_simpleProcess V)
  have hN := IsLocalMartingaleIntegral.of_simple V hI
  have e (t : ℝ≥0) (ω : Ω) : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V X t ω
      = SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M t ω
        + hX.finiteVariation.integral (Function.uncurry ⇑V) t ω := by
    rw [hX.finiteVariation.integral_simple]
    simp only [simpleIntegral_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hX.eq_add (min p.2 t) ω, hX.eq_add (min p.1 t) ω]
    ring
  refine ⟨fun t ↦ ?_, fun ω ↦ ?_, M, F, A, _, hX, hI, hN, .of_forall fun ω t ↦ e t ω⟩
  · have h : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V X t = fun ω ↦
        SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M t ω
          + hX.finiteVariation.integral (Function.uncurry ⇑V) t ω := funext (e t)
    rw [h]
    exact (hN.adapted t).add (hX.finiteVariation.stronglyAdapted_integral hV t)
  · have hXc : Continuous fun t ↦ X t ω := by
      have h : (fun t ↦ X t ω) = fun t ↦ X 0 ω + M t ω + F t ω := funext fun t ↦ hX.eq_add t ω
      rw [h]
      exact (continuous_const.add (hX.continuous ω)).add (hX.finiteVariation.continuous ω)
    exact continuous_simpleIntegral V hXc

/-- **Dominated convergence** for `∫ H dX`, uniformly on `[0, T]` in probability. -/
theorem tendsto_measure_sub {Hk : ℕ → ℝ≥0 × Ω → ℝ} {Yk : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    (hYk : ∀ k, IsSemimartingaleIntegral 𝓕 P X (Hk k) (Yk k))
    (hY : IsSemimartingaleIntegral 𝓕 P X H Y)
    {ρ : ℕ → Ω → WithTop ℝ≥0} {c : ℕ → ℝ}
    (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hbk : ∀ k n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |Hk k (t, ω)| ≤ c n)
    (hb : ∀ n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |H (t, ω)| ≤ c n)
    (hlim : ∀ ω (t : ℝ≥0), 0 < t → Tendsto (fun k ↦ Hk k (t, ω)) atTop (𝓝 (H (t, ω))))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ∃ t ≤ T, ε ≤ |Yk k t ω - Y t ω|}) atTop (𝓝 0) := by
  obtain ⟨A, hI⟩ := hX.exists_isIntegrandFor hY.predictable hY.locallyBounded
  have hIk (k : ℕ) : IsIntegrandFor 𝓕 P M A (Hk k) :=
    ⟨hI.localMartingale, hI.adapted, hI.continuous, hI.zero, hI.bracket, (hYk k).predictable,
      (hYk k).locallyBounded⟩
  obtain ⟨N, hN⟩ := hI.exists_isLocalMartingaleIntegral
  choose Nk hNk using fun k ↦ (hIk k).exists_isLocalMartingaleIntegral
  have h1 := IsLocalMartingaleIntegral.tendsto_measure_sub (hk := hIk) hNk hN hρ hbk hb hlim T
    (half_pos hε)
  have h2 := hX.finiteVariation.tendsto_measure_integral_sub (fun k ↦ (hYk k).predictable)
    hY.predictable hρ hbk hb hlim T (half_pos hε)
  have h := h1.add h2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun k ↦ (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [(hYk k).eq_add_of_decomposition hX (hNk k),
    hY.eq_add_of_decomposition hX hN] with ω e1 e2
  rintro ⟨t, htT, ht⟩
  by_contra hcon
  change ¬((∃ t ≤ T, ε / 2 ≤ |Nk k t ω - N t ω|) ∨ ∃ t ≤ T, ε / 2
    ≤ |hX.finiteVariation.integral (Hk k) t ω - hX.finiteVariation.integral H t ω|) at hcon
  rw [not_or] at hcon
  have a1 := not_le.1 fun h ↦ hcon.1 ⟨t, htT, h⟩
  have a2 := not_le.1 fun h ↦ hcon.2 ⟨t, htT, h⟩
  have e : Yk k t ω - Y t ω = (Nk k t ω - N t ω)
      + (hX.finiteVariation.integral (Hk k) t ω - hX.finiteVariation.integral H t ω) := by
    rw [e1 t, e2 t]
    ring
  rw [e] at ht
  exact absurd (ht.trans (abs_add_le _ _)) (not_le.2 (by linarith))

end IsSemimartingaleIntegral

/-! ### Countably many dates -/

/-- A measurable function of time alone is predictable. -/
theorem stronglyMeasurable_predictable_time {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ f z.1 := by
  have h : StronglyMeasurable[𝓕.predictable] (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ t) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (𝓕 := 𝓕) (X := fun (t : ℝ≥0) (_ : Ω) ↦ t) (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ continuousWithinAt_id
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact (hf.comp h.measurable).stronglyMeasurable

/-- **A holding confined to countably many dates earns nothing**: `∫ 1_S(t) dX = 0` for `S`
countable. Left-point sums along grids inside `S` do not see this: they give the increment of
`X`. -/
theorem IsSemimartingaleDecomposition.isSemimartingaleIntegral_indicator_countable
    [IsProbabilityMeasure P] [𝓕.IsComplete P] (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    {S : Set ℝ≥0} (hS : S.Countable) :
    IsSemimartingaleIntegral 𝓕 P X (fun z ↦ S.indicator (fun _ ↦ 1) z.1) 0 := by
  set H : ℝ≥0 × Ω → ℝ := fun z ↦ S.indicator (fun _ ↦ 1) z.1 with hH
  have hHm : StronglyMeasurable[𝓕.predictable] H :=
    stronglyMeasurable_predictable_time (measurable_const.indicator hS.measurableSet)
  obtain ⟨A, hI⟩ := hX.exists_isIntegrandFor hHm (isLocallyBounded_of_bounded (c := 1) fun z ↦ by
    by_cases hz : z.1 ∈ S <;> simp [hH, hz])
  have hnull {D : ℝ≥0 → Ω → ℝ} (hD : IsIncreasingProcess 𝓕 D) (t : ℝ≥0) (ω : Ω) :
      ∀ᵐ s ∂hD.pathMeasure t ω, S.indicator (fun _ ↦ (1 : ℝ)) s = 0 := by
    have h : hD.pathMeasure t ω S = 0 :=
      (measure_null_iff_singleton hS).2 fun x _ ↦ hD.pathMeasure_singleton t ω x
    exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun s hs ↦ indicator_of_notMem hs _
  have hN : IsLocalMartingaleIntegral hI 0 := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ continuous_const, fun _ ↦ rfl,
      fun {τ T K c} d ↦ ?_⟩
    have h0 : H =ᵐ[(d.isBracket hI).doleans T] 0 := by
      have hmS : MeasurableSet[𝓕.predictable] {z : ℝ≥0 × Ω | z.1 ∈ S} := by
        have e : {z : ℝ≥0 × Ω | z.1 ∈ S} = H ⁻¹' {1} := by
          ext z
          by_cases hz : z.1 ∈ S <;> simp [hH, hz]
        rw [e]
        exact hHm.measurable (measurableSet_singleton 1)
      have hz : (d.isBracket hI).doleans T {z : ℝ≥0 × Ω | z.1 ∈ S} = 0 := by
        rw [(d.isBracket hI).doleans_apply T hmS]
        refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
        exact (measure_null_iff_singleton hS).2 fun x _ ↦
          (d.isBracket hI).pathMeasure_singleton T ω x
      exact (measure_eq_zero_iff_ae_notMem.1 hz).mono fun z hz ↦
        indicator_of_notMem (show z.1 ∉ S from hz) _
    have e : (d.memLp hI).toLp H = (0 : ℝ) • (d.memLp hI).toLp H := by
      rw [zero_smul]
      exact (Lp.eq_zero_iff_ae_eq_zero).2 ((d.memLp hI).coeFn_toLp.trans h0)
    have h : ∀ᵐ ω ∂P, ∀ t, d.integral hI t ω = 0 := by
      unfold IsLocalisedAt.integral
      rw [e]
      filter_upwards [(d.isBracket hI).integralProcess_smul (d.martingale hI)
        (d.memLp_integrator hI) T (continuous_stoppedProcess hI.continuous _) 0
          ((d.memLp hI).toLp H)]
        with ω hω t
      rw [hω t, zero_mul]
    filter_upwards [h] with ω hω t
    rw [hω t]
    rfl
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ continuous_const,
    M, F, A, 0, hX, hI, hN, .of_forall fun ω t ↦ ?_⟩
  have h {D : ℝ≥0 → Ω → ℝ} (hD : IsIncreasingProcess 𝓕 D) : hD.pathIntegral H t ω = 0 :=
    integral_eq_zero_of_ae (hnull hD t ω)
  simp only [IsFiniteVariationProcess.integral, h, sub_self, add_zero, Pi.zero_apply]

/-! ### Left-point Riemann sums -/

/-- The simple process equal to `W` on `(a, b]`, for `W` bounded and known at `a`. -/
noncomputable def bandProcess (a b : ℝ≥0) (hab : a ≤ b) (W : Ω → ℝ)
    (hW : Measurable[𝓕 a] W) (hWb : ∃ C, ∀ ω, ‖W ω‖ ≤ C) : SimpleProcess ℝ 𝓕 where
  valueBot := 0
  value := Finsupp.single (a, b) W
  le_of_mem_support_value p hp := by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    exact hab
  measurable_valueBot := measurable_const
  measurable_value' p hp := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
    rwa [Finsupp.single_eq_same]
  bounded_valueBot := ⟨0, fun _ ↦ by simp⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := hWb
    refine ⟨C, fun p hp ω ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
    rw [Finsupp.single_eq_same]
    exact hC ω

theorem coe_bandProcess (a b : ℝ≥0) (hab : a ≤ b) (W : Ω → ℝ) (hW : Measurable[𝓕 a] W)
    (hWb : ∃ C, ∀ ω, ‖W ω‖ ≤ C) (s : ℝ≥0) (ω : Ω) :
    bandProcess a b hab W hW hWb s ω = (Ioc a b).indicator (fun _ ↦ W ω) s := by
  rw [SimpleProcess.apply_eq]
  change ({⊥} : Set ℝ≥0).indicator (fun _ ↦ (0 : ℝ)) s
    + (Finsupp.single (a, b) W).sum (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) s) = _
  rw [Finsupp.sum_single_index (by simp), indicator_zero, zero_add]

/-- The sum of the bands `W i` on `(t i, t (i+1)]`, `i < n`. -/
theorem exists_stepProcess (t : ℕ → ℝ≥0) (ht : Monotone t) (W : ℕ → Ω → ℝ)
    (hW : ∀ i, Measurable[𝓕 (t i)] (W i)) (hWb : ∀ i, ∃ C, ∀ ω, ‖W i ω‖ ≤ C) (n : ℕ) :
    ∃ V : SimpleProcess ℝ 𝓕,
      (∀ s ω, V s ω = ∑ i ∈ Finset.range n, (Ioc (t i) (t (i + 1))).indicator
        (fun _ ↦ W i ω) s) ∧
      ∀ (Z : ℝ≥0 → Ω → ℝ) u ω, SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V Z u ω
        = ∑ i ∈ Finset.range n, W i ω * (Z (min (t (i + 1)) u) ω - Z (min (t i) u) ω) := by
  induction n with
  | zero =>
    refine ⟨0, fun s ω ↦ by simp, fun Z u ω ↦ ?_⟩
    rw [simpleIntegral_apply]
    simp
  | succ n ih =>
    obtain ⟨V, hV, hVi⟩ := ih
    set U := bandProcess (t n) (t (n + 1)) (ht n.le_succ) (W n) (hW n) (hWb n) with hU
    refine ⟨V + U, fun s ω ↦ ?_, fun Z u ω ↦ ?_⟩
    · rw [SimpleProcess.coe_add, Finset.sum_range_succ, Pi.add_apply, Pi.add_apply, hV, hU,
        coe_bandProcess]
    · have h : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) U Z u ω
          = W n ω * (Z (min (t (n + 1)) u) ω - Z (min (t n) u) ω) := by
        rw [simpleIntegral_apply]
        change ∑ p ∈ (Finsupp.single (t n, t (n + 1)) (W n)).support,
          Finsupp.single (t n, t (n + 1)) (W n) p ω * (Z (min p.2 u) ω - Z (min p.1 u) ω) = _
        rw [Finset.sum_subset Finsupp.support_single_subset, Finset.sum_singleton,
          Finsupp.single_eq_same]
        intro p _ hp
        rw [Finsupp.notMem_support_iff.1 hp, Pi.zero_apply, zero_mul]
      rw [SimpleProcess.integral_add_left, Pi.add_apply, Pi.add_apply, hVi, h,
        Finset.sum_range_succ]

/-- **Left-point Riemann sums converge to `∫ H dX`** uniformly on `[0, T]` in probability, for
`H` adapted, left-continuous and locally bounded (the last is part of `Y` being the integral of
`H`). The value `H(0)` may be unbounded. The grid is `tᵢ = i 2⁻ᵏ`, `i < k 2ᵏ`. -/
theorem IsSemimartingaleIntegral.tendsto_measure_leftPointSum [IsProbabilityMeasure P]
    [𝓕.IsComplete P] (hX : IsSemimartingaleDecomposition 𝓕 P X M F) {h : ℝ≥0 → Ω → ℝ}
    (had : StronglyAdapted 𝓕 h) (hlc : ∀ ω a, ContinuousWithinAt (fun t ↦ h t ω) (Iio a) a)
    (hY : IsSemimartingaleIntegral 𝓕 P X (Function.uncurry h) Y) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ P {ω | ∃ u ≤ T, ε ≤ |∑ i ∈ Finset.range (k * 2 ^ k),
      h (i / 2 ^ k) ω * (X (min ((i + 1 : ℕ) / 2 ^ k) u) ω - X (min (i / 2 ^ k) u) ω)
        - Y u ω|}) atTop (𝓝 0) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hY.locallyBounded.exists_bound_of_pos (had 0)
  set t : ℕ → ℕ → ℝ≥0 := fun k i ↦ i / 2 ^ k with htdef
  have htm (k : ℕ) : Monotone (t k) := fun i j hij ↦ by
    simp only [htdef]
    gcongr
  -- the values truncated at level `k`
  set W : ℕ → ℕ → Ω → ℝ := fun k i ω ↦ max (-k) (min k (h (t k i) ω)) with hWdef
  have hWm (k i : ℕ) : Measurable[𝓕 (t k i)] (W k i) :=
    measurable_const.max (measurable_const.min (had (t k i)).measurable)
  have hWb (k i : ℕ) : ∃ C, ∀ ω, ‖W k i ω‖ ≤ C := ⟨k, fun ω ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by simp) (min_le_left _ _)⟩⟩
  have hWle (k i : ℕ) (ω : Ω) : |W k i ω| ≤ |h (t k i) ω| := by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    refine abs_le.2 ⟨?_, ?_⟩
    · exact le_max_of_le_right (le_min ((neg_nonpos.2 (abs_nonneg _)).trans hk) (neg_abs_le _))
    · exact max_le ((neg_nonpos.2 hk).trans (abs_nonneg _))
        ((min_le_right _ _).trans (le_abs_self _))
  have hWeq (k i : ℕ) (ω : Ω) (hk : |h (t k i) ω| ≤ k) : W k i ω = h (t k i) ω := by
    obtain ⟨h1, h2⟩ := abs_le.1 hk
    simp only [hWdef, min_eq_right h2, max_eq_right h1]
  choose V hV hVi using fun k ↦ exists_stepProcess (𝓕 := 𝓕) (t k) (htm k) (W k) (hWm k)
    (hWb k) (k * 2 ^ k)
  -- at a point of a cell the step process takes the value at the left endpoint
  have hcell (k : ℕ) (s : ℝ≥0) (ω : Ω) (hs : 0 < s) :
      V k s ω = 0 ∨ ∃ i < k * 2 ^ k, t k i < s ∧ s ≤ t k (i + 1) ∧ V k s ω = W k i ω := by
    by_cases hex : ∃ i ∈ Finset.range (k * 2 ^ k), s ∈ Ioc (t k i) (t k (i + 1))
    · obtain ⟨i, hi, hsi⟩ := hex
      refine .inr ⟨i, Finset.mem_range.1 hi, hsi.1, hsi.2, ?_⟩
      rw [hV, Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ indicator_of_notMem (fun hsj ↦ ?_) _,
        indicator_of_mem hsi]
      rcases lt_or_gt_of_ne hji with hlt | hlt
      · exact (hsj.2.trans (htm k (Nat.succ_le_of_lt hlt))).not_gt hsi.1
      · exact (hsi.2.trans (htm k (Nat.succ_le_of_lt hlt))).not_gt hsj.1
    · refine .inl ?_
      rw [hV]
      exact Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun hsi ↦ hex ⟨i, hi, hsi⟩) _
  have hbk (k n : ℕ) (ω : Ω) (s : ℝ≥0) (hs : 0 < s) (hsρ : (s : WithTop ℝ≥0) ≤ ρ n ω) :
      |Function.uncurry ⇑(V k) (s, ω)| ≤ max (c n) 0 := by
    rw [Function.uncurry_apply_pair]
    rcases hcell k s ω hs with h0 | ⟨i, -, hi, -, he⟩
    · rw [h0, abs_zero]
      exact le_max_right _ _
    · rw [he]
      exact (hWle k i ω).trans ((hb n ω _ ((WithTop.coe_pos.2 hs).trans_le hsρ)
        ((WithTop.coe_le_coe.2 hi.le).trans hsρ)).trans
        (le_max_left _ _))
  have hlim (ω : Ω) (s : ℝ≥0) (hs : 0 < s) :
      Tendsto (fun k ↦ Function.uncurry ⇑(V k) (s, ω)) atTop (𝓝 (Function.uncurry h (s, ω))) := by
    simp only [Function.uncurry_apply_pair]
    -- the left endpoint of the cell of `s`
    set a : ℕ → ℝ≥0 := fun k ↦ t k (⌈s * 2 ^ k⌉₊ - 1) with ha
    have hpos (k : ℕ) : 0 < ⌈s * 2 ^ k⌉₊ := Nat.ceil_pos.2 (mul_pos hs (by positivity))
    have hsucc (k : ℕ) : ⌈s * 2 ^ k⌉₊ - 1 + 1 = ⌈s * 2 ^ k⌉₊ := Nat.sub_add_cancel (hpos k)
    have hlt (k : ℕ) : a k < s := by
      rw [ha, htdef]
      refine (div_lt_iff₀ (by positivity)).2 (Nat.lt_ceil.1 ?_)
      exact Nat.sub_lt (hpos k) one_pos
    have hle (k : ℕ) : s ≤ t k (⌈s * 2 ^ k⌉₊ - 1 + 1) := by
      rw [hsucc, htdef]
      exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)
    have hgap (k : ℕ) : s - (1 / 2) ^ k ≤ a k := by
      refine tsub_le_iff_right.2 ((hle k).trans_eq ?_)
      simp only [ha, htdef, Nat.cast_add, Nat.cast_one, add_div, div_pow, one_pow]
    have haT : Tendsto a atTop (𝓝[<] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hlt⟩
      have h0 : Tendsto (fun k : ℕ ↦ s - (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 (s - 0)) :=
        tendsto_const_nhds.sub (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      rw [tsub_zero] at h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hgap
        fun k ↦ (hlt k).le
    have hh : Tendsto (fun k ↦ h (a k) ω) atTop (𝓝 (h s ω)) := (hlc ω s).tendsto.comp haT
    refine hh.congr' ?_
    have hbd : ∀ᶠ k : ℕ in atTop, |h (a k) ω| ≤ k := by
      filter_upwards [hh.abs.eventually (eventually_lt_nhds (lt_add_one |h s ω|)),
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (|h s ω| + 1)] with k h1 h2
      exact h1.le.trans h2
    obtain ⟨m, hm⟩ := exists_nat_ge s
    filter_upwards [hbd, eventually_ge_atTop m] with k hk hmk
    have hmem : ⌈s * 2 ^ k⌉₊ - 1 ∈ Finset.range (k * 2 ^ k) := by
      have h1 : ⌈s * 2 ^ k⌉₊ ≤ k * 2 ^ k := by
        refine Nat.ceil_le.2 ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (hm.trans (by exact_mod_cast hmk)) zero_le
      exact Finset.mem_range.2 ((Nat.sub_lt (hpos k) one_pos).trans_le h1)
    rw [hV, Finset.sum_eq_single_of_mem _ hmem fun j _ hji ↦
        indicator_of_notMem (fun hsj ↦ ?_) _,
      indicator_of_mem (show s ∈ Ioc _ _ from ⟨hlt k, hle k⟩), hWeq k _ ω hk]
    rcases lt_or_gt_of_ne hji with hj | hj
    · exact (hsj.2.trans (htm k (Nat.succ_le_of_lt hj))).not_gt (hlt k)
    · exact ((hle k).trans (htm k (Nat.succ_le_of_lt hj))).not_gt hsj.1
  have hYk (k : ℕ) := IsSemimartingaleIntegral.of_simple hX (V k)
  have hmain := IsSemimartingaleIntegral.tendsto_measure_sub
    (Hk := fun k ↦ Function.uncurry ⇑(V k)) (c := fun n ↦ max (c n) 0) hX hYk hY hρ hbk
    (fun n ω s hs hsρ ↦ (hb n ω s ((WithTop.coe_pos.2 hs).trans_le hsρ) hsρ).trans
      (le_max_left _ _)) hlim T hε
  -- removing the truncation
  set E : ℕ → Set Ω := fun k ↦ ⋃ i : ℕ, {ω | t k i ≤ T ∧ (k : ℝ) < |h (t k i) ω|} with hE
  set E' : ℕ → Set Ω := fun m ↦ ⋃ k : ℕ, ⋃ _ : m ≤ k, E k with hE'
  have hEm (k : ℕ) : MeasurableSet (E k) := by
    refine MeasurableSet.iUnion fun i ↦ ?_
    by_cases hi : t k i ≤ T
    · simp only [hi, true_and]
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((had (t k i)).measurable.mono (𝓕.le _) le_rfl))
    · simp only [hi, false_and, ofPred_false, MeasurableSet.empty]
  have hE'm (m : ℕ) : MeasurableSet (E' m) :=
    .iUnion fun k ↦ .iUnion fun _ ↦ hEm k
  have hE'a : Antitone E' := fun m m' hm ↦
    iUnion_mono fun k ↦ iUnion_subset fun hk ↦ subset_iUnion_of_subset (hm.trans hk) subset_rfl
  have hE'0 : P (⋂ m, E' m) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hρ.tendsto_top] with ω hω hmem
    obtain ⟨n, hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
    obtain ⟨m, hm⟩ := exists_nat_ge (c n)
    have h1 := mem_iInter.1 hmem m
    simp only [hE', hE, mem_iUnion] at h1
    obtain ⟨k, hk, i, hiT, hi⟩ := h1
    have h2 := hb n ω (t k i) (hn.trans_le' zero_le) ((WithTop.coe_le_coe.2 hiT).trans hn.le)
    exact (h2.trans (hm.trans (by exact_mod_cast hk))).not_gt hi
  have hPE : Tendsto (fun k ↦ P (E k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P) (fun m ↦ (hE'm m).nullMeasurableSet) hE'a
      ⟨0, measure_ne_top _ _⟩
    rw [hE'0] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun k ↦ measure_mono (subset_iUnion_of_subset k (subset_iUnion_of_subset le_rfl subset_rfl))
  have hsum := hmain.add hPE
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun k ↦ (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨u, huT, hu⟩
  by_cases hωE : ω ∈ E k
  · exact .inr hωE
  refine .inl ⟨u, huT, ?_⟩
  have e : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V k) X u ω
      = ∑ i ∈ Finset.range (k * 2 ^ k), h (i / 2 ^ k) ω
        * (X (min ((i + 1 : ℕ) / 2 ^ k) u) ω - X (min (i / 2 ^ k) u) ω) := by
    rw [hVi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change W k i ω * (X (min (t k (i + 1)) u) ω - X (min (t k i) u) ω)
      = h (t k i) ω * (X (min (t k (i + 1)) u) ω - X (min (t k i) u) ω)
    rcases le_or_gt (t k i) u with hiu | hiu
    · rw [hWeq k i ω (not_lt.1 fun hlt ↦ hωE (mem_iUnion.2 ⟨i, hiu.trans huT, hlt⟩))]
    · rw [min_eq_right hiu.le, min_eq_right (hiu.le.trans (htm k i.le_succ)), sub_self, mul_zero,
        mul_zero]
  rwa [e]

end MathFinLib
