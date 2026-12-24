/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.DrivenLaw
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoTransport
public import MathFinLib.Probability.Brownian.SDE.LipschitzSolution

/-!
# The Yamada–Watanabe theorem for stochastic differential equations

For `dX = b(t, X) dt + σ(t, X) dB` with measurable coefficients that are integrable along every
continuous path, a state in `ι → ℝ` with `ι` finite, and a finite Brownian family `B`: if two
solutions on one filtered space with one `B` and one start always agree, then

* two solutions on two spaces with the same law of the start have the same law;
* every solution is a strong one: for each law `μ₀` on the state space there is one measurable `F`,
  adapted up to null sets, such that `X = F (X₀, B)` almost surely for every solution whose start
  has the law `μ₀`;
* if there is a solution on some space, there is one on every filtered space that has the null sets
  at time zero, for every start with the same law that is known at time zero.

Uniqueness is assumed and concluded for the solutions with paths in a given Borel set `𝒞` of paths,
for example the paths that stay at zero once they are there; `𝒞 = univ` is the usual case.
Lipschitz coefficients have pathwise uniqueness (`IsLipschitzCoeff.sdePathwiseUnique`), so for them
the law of the solution exists and is unique for each law of the start.

## What is assumed

* **Path-integrable coefficients** (`IsPathIntegrableCoeff`): along every continuous path the drift
  is integrable, and the diffusion coefficient square integrable, on bounded intervals of time. The
  usual definition of a weak solution asks this of the solution only, almost surely. Here a solution
  has admissible integrands on every path of its space, and the condition gives this on the whole
  path space, so that a solution can be moved there. Coefficients that are bounded on bounded sets
  of times and states satisfy it (`IsPathIntegrableCoeff.of_locallyBounded`). A coefficient that is
  not bounded in time, as the drift `t ^ (-1/2)`, can satisfy it too. A singularity in the state is
  excluded in general: the drift `|x| ^ (-1/2)` is not integrable along the path `t ^ 4`.
* **The null sets** in `ℱ 0` are used for the existence of a solution on a given space, because `F`
  is adapted up to null sets. We did not look for a counterexample without them.

Yamada and Watanabe (1971) also prove pathwise uniqueness under a condition on the modulus of
continuity of `σ`.
That theorem is not in this file; `Models/StochVol/Heston/CommonYamada.lean` has the case of a
square-root modulus, from a fixed start and for square-integrable integrands.

## Main definitions

* `IsPathIntegrableCoeff b σ`: the coefficients are jointly measurable, and integrable and square
  integrable along every continuous path.
* `brownianPath`: the path of a Brownian family as a random element of `C(ℝ≥0, J → ℝ)`.
* `solutionPairs b σ 𝒞`: the laws of (solution, Brownian path) on path space.

## Main results

* `IsPathIntegrableCoeff.of_locallyBounded`: coefficients that are bounded on bounded sets of times
  and states are path-integrable.
* `SolvesSDE.transport`, `SolvesSDE.comp`: a solution moved to another space, and to a new origin of
  time.
* `SolvesSDE.restart`: the equation after a time `r`, for any coefficients.
* `SolvesSDE.map_mem_solutionPairs`, `solvesSDE_of_map_mem_solutionPairs`: a process solves the
  equation if and only if the canonical pair does under the law of (process, Brownian path).
* `SDEPathwiseUniqueOn.sdeUniqueInLawOn`: pathwise uniqueness implies uniqueness in law.
* `SDEPathwiseUniqueOn.exists_solutionMap`, `sdePathwiseUniqueOn_iff`: pathwise uniqueness is the
  same as one solution map `F` for each law of the start.
* `SDEPathwiseUniqueOn.exists_solvesSDE`: existence on a given space from existence on some space.
* `SDEPathwiseUniqueOn.ae_eq_of_filtrations`: the two solutions may be adapted to different
  filtrations.
* `IsLipschitzCoeff.sdeUniqueInLaw`, `IsLipschitzCoeff.existsUnique_isWeakSolutionLaw`.

## References

* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]
* [T. G. Kurtz, *Weak and strong solutions of general stochastic models*][Kurtz2014]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.3.D

## Tags

stochastic differential equation, Yamada–Watanabe theorem, weak solution, strong solution,
uniqueness in law, pathwise uniqueness, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure measurePreserving_add_left_timeMeasure
  setIntegral_timeMeasure_add_left)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

universe u v w w'

variable {ι : Type u} {J : Type v}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {𝒞 : Set C(ℝ≥0, ι → ℝ)}

/-! ### Coefficients that are integrable along the paths -/

variable (b σ) in
/-- **Path-integrable coefficients**: jointly measurable, and along every continuous path the drift
is integrable and the diffusion coefficient square integrable in time on each `[0, T]`. -/
structure IsPathIntegrableCoeff : Prop where
  /-- The drift is jointly measurable in time and state. -/
  measurable_drift : Measurable (Function.uncurry b)
  /-- The diffusion coefficient is jointly measurable in time and state. -/
  measurable_diffusion : Measurable (Function.uncurry σ)
  /-- The drift is integrable in time along every continuous path. -/
  drift : ∀ (x : C(ℝ≥0, ι → ℝ)) (T : ℝ≥0) (i : ι),
    IntegrableOn (fun s ↦ b s (x s) i) (Ioc 0 T) timeMeasure
  /-- The diffusion coefficient is square integrable in time along every continuous path. -/
  diffusion : ∀ (x : C(ℝ≥0, ι → ℝ)) (T : ℝ≥0) (i : ι) (j : J),
    IntegrableOn (fun s ↦ σ s (x s) i j ^ 2) (Ioc 0 T) timeMeasure

variable [Finite ι] [Fintype J]

omit [Finite ι] in
/-- **Locally bounded coefficients are path-integrable**: it is enough that they are jointly
measurable, and bounded on bounded sets of times and states. -/
theorem IsPathIntegrableCoeff.of_locallyBounded [Fintype ι] (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ))
    (h : ∀ T R : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ‖b t x‖ ≤ C ∧ ‖σ t x‖ ≤ C) :
    IsPathIntegrableCoeff b σ := by
  have hC (x : C(ℝ≥0, ι → ℝ)) (T : ℝ≥0) :
      ∃ C : ℝ, ∀ s ≤ T, ‖b s (x s)‖ ≤ C ∧ ‖σ s (x s)‖ ≤ C := by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      x.continuous.continuousOn
    obtain ⟨C, hC⟩ := h T R.toNNReal
    exact ⟨C, fun s hs ↦ hC s hs _ ((hR s ⟨zero_le, hs⟩).trans (Real.le_coe_toNNReal R))⟩
  refine ⟨hb, hσ, fun x T i ↦ ?_, fun x T i j ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hC x T
    exact (integrableOn_comp_of_norm_le hb x.continuous.measurable fun s hs ↦ (hC s hs).1).eval i
  · obtain ⟨C, hC⟩ := hC x T
    exact integrableOn_sq_comp_of_norm_le hσ x.continuous.measurable (fun s hs ↦ (hC s hs).2) i j

omit [Finite ι] in
/-- Lipschitz coefficients are path-integrable. -/
theorem IsLipschitzCoeff.isPathIntegrableCoeff [Fintype ι] (h : IsLipschitzCoeff b σ) :
    IsPathIntegrableCoeff b σ := by
  obtain ⟨_, h0⟩ := h 0
  refine .of_locallyBounded h0.measurable_drift h0.measurable_diffusion fun T R ↦ ?_
  obtain ⟨K, hK⟩ := h T
  refine ⟨K * (R + 1), fun t ht x hx ↦ ⟨(hK.norm_drift_le ht x).trans ?_,
    (hK.norm_diffusion_le ht x).trans ?_⟩⟩ <;> gcongr

/-! ### Between a sample space and path space -/

section Path

variable {Ω : Type w} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ [Fintype J] in
/-- The path of a family of continuous real processes, as a point of `C(ℝ≥0, J → ℝ)`. -/
def brownianPath (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (ω : Ω) : C(ℝ≥0, J → ℝ) :=
  ⟨fun t j ↦ B j t ω, continuous_pi fun j ↦ hBc j ω⟩

omit mΩ [Fintype J] in
@[simp] theorem brownianPath_apply (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (ω : Ω) (t : ℝ≥0)
    (j : J) : brownianPath hBc ω t j = B j t ω := rfl

omit [Fintype J] in
/-- The path of a Brownian family is a random element of path space. -/
theorem measurable_brownianPath [Countable J] (hB : IsBrownianFamily B ℱ P)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) : Measurable (brownianPath hBc) :=
  measurable_driver hB.measurable

omit [Fintype J] in
/-- The pair of an adapted process and the Brownian path is adapted. -/
theorem measurable_pair_prodFiltration [Finite J] (hB : IsBrownianFamily B ℱ P)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X : Ω → C(ℝ≥0, ι → ℝ)}
    (hX : ∀ t, Measurable[ℱ t] fun ω ↦ X ω t) (t : ℝ≥0) :
    Measurable[ℱ t, prodFiltration (pathFiltration (ι → ℝ)) (pathFiltration (J → ℝ)) t]
      fun ω ↦ (X ω, brownianPath hBc ω) :=
  @Measurable.prodMk _ _ _ (_) (pathFiltration (ι → ℝ) t) (pathFiltration (J → ℝ) t) _ _
    (measurable_pathFiltration_of_adapted hX t)
    (measurable_pathFiltration_of_adapted
      (fun s ↦ @Measurable.of_eval _ _ _ (ℱ s) _ _ fun j ↦ (hB.adapted j s).measurable) t)

variable [IsProbabilityMeasure P]

/-- **Transport.** Let `B` and `B'` be Brownian families with continuous paths. Let `φ : Ω' → Ω`
preserve the measures, let the preimage under `φ` of every event of `ℱ (r + t)` be an event of
`ℱ' t`, for each `t`, and let the increments of `B'` be those of `B` after `r`, at `φ`. If `X`
solves the equation for `B`, then the path of `X ∘ φ` after `r` solves the equation for `B'`, with
the coefficients moved by `r`. -/
theorem SolvesSDE.transport {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ℱ' : Filtration ℝ≥0 mΩ'} {B' : J → ℝ≥0 → Ω' → ℝ}
    {hB : IsBrownianFamily B ℱ P} {X : Ω → C(ℝ≥0, ι → ℝ)} {r : ℝ≥0}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hB' : IsBrownianFamily B' ℱ' P')
    (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω) {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ)
    (hinc : ∀ j s t ω, B' j t ω - B' j s ω = B j (r + t) (φ ω) - B j (r + s) (φ ω))
    (hX : SolvesSDE hB b σ X) :
    SolvesSDE hB' (fun t ↦ b (r + t)) (fun t ↦ σ (r + t)) fun ω ↦ pathAfter r (X (φ ω)) :=
  fun T ↦ by
    have h := hX (r + T)
    refine ⟨fun t ↦ (h.adapted (r + t)).comp_measurable (hφℱ t),
      fun ω ↦ (pathAfter r (X (φ ω))).continuous, fun i ω ↦ ?_,
      fun i j ↦ (h.diffusion i j).transport hφℱ, ?_⟩
    · exact (measurePreserving_add_left_timeMeasure r T).integrable_comp_of_integrable
        ((h.drift i (φ ω)).mono_set (Ioc_subset_Ioc_left zero_le))
    filter_upwards [hφ.quasiMeasurePreserving.ae h.equation, ae_all_iff.2 fun i ↦
      ae_all_iff.2 fun j ↦ localItoMod_transport (hB.filtered j) (hBc j) (hB'.filtered j) (hBc' j)
        hφ hφℱ (hinc j) (h.diffusion i j) ((h.diffusion i j).transport hφℱ)] with ω h1 h2 t ht i
    have hrt : r + t ≤ r + T := add_le_add_right ht r
    simp only [pathAfter_apply, add_zero]
    rw [h1 (r + t) hrt i, h1 r le_self_add i, Finset.sum_congr rfl fun j _ ↦ h2 i j t ht,
      Finset.sum_sub_distrib, setIntegral_timeMeasure_add_left (f := fun s ↦ b s (X (φ ω) s) i)
        ((h.drift i (φ ω)).mono_set (Ioc_subset_Ioc_right hrt))]
    ring

/-- **Transport** by a map that preserves the measures and the increments of the driver and pulls
the events of `ℱ t` back to events of `ℱ' t`. -/
theorem SolvesSDE.comp {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ℱ' : Filtration ℝ≥0 mΩ'} {B' : J → ℝ≥0 → Ω' → ℝ}
    {hB : IsBrownianFamily B ℱ P} {X : Ω → C(ℝ≥0, ι → ℝ)}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hB' : IsBrownianFamily B' ℱ' P')
    (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω) {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ t] φ)
    (hinc : ∀ j s t ω, B' j t ω - B' j s ω = B j t (φ ω) - B j s (φ ω))
    (hX : SolvesSDE hB b σ X) : SolvesSDE hB' b σ fun ω ↦ X (φ ω) := by
  simpa only [zero_add, pathAfter_zero] using hX.transport (r := 0) hBc hB' hBc' hφ
    (fun t ↦ by rw [zero_add]; exact hφℱ t) (by simpa only [zero_add] using hinc)

/-- **Restart.** After the time `r` a solution solves the equation with the coefficients moved by
`r`, for the increments of the Brownian family after `r` and on the filtration `t ↦ ℱ (r + t)`. No
condition on the coefficients is needed. -/
theorem SolvesSDE.restart {hB : IsBrownianFamily B ℱ P} {X : Ω → C(ℝ≥0, ι → ℝ)}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) (r : ℝ≥0) :
    SolvesSDE (hB.shift r) (fun t ↦ b (r + t)) (fun t ↦ σ (r + t)) fun ω ↦ pathAfter r (X ω) :=
  hX.transport hBc (hB.shift r) (IsBrownianFamily.continuous_shift hBc r) (.id P)
    (fun _ ↦ measurable_id) fun _ _ _ _ ↦ sub_sub_sub_cancel_right _ _ _

/-- A solution stays a solution when the null sets are added to the filtration. -/
theorem SolvesSDE.nullAugmentation {hB : IsBrownianFamily B ℱ P} {X : Ω → C(ℝ≥0, ι → ℝ)}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) :
    SolvesSDE hB.nullAugmentation b σ X :=
  hX.comp hBc hB.nullAugmentation hBc (.id P) (fun _ ↦ measurable_id'' le_sup_left)
    fun _ _ _ _ ↦ rfl

omit [IsProbabilityMeasure P] in
/-- Two processes that agree along `φ` on `[0, T]` agree for the image measure, if both are
continuous in time almost surely. No measurability of the event is needed. -/
theorem ae_map_of_forall_comp_eq {Ω' : Type*} [MeasurableSpace Ω'] {φ : Ω → Ω'}
    (hφ : Measurable φ) {T : ℝ≥0} {f g : ℝ≥0 → Ω' → ℝ} (hf : ∀ t, AEMeasurable (f t) (P.map φ))
    (hg : ∀ t, AEMeasurable (g t) (P.map φ))
    (hfc : ∀ᵐ p ∂P.map φ, ContinuousOn (fun t ↦ f t p) (Icc 0 T))
    (hgc : ∀ᵐ p ∂P.map φ, ContinuousOn (fun t ↦ g t p) (Icc 0 T))
    (h : ∀ᵐ ω ∂P, ∀ t ≤ T, f t (φ ω) = g t (φ ω)) :
    ∀ᵐ p ∂P.map φ, ∀ t ≤ T, f t p = g t p := by
  have h1 (t : ℝ≥0) (ht : t ≤ T) : f t =ᵐ[P.map φ] g t := by
    have h2 : ∀ᵐ p ∂P.map φ, (hf t).mk _ p = (hg t).mk _ p := by
      refine (ae_map_iff hφ.aemeasurable
        (measurableSet_eq_fun (hf t).measurable_mk (hg t).measurable_mk)).2 ?_
      filter_upwards [h, ae_of_ae_map hφ.aemeasurable (hf t).ae_eq_mk,
        ae_of_ae_map hφ.aemeasurable (hg t).ae_eq_mk] with ω h3 h4 h5
      rw [← h4, ← h5, h3 t ht]
    filter_upwards [(hf t).ae_eq_mk, (hg t).ae_eq_mk, h2] with p h3 h4 h5
    rw [h3, h4, h5]
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h2 : ∀ᵐ p ∂P.map φ, ∀ d ∈ D, f (min d T) p = g (min d T) p :=
    (ae_ball_iff hDc).2 fun d _ ↦ h1 _ (min_le_right d T)
  filter_upwards [hfc, hgc, h2] with p h3 h4 h5 t ht
  have hm : Continuous fun t : ℝ≥0 ↦ min t T := continuous_id.min continuous_const
  have hmem (t : ℝ≥0) : min t T ∈ Icc 0 T := ⟨zero_le, min_le_right t T⟩
  have h6 := congrFun (Continuous.ext_on hD (h3.comp_continuous hm hmem)
    (h4.comp_continuous hm hmem) fun d hd ↦ h5 d hd) t
  simpa only [Function.comp_apply, min_eq_left ht] using h6

/-- The laws of the pairs (solution, Brownian path) with solutions in `𝒞`: the laws on
`C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)` under which the second coordinate is a Brownian family for the
filtration of both, and the first solves the equation. -/
def solutionPairs (b : ℝ≥0 → (ι → ℝ) → ι → ℝ) (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ)
    (𝒞 : Set C(ℝ≥0, ι → ℝ)) : Set (Measure (C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ))) :=
  {μ | ∃ (_ : IsProbabilityMeasure μ) (hB : IsDrivenBy (pathFiltration (ι → ℝ)) μ),
    SolvesSDE hB b σ Prod.fst ∧ ∀ᵐ p ∂μ, p.1 ∈ 𝒞}

/-- **From a sample space to path space.** For a solution `X` for `B` with paths in `𝒞`, the
canonical pair is a solution under the law of `(X, B)`. -/
theorem SolvesSDE.map_mem_solutionPairs (hc : IsPathIntegrableCoeff b σ)
    {hB : IsBrownianFamily B ℱ P}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X)
    (h𝒞 : MeasurableSet 𝒞) (hX𝒞 : ∀ᵐ ω ∂P, X ω ∈ 𝒞) :
    P.map (fun ω ↦ (X ω, brownianPath hBc ω)) ∈ solutionPairs b σ 𝒞 := by
  let φ : Ω → C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ) := fun ω ↦ (X ω, brownianPath hBc ω)
  have hφ : Measurable φ := hX.measurable.prodMk (measurable_brownianPath hB hBc)
  have hφℱ := measurable_pair_prodFiltration hB hBc hX.measurable_apply
  have hprob : IsProbabilityMeasure (P.map φ) := inferInstance
  have hB₀ : IsBrownianFamily (fun j t (p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)) ↦ p.2 t j)
      (prodFiltration (pathFiltration (ι → ℝ)) (pathFiltration (J → ℝ))) (P.map φ) :=
    isDrivenBy_map (measurable_pathFiltration_of_adapted hX.measurable_apply) hX.measurable
      (W := brownianPath hBc) hB
  have hc₀ (j : J) (p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)) : Continuous fun t ↦ p.2 t j :=
    (continuous_apply j).comp p.2.continuous
  have ha (t : ℝ≥0) :
      StronglyMeasurable[prodFiltration (pathFiltration (ι → ℝ)) (pathFiltration (J → ℝ)) t]
      fun p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ) ↦ p.1 t :=
    Measurable.stronglyMeasurable <| (measurable_eval_pathFiltration le_rfl).comp
      (@measurable_fst _ _ (pathFiltration (ι → ℝ) t) (pathFiltration (J → ℝ) t))
  refine ⟨hprob, hB₀, fun T ↦ ?_, (ae_map_iff hφ.aemeasurable (measurable_fst h𝒞)).2 hX𝒞⟩
  have hdr (i : ι) (p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)) := hc.drift p.1 T i
  have hdi (i : ι) (j : J) : PathwiseSquareIntegrable
      (prodFiltration (pathFiltration (ι → ℝ)) (pathFiltration (J → ℝ))) T
      fun s (p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)) ↦ σ s (p.1 s) i j :=
    ⟨isStronglyPredictable_comp (f := fun s x ↦ σ s x i j)
      (X := fun t (p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)) ↦ p.1 t)
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hc.measurable_diffusion)) ha
      fun p ↦ p.1.continuous, fun p ↦ hc.diffusion p.1 T i j⟩
  refine ⟨ha, fun p ↦ p.1.continuous, hdr, hdi, ?_⟩
  suffices h : ∀ i, ∀ᵐ p ∂P.map φ, ∀ t ≤ T, p.1 t i = p.1 0 i
      + ∫ s in Ioc 0 t, b s (p.1 s) i ∂timeMeasure
      + ∑ j, localItoMod (hB₀.filtered j) (hdi i j) t p by
    filter_upwards [ae_all_iff.2 h] with p hp t ht i using hp i t ht
  intro i
  have hbp : IsStronglyPredictable
      (prodFiltration (pathFiltration (ι → ℝ)) (pathFiltration (J → ℝ)))
      fun s (p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)) ↦ b s (p.1 s) i :=
    isStronglyPredictable_comp (f := fun t x ↦ b t x i)
      (X := fun t (p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ)) ↦ p.1 t)
      ((measurable_pi_apply i).comp hc.measurable_drift) ha fun p ↦ p.1.continuous
  have hev (t : ℝ≥0) : Measurable fun p : C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ) ↦ p.1 t i :=
    (measurable_pi_apply i).comp ((ContinuousMap.measurable_eval t).comp measurable_fst)
  refine ae_map_of_forall_comp_eq hφ (fun t ↦ (hev t).aemeasurable) (fun t ↦ ?_)
    (ae_of_all _ fun p ↦ ((continuous_apply i).comp p.1.continuous).continuousOn) ?_ ?_
  · refine (((hev 0).add ?_).add (Finset.measurable_sum _ fun j _ ↦ ?_)).aemeasurable
    · exact (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyPredictable hbp t).measurable.mono
        (Filtration.le _ t) le_rfl
    · exact ((localItoMod_isStronglyPredictable (hB₀.filtered j) (hc₀ j)
        (hdi i j)).isStronglyProgressive.stronglyAdapted t).measurable.mono
          (Filtration.le _ t) le_rfl
  · filter_upwards [ae_all_iff.2 fun j ↦ localItoMod_continuousOn (hB₀.filtered j) (hc₀ j)
      (hdi i j)] with p hp
    exact (continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc (hdr i p))).add
      (continuousOn_finsetSum _ fun j _ ↦ hp j)
  · filter_upwards [(hX T).equation, ae_all_iff.2 fun j ↦ localItoMod_comp (hB₀.filtered j) (hc₀ j)
      (hB.filtered j) (hBc j) (hφ.measurePreserving P) hφℱ (fun _ _ _ ↦ rfl) (hdi i j)
      ((hX T).diffusion i j)] with ω h1 h2 t ht
    rw [← Finset.sum_congr rfl fun j _ ↦ h2 j t ht]
    exact h1 t ht i

/-- **From path space to a sample space.** If the law of `(X, B)` makes the canonical pair a
solution, `X` solves the equation for `B`. The filtration may be any one for which `X` is adapted
and `B` is a Brownian family. -/
theorem solvesSDE_of_map_mem_solutionPairs {hB : IsBrownianFamily B ℱ P}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X : Ω → C(ℝ≥0, ι → ℝ)}
    (hX : ∀ t, Measurable[ℱ t] fun ω ↦ X ω t)
    (h : P.map (fun ω ↦ (X ω, brownianPath hBc ω)) ∈ solutionPairs b σ 𝒞) :
    SolvesSDE hB b σ X ∧ ∀ᵐ ω ∂P, X ω ∈ 𝒞 := by
  obtain ⟨_, hB₀, hs, h𝒞⟩ := h
  have hXm : Measurable X :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hφ : Measurable fun ω ↦ (X ω, brownianPath hBc ω) :=
    hXm.prodMk (measurable_brownianPath hB hBc)
  exact ⟨hs.comp (X := Prod.fst) (fun j p ↦ (continuous_apply j).comp p.2.continuous) hB hBc
    (hφ.measurePreserving P) (measurable_pair_prodFiltration hB hBc hX) fun _ _ _ _ ↦ rfl,
    ae_of_ae_map hφ.aemeasurable h𝒞⟩

/-- The law of a solution on a space of any universe is the law of a weak solution. -/
theorem SolvesSDE.isWeakSolutionLaw (hc : IsPathIntegrableCoeff b σ)
    {hB : IsBrownianFamily B ℱ P} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X) : IsWeakSolutionLaw b σ (P.map X) := by
  obtain ⟨hp, hB', hs, -⟩ := hX.map_mem_solutionPairs hc hBc .univ
    (ae_of_all _ fun _ ↦ mem_univ _)
  refine ⟨_, _, _, hp, _, _, hB', Prod.fst, fun j p ↦ by fun_prop, hs, ?_⟩
  exact Measure.map_map measurable_fst (hX.measurable.prodMk (measurable_brownianPath hB hBc))

/-- Uniqueness in law for two solutions on two spaces of any universes. -/
theorem SDEUniqueInLawOn.map_eq (hu : SDEUniqueInLawOn b σ 𝒞) (hc : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞) {hB : IsBrownianFamily B ℱ P}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X)
    (hX𝒞 : ∀ᵐ ω ∂P, X ω ∈ 𝒞) {Ω' : Type w'} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ℱ' : Filtration ℝ≥0 mΩ'} {B' : J → ℝ≥0 → Ω' → ℝ}
    {hB' : IsBrownianFamily B' ℱ' P'} (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    {X' : Ω' → C(ℝ≥0, ι → ℝ)} (hX' : SolvesSDE hB' b σ X') (hX'𝒞 : ∀ᵐ ω ∂P', X' ω ∈ 𝒞)
    (h0 : P.map (fun ω ↦ X ω 0) = P'.map fun ω ↦ X' ω 0) : P.map X = P'.map X' := by
  refine hu _ _ (hX.isWeakSolutionLaw hc hBc) (hX'.isWeakSolutionLaw hc hBc')
    ((ae_map_iff hX.measurable.aemeasurable h𝒞).2 hX𝒞)
    ((ae_map_iff hX'.measurable.aemeasurable h𝒞).2 hX'𝒞) ?_
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) hX.measurable,
    Measure.map_map (ContinuousMap.measurable_eval 0) hX'.measurable]
  exact h0

end Path

/-! ### The theorem -/

/-- The law of a weak solution with paths in `𝒞` is the first marginal of a law of a pair. -/
theorem IsWeakSolutionLaw.exists_mem_solutionPairs (hc : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞) {Q : Measure C(ℝ≥0, ι → ℝ)}
    (hQ : IsWeakSolutionLaw b σ Q) (hQ𝒞 : ∀ᵐ x ∂Q, x ∈ 𝒞) :
    ∃ μ ∈ solutionPairs b σ 𝒞, μ.map Prod.fst = Q := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, X, hBc, hX, rfl⟩ := hQ
  refine ⟨_, hX.map_mem_solutionPairs hc hBc h𝒞
    (ae_of_ae_map hX.measurable.aemeasurable hQ𝒞), ?_⟩
  exact Measure.map_map measurable_fst (hX.measurable.prodMk (measurable_brownianPath hB hBc))

omit [Fintype J] in
/-- The law of the start under a law of a pair. -/
theorem map_fst_zero (μ : Measure (C(ℝ≥0, ι → ℝ) × C(ℝ≥0, J → ℝ))) :
    μ.map (fun p ↦ p.1 0) = (μ.map Prod.fst).map fun x ↦ x 0 :=
  (Measure.map_map (ContinuousMap.measurable_eval 0) measurable_fst).symm

/-- Under the law of a pair the second coordinate is a Brownian family for the filtration of the
pair. -/
theorem isDrivenBy_of_mem_solutionPairs :
    ∀ μ ∈ solutionPairs b σ 𝒞, IsDrivenBy (pathFiltration (ι → ℝ)) μ :=
  fun _ ⟨_, hB, _⟩ ↦ hB

namespace SDEPathwiseUniqueOn

/-- Pathwise uniqueness for the equation is pathwise uniqueness for its laws on path space. -/
theorem pathwiseUniqueFromStart (h : SDEPathwiseUniqueOn b σ 𝒞) :
    PathwiseUniqueFromStart (solutionPairs b σ 𝒞) := by
  intro ρ hρ h₁ h₂ h0
  have hp : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  let 𝓖 := prodFiltration (prodFiltration (pathFiltration (ι → ℝ)) (pathFiltration (ι → ℝ)))
    (pathFiltration (J → ℝ))
  have hB : IsBrownianFamily
      (fun j t (p : (C(ℝ≥0, ι → ℝ) × C(ℝ≥0, ι → ℝ)) × C(ℝ≥0, J → ℝ)) ↦ p.2 t j) 𝓖 ρ := hρ
  have hBc : ∀ j (p : (C(ℝ≥0, ι → ℝ) × C(ℝ≥0, ι → ℝ)) × C(ℝ≥0, J → ℝ)),
      Continuous fun t ↦ p.2 t j := fun j p ↦ by fun_prop
  have hX₁ (t : ℝ≥0) : Measurable[𝓖 t]
      fun p : (C(ℝ≥0, ι → ℝ) × C(ℝ≥0, ι → ℝ)) × C(ℝ≥0, J → ℝ) ↦ p.1.1 t :=
    (measurable_eval_pathFiltration le_rfl).comp
      ((@measurable_fst _ _ (pathFiltration (ι → ℝ) t) (pathFiltration (ι → ℝ) t)).comp
        (@measurable_fst _ _ (prodFiltration _ _ t) (pathFiltration (J → ℝ) t)))
  have hX₂ (t : ℝ≥0) : Measurable[𝓖 t]
      fun p : (C(ℝ≥0, ι → ℝ) × C(ℝ≥0, ι → ℝ)) × C(ℝ≥0, J → ℝ) ↦ p.1.2 t :=
    (measurable_eval_pathFiltration le_rfl).comp
      ((@measurable_snd _ _ (pathFiltration (ι → ℝ) t) (pathFiltration (ι → ℝ) t)).comp
        (@measurable_fst _ _ (prodFiltration _ _ t) (pathFiltration (J → ℝ) t)))
  have h1 := solvesSDE_of_map_mem_solutionPairs (hB := hB) hBc hX₁ h₁
  have h2 := solvesSDE_of_map_mem_solutionPairs (hB := hB) hBc hX₂ h₂
  exact h _ ρ 𝓖 _ hB hBc _ _ h1.1 h2.1 h1.2 h2.2 h0

/-- **Pathwise uniqueness implies uniqueness in law** (Yamada and Watanabe), for path-integrable
coefficients and among the solutions with paths in a Borel set `𝒞`. -/
theorem sdeUniqueInLawOn (h : SDEPathwiseUniqueOn b σ 𝒞) (hc : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞) : SDEUniqueInLawOn b σ 𝒞 := by
  intro Q Q' hQ hQ' hQ𝒞 hQ'𝒞 h0
  obtain ⟨μ, hμ, rfl⟩ := hQ.exists_mem_solutionPairs hc h𝒞 hQ𝒞
  obtain ⟨μ', hμ', rfl⟩ := hQ'.exists_mem_solutionPairs hc h𝒞 hQ'𝒞
  rw [h.pathwiseUniqueFromStart.eq_of_map_start_eq isDrivenBy_of_mem_solutionPairs hμ hμ'
    (by rwa [map_fst_zero, map_fst_zero])]

/-- **Under pathwise uniqueness every solution is a strong one**, for path-integrable coefficients.
For each law `μ₀` on the state space there is one measurable `F` with `X = F (X₀, B)` almost surely
for every solution `X` with paths in `𝒞` whose start has the law `μ₀`, on every space and for every
Brownian family `B` with continuous paths. The map `F` is adapted to the filtration of the start and
the driver, completed with the null sets of the law of `(X₀, B)`. This does not say that there is a
solution. -/
theorem exists_solutionMap (h : SDEPathwiseUniqueOn b σ 𝒞) (hc : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞) (μ₀ : Measure (ι → ℝ)) :
    ∃ F : (ι → ℝ) × C(ℝ≥0, J → ℝ) → C(ℝ≥0, ι → ℝ), Measurable F ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : J → ℝ≥0 → Ω → ℝ)
        (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
        (X : Ω → C(ℝ≥0, ι → ℝ)), SolvesSDE hB b σ X → (∀ᵐ ω ∂P, X ω ∈ 𝒞) →
        P.map (fun ω ↦ X ω 0) = μ₀ →
          (∀ᵐ ω ∂P, X ω = F (X ω 0, brownianPath hBc ω)) ∧
          ∀ t, Measurable[startFiltration (ι → ℝ) J t ⊔ nullsAlg inferInstance
            (P.map fun ω ↦ (X ω 0, brownianPath hBc ω)), pathFiltration (ι → ℝ) t] F := by
  have hS := h.pathwiseUniqueFromStart
  by_cases hex : ∃ μ ∈ solutionPairs b σ 𝒞, μ.map (fun p ↦ p.1 0) = μ₀
  · obtain ⟨μ, hμ, hμ₀⟩ := hex
    obtain ⟨F, hF, hFt, hμF⟩ := hS.exists_strong isDrivenBy_of_mem_solutionPairs hμ
    refine ⟨F, hF, fun Ω _ P _ ℱ B hB hBc X hX hX𝒞 h0 ↦ ?_⟩
    have hφ : Measurable fun ω ↦ (X ω, brownianPath hBc ω) :=
      hX.measurable.prodMk (measurable_brownianPath hB hBc)
    have he : P.map (fun ω ↦ (X ω, brownianPath hBc ω)) = μ :=
      hS.eq_of_map_start_eq isDrivenBy_of_mem_solutionPairs
        (hX.map_mem_solutionPairs hc hBc h𝒞 hX𝒞) hμ (by
          rw [hμ₀, ← h0]
          exact Measure.map_map ((ContinuousMap.measurable_eval 0).comp measurable_fst) hφ)
    have hs : P.map (fun ω ↦ (X ω 0, brownianPath hBc ω)) = μ.map fun p ↦ (p.1 0, p.2) := by
      rw [← he]
      exact (Measure.map_map (((ContinuousMap.measurable_eval 0).comp measurable_fst).prodMk
        measurable_snd) hφ).symm
    rw [hs]
    rw [← he] at hμF
    exact ⟨ae_of_ae_map hφ.aemeasurable hμF, hFt⟩
  · refine ⟨fun _ ↦ 0, measurable_const, fun Ω _ P _ ℱ B hB hBc X hX hX𝒞 h0 ↦ (hex
      ⟨_, hX.map_mem_solutionPairs hc hBc h𝒞 hX𝒞, ?_⟩).elim⟩
    rw [← h0]
    exact Measure.map_map ((ContinuousMap.measurable_eval 0).comp measurable_fst)
      (hX.measurable.prodMk (measurable_brownianPath hB hBc))

/-- **Strong existence from weak existence and pathwise uniqueness**, for path-integrable
coefficients. Let `Q` be the law of a weak solution with paths in `𝒞`. On every filtered space that
has the null sets in `ℱ 0`, for every Brownian family with continuous paths and for every start `y`
that is known at time zero and has the law of the start under `Q`, there is a solution from `y`, and
its law is `Q`. -/
theorem exists_solvesSDE (h : SDEPathwiseUniqueOn b σ 𝒞) (hc : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞) {Q : Measure C(ℝ≥0, ι → ℝ)}
    (hQ : IsWeakSolutionLaw b σ Q) (hQ𝒞 : ∀ᵐ x ∂Q, x ∈ 𝒞) {Ω : Type w} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (h0 : nullsAlg mΩ P ≤ ℱ 0) (hB : IsBrownianFamily B ℱ P)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {y : Ω → ι → ℝ} (hy : Measurable[ℱ 0] y)
    (hyQ : P.map y = Q.map fun x ↦ x 0) :
    ∃ X, SolvesSDE hB b σ X ∧ (∀ᵐ ω ∂P, X ω ∈ 𝒞) ∧ (∀ᵐ ω ∂P, X ω 0 = y ω) ∧ P.map X = Q := by
  obtain ⟨μ, hμ, rfl⟩ := hQ.exists_mem_solutionPairs hc h𝒞 hQ𝒞
  obtain ⟨X, hX, hX0, hXμ⟩ := h.pathwiseUniqueFromStart.exists_solution
    isDrivenBy_of_mem_solutionPairs hμ h0 hy (hyQ.trans (map_fst_zero μ).symm)
    (W := brownianPath hBc) hB
  obtain ⟨h1, h2⟩ := solvesSDE_of_map_mem_solutionPairs (hB := hB) hBc hX (hXμ ▸ hμ)
  refine ⟨X, h1, h2, hX0, ?_⟩
  rw [← hXμ]
  exact (Measure.map_map measurable_fst
    (h1.measurable.prodMk (measurable_brownianPath hB hBc))).symm

/-- **The two solutions may be adapted to different filtrations.** Under pathwise uniqueness, for
path-integrable coefficients, two solutions with paths in `𝒞` for one process `B` and with the same
start agree almost surely, also when `B` is a Brownian family for two filtrations and each solution
is adapted to its own. This is the uniqueness of Karatzas and Shreve (Definition 5.3.2). -/
theorem ae_eq_of_filtrations (h : SDEPathwiseUniqueOn b σ 𝒞) (hc : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞) {Ω : Type w} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ P} {hB' : IsBrownianFamily B 𝒢 P}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X X' : Ω → C(ℝ≥0, ι → ℝ)}
    (hX : SolvesSDE hB b σ X) (hX' : SolvesSDE hB' b σ X') (hX𝒞 : ∀ᵐ ω ∂P, X ω ∈ 𝒞)
    (hX'𝒞 : ∀ᵐ ω ∂P, X' ω ∈ 𝒞) (h0 : ∀ᵐ ω ∂P, X ω 0 = X' ω 0) : ∀ᵐ ω ∂P, X ω = X' ω := by
  obtain ⟨F, -, hF⟩ := h.exists_solutionMap hc h𝒞 (P.map fun ω ↦ X ω 0)
  filter_upwards [(hF Ω P ℱ B hB hBc X hX hX𝒞 rfl).1,
    (hF Ω P 𝒢 B hB' hBc X' hX' hX'𝒞 (Measure.map_congr h0).symm).1, h0] with ω h1 h2 h3
  rw [h1, h2, h3]

end SDEPathwiseUniqueOn

/-- **Pathwise uniqueness is the existence of a solution map**, for path-integrable coefficients:
for each law `μ₀` on the state space, one measurable `F` with `X = F (X₀, B)` almost surely for
every solution `X` with paths in `𝒞` whose start has the law `μ₀`. Neither side says that there is a
solution. -/
theorem sdePathwiseUniqueOn_iff (hc : IsPathIntegrableCoeff b σ)
    (h𝒞 : MeasurableSet 𝒞) :
    SDEPathwiseUniqueOn b σ 𝒞 ↔ ∀ μ₀ : Measure (ι → ℝ),
      ∃ F : (ι → ℝ) × C(ℝ≥0, J → ℝ) → C(ℝ≥0, ι → ℝ), Measurable F ∧
        ∀ (Ω : Type max u v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : J → ℝ≥0 → Ω → ℝ)
          (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
          (X : Ω → C(ℝ≥0, ι → ℝ)), SolvesSDE hB b σ X → (∀ᵐ ω ∂P, X ω ∈ 𝒞) →
          P.map (fun ω ↦ X ω 0) = μ₀ → ∀ᵐ ω ∂P, X ω = F (X ω 0, brownianPath hBc ω) := by
  refine ⟨fun h μ₀ ↦ ?_, fun h Ω _ P _ ℱ B hB hBc X X' hX hX' hX𝒞 hX'𝒞 h0 ↦ ?_⟩
  · obtain ⟨F, hF, hFX⟩ := h.exists_solutionMap hc h𝒞 μ₀
    exact ⟨F, hF, fun Ω _ P _ ℱ B hB hBc X hX hX𝒞 h0 ↦ (hFX Ω P ℱ B hB hBc X hX hX𝒞 h0).1⟩
  · obtain ⟨F, -, hF⟩ := h (P.map fun ω ↦ X ω 0)
    filter_upwards [hF Ω P ℱ B hB hBc X hX hX𝒞 rfl,
      hF Ω P ℱ B hB hBc X' hX' hX'𝒞 (Measure.map_congr h0).symm, h0] with ω h1 h2 h3
    rw [h1, h2, h3]

/-! ### Lipschitz coefficients -/

omit [Finite ι] in
/-- **Uniqueness in law for Lipschitz coefficients.** -/
theorem IsLipschitzCoeff.sdeUniqueInLaw [Fintype ι] (hc : IsLipschitzCoeff b σ) :
    SDEUniqueInLaw b σ :=
  hc.sdePathwiseUnique.sdeUniqueInLawOn hc.isPathIntegrableCoeff .univ

omit [Finite ι] in
/-- **For Lipschitz coefficients each law of the start gives exactly one law of the solution.** The
start needs no moment. -/
theorem IsLipschitzCoeff.existsUnique_isWeakSolutionLaw [Fintype ι] (hc : IsLipschitzCoeff b σ)
    (μ₀ : Measure (ι → ℝ)) [IsProbabilityMeasure μ₀] :
    ∃! Q, IsWeakSolutionLaw b σ Q ∧ Q.map (fun x ↦ x 0) = μ₀ := by
  obtain ⟨Q, hQ, h0⟩ := hc.exists_isWeakSolutionLaw μ₀
  exact ⟨Q, ⟨hQ, h0⟩, fun Q' ⟨hQ', h0'⟩ ↦ hc.sdeUniqueInLaw Q' Q hQ' hQ
    (ae_of_all _ fun _ ↦ mem_univ _) (ae_of_all _ fun _ ↦ mem_univ _) (h0'.trans h0.symm)⟩

end MathFinLib.FilteredIto
