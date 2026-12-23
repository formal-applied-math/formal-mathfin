/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Brownian.SDE.LipschitzSolutionMap
public import MathFinLib.Probability.Martingales.MarkovMartingale
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The Markov property of a Lipschitz stochastic differential equation

Let `X` solve `dX = b(t, X) dt + σ(t, X) dB` with a state in `ι → ℝ`, `ι` finite, and coefficients
that are jointly measurable and, on each `[0, T]`, Lipschitz in the state and bounded at the origin
(`IsLipschitzCoeff`). For `s ≤ t` the conditional law of `X t` given `ℱ s` is the law of the
solution that is at `X s` at the time `s`.

The law is a Mathlib `Kernel`. `solutionKernel hc x` is the law on `C(ℝ≥0, ι → ℝ)` of the solution
from the point `x`; by uniqueness in law it does not depend on the space or on the driver
(`SolvesSDE.map_eq_solutionKernel`). `transitionKernel hc s t x` is the law at `t` of the solution
that is at `x` at `s`. The coefficients may depend on time. If they do not, moving them by `s`
changes nothing, and `transitionKernel hc s t x` is the law of the solution started at `x` at time
zero and run for `t - s` (`transitionKernel_eq_of_const`).

The proof: the path after `s` solves the equation moved by `s` (`SolvesSDE.restart`), so it is
`F (X s, W)` with one map `F` for all starts and with the increments `W` of the driver after `s`,
which are independent of `ℱ s`. The freezing lemma (`condExp_comp_prodMk_of_indep`) does the rest.

This is a textbook theorem.

## What is assumed

* **The filtration** is any filtration on which `B` is a Brownian family. It need not be right
  continuous, and no null sets are needed in `ℱ 0`: they serve only for the existence of a solution
  on a given space (`IsLipschitzCoeff.exists_solvesSDE`), and here `X` is given.
* **The times** `s` and `t` are fixed. The strong Markov property, at a stopping time, is not here.
* **The start** is any random point known at time zero. No moment is assumed.

## Main definitions

* `solutionKernel`: the law on path space of the solution from a point, as a kernel in the point.
* `transitionKernel`: the law at the time `t` of the solution that is at a point at the time `s`.

## Main results

* `SolvesSDE.condExp_prodMk_pathAfter`, `SolvesSDE.condExp_pathAfter`: the Markov property for the
  whole path after `s`.
* `SolvesSDE.condExp_eq`: the Markov property at one time.
* `SolvesSDE.hasCondDistrib`: the conditional law of `X t` given `X s`.
* `SolvesSDE.map_eq_transitionKernel`: the transition law is the law of the solution on every space.
* `transitionKernel_of_le`, `transitionKernel_eq_of_const`: the point mass for `t ≤ s`, and a
  function of `t - s` if the coefficients do not depend on time.
* `SolvesSDE.isMarkovProcess`: a solution is an `IsMarkovProcess`.
* `transitionKernel_comp`: the Chapman–Kolmogorov equation.
* `continuous_integral_solutionKernel`, `continuous_integral_transitionKernel`: the Feller property,
  for bounded continuous functionals of the path and at one time.
* `IsLipschitzSDESolution.condExp_eq`: the Markov property of the scalar strong solution of
  `Probability/Brownian/Ito/Filtered/SDEGlobal.lean`.

## References

* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 7.1.2
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.4

## Tags

Markov property, transition kernel, Chapman–Kolmogorov equation, Feller property, stochastic
differential equation, Lipschitz coefficients, MSC 60H10, MSC 60J25, MSC 60J60
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal ENNReal BoundedContinuousFunction

universe u v w

variable {ι : Type u} {J : Type v} [Fintype ι] [Fintype J]
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}

/-! ### The law of the solution from a point -/

/-- One space with a solution from each point of the state space. -/
theorem IsLipschitzCoeff.exists_solvesSDE_from (hc : IsLipschitzCoeff b σ) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : J → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B ℱ P)
      (Y : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)), (∀ j ω, Continuous fun t ↦ B j t ω) ∧
      ∀ x, SolvesSDE hB b σ (Y x) ∧ ∀ᵐ ω ∂P, Y x ω 0 = x := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, hBc, -⟩ := exists_isBrownianFamily J
  choose Y hY using fun x : ι → ℝ ↦ hc.exists_solvesSDE le_sup_right hB.nullAugmentation hBc
    (y := fun _ ↦ x) measurable_const
  exact ⟨Ω, _, P, _, _, B, hB.nullAugmentation, Y, hBc, hY⟩

/-- For Lipschitz coefficients the laws of the solutions from the points of the state space form a
kernel. -/
theorem IsLipschitzCoeff.exists_solutionKernel (hc : IsLipschitzCoeff b σ) :
    ∃ κ : Kernel (ι → ℝ) C(ℝ≥0, ι → ℝ), ∀ x,
      IsWeakSolutionLaw b σ (κ x) ∧ (κ x).map (fun w ↦ w 0) = Measure.dirac x := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, Y, hBc, hY⟩ := hc.exists_solvesSDE_from
  obtain ⟨F, hF, h⟩ := hc.exists_solutionMap
  refine ⟨(Kernel.id ×ₖ Kernel.const _ (P.map (brownianPath hBc))).map F, fun x ↦ ?_⟩
  have he : (Kernel.id ×ₖ Kernel.const _ (P.map (brownianPath hBc))).map F x = P.map (Y x) := by
    rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left,
      Measure.map_map (hF.comp measurable_prodMk_left) (measurable_brownianPath hB hBc)]
    refine Measure.map_congr ?_
    filter_upwards [(h Ω P ℱ B hB hBc).1 _ (hY x).1, (hY x).2] with ω h1 h2
    rw [h1, h2]
    rfl
  rw [he, Measure.map_map (ContinuousMap.measurable_eval 0) (hY x).1.measurable]
  exact ⟨(hY x).1.isWeakSolutionLaw hc.isPathIntegrableCoeff hBc,
    (hasLaw_dirac_of_ae_eq (hY x).2).map_eq⟩

/-- The law on path space of the solution from the point `x`, as a kernel in `x`. -/
def solutionKernel (hc : IsLipschitzCoeff b σ) : Kernel (ι → ℝ) C(ℝ≥0, ι → ℝ) :=
  hc.exists_solutionKernel.choose

/-- `solutionKernel hc x` is the law of a weak solution. -/
theorem isWeakSolutionLaw_solutionKernel (hc : IsLipschitzCoeff b σ) (x : ι → ℝ) :
    IsWeakSolutionLaw b σ (solutionKernel hc x) :=
  (hc.exists_solutionKernel.choose_spec x).1

/-- Under `solutionKernel hc x` the path starts at `x`. -/
theorem map_eval_zero_solutionKernel (hc : IsLipschitzCoeff b σ) (x : ι → ℝ) :
    (solutionKernel hc x).map (fun w ↦ w 0) = Measure.dirac x :=
  (hc.exists_solutionKernel.choose_spec x).2

instance (hc : IsLipschitzCoeff b σ) : IsMarkovKernel (solutionKernel hc) := ⟨fun x ↦ by
  obtain ⟨_, _, _, _, _, _, _, X, -, hX, he⟩ := isWeakSolutionLaw_solutionKernel hc x
  rw [← he]
  infer_instance⟩

section Space

variable {Ω : Type w} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ P}
  {X : Ω → C(ℝ≥0, ι → ℝ)}

/-- Every solution from the point `x`, on any space and for any filtration, has the law
`solutionKernel hc x`. -/
theorem SolvesSDE.map_eq_solutionKernel (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) {x : ι → ℝ}
    (hx : ∀ᵐ ω ∂P, X ω 0 = x) : P.map X = solutionKernel hc x := by
  refine hc.sdeUniqueInLaw _ _ (hX.isWeakSolutionLaw hc.isPathIntegrableCoeff hBc)
    (isWeakSolutionLaw_solutionKernel hc x) (ae_of_all _ fun _ ↦ mem_univ _)
    (ae_of_all _ fun _ ↦ mem_univ _) ?_
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) hX.measurable, map_eval_zero_solutionKernel]
  exact (hasLaw_dirac_of_ae_eq hx).map_eq

/-! ### The Markov property -/

/-- The path of a solution after `s` is a function of its value at `s` and of a random path that is
independent of `ℱ s`. The laws of this function for a fixed value at `s` form the solution
kernel. -/
theorem SolvesSDE.exists_pathAfter_eq (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) (s : ℝ≥0) :
    ∃ (F : (ι → ℝ) × C(ℝ≥0, J → ℝ) → C(ℝ≥0, ι → ℝ)) (W : Ω → C(ℝ≥0, J → ℝ)), Measurable F ∧
      Measurable W ∧ Indep (MeasurableSpace.comap W inferInstance) (ℱ s) P ∧
      (∀ᵐ ω ∂P, pathAfter s (X ω) = F (X ω s, W ω)) ∧
      ∀ x, (P.map W).map (fun w ↦ F (x, w)) = solutionKernel (hc.shift s) x := by
  obtain ⟨F, hF, h⟩ := (hc.shift s).exists_solutionMap
  have hWc := IsBrownianFamily.continuous_shift hBc s
  obtain ⟨h1, h2⟩ := h Ω P _ _ (hB.shift s) hWc
  refine ⟨F, brownianPath hWc, hF, measurable_brownianPath (hB.shift s) hWc, ?_, ?_, fun x ↦ ?_⟩
  · refine indep_of_indep_of_le_left (hB.future_independent s).symm (Measurable.comap_le ?_)
    refine @measurable_driver J _ Ω (MeasurableSpace.comap _ _) _ fun j t ↦ ?_
    exact Measurable.comp (g := fun w : J → ℝ≥0 → ℝ ↦ w j t) (by fun_prop) (comap_measurable _)
  · simpa using h1 _ (hX.restart hBc s)
  · obtain ⟨Y, hY, hYF⟩ := h2 (fun _ ↦ x) measurable_const
    have hFx : Measurable fun w ↦ F (x, w) := hF.comp measurable_prodMk_left
    rw [Measure.map_map hFx (measurable_brownianPath (hB.shift s) hWc),
      ← hY.map_eq_solutionKernel (hc.shift s) hWc (hYF.mono fun ω hω ↦ hω.1)]
    exact Measure.map_congr (hYF.mono fun ω hω ↦ hω.2.symm)

/-- **The Markov property for paths, with a parameter from the past.** Let `Z` be known at `s`.
Given `ℱ s`, the mean of `G` at `Z` and at the path of a solution after `s` is the mean over the
path of the solution from `X s`, for the coefficients moved by `s`, with `Z` held fixed. -/
theorem SolvesSDE.condExp_prodMk_pathAfter {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace α] (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) (s : ℝ≥0) {Z : Ω → α}
    (hZ : Measurable[ℱ s] Z) {G : α × C(ℝ≥0, ι → ℝ) → E} (hG : StronglyMeasurable G)
    (hGi : Integrable (fun ω ↦ G (Z ω, pathAfter s (X ω))) P) :
    P[fun ω ↦ G (Z ω, pathAfter s (X ω)) | ℱ s]
      =ᵐ[P] fun ω ↦ ∫ w, G (Z ω, w) ∂(solutionKernel (hc.shift s) (X ω s)) := by
  obtain ⟨F, W, hF, hW, hi, hXF, hκ⟩ := hX.exists_pathAfter_eq hc hBc s
  have h1 : (fun ω ↦ G (Z ω, pathAfter s (X ω))) =ᵐ[P] fun ω ↦ G (Z ω, F (X ω s, W ω)) :=
    hXF.mono fun ω hω ↦ by simp only [hω]
  have hG' : StronglyMeasurable fun p : (α × (ι → ℝ)) × C(ℝ≥0, J → ℝ) ↦
      G (p.1.1, F (p.1.2, p.2)) := hG.comp_measurable (by fun_prop)
  refine (condExp_congr_ae h1).trans ((condExp_comp_prodMk_of_indep (ℱ.le s)
    (X := fun ω ↦ (Z ω, X ω s)) (hZ.prodMk (hX.measurable_apply s)) hW.aemeasurable hi hG'
      (hGi.congr h1)).trans (ae_of_all _ fun ω ↦ ?_))
  have hFx : Measurable fun w ↦ F (X ω s, w) := hF.comp measurable_prodMk_left
  have hGz : StronglyMeasurable fun w ↦ G (Z ω, w) := hG.comp_measurable measurable_prodMk_left
  dsimp only
  rw [← hκ, integral_map hFx.aemeasurable hGz.aestronglyMeasurable]

/-- **The Markov property for paths.** Given `ℱ s`, the path of a solution after `s` has the law of
the solution from `X s`, for the coefficients moved by `s`. The filtration is any filtration on
which `B` is a Brownian family; no null sets are needed. -/
theorem SolvesSDE.condExp_pathAfter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hc : IsLipschitzCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : SolvesSDE hB b σ X) (s : ℝ≥0) {G : C(ℝ≥0, ι → ℝ) → E} (hG : StronglyMeasurable G)
    (hGi : Integrable (fun ω ↦ G (pathAfter s (X ω))) P) :
    P[fun ω ↦ G (pathAfter s (X ω)) | ℱ s]
      =ᵐ[P] fun ω ↦ ∫ w, G w ∂(solutionKernel (hc.shift s) (X ω s)) :=
  hX.condExp_prodMk_pathAfter hc hBc s (Z := fun _ ↦ ()) measurable_const
    (G := fun p ↦ G p.2) (hG.comp_measurable measurable_snd) hGi

/-- The law of the path of a solution after `s`, conditional on its value at `s`. -/
theorem SolvesSDE.hasCondDistrib_pathAfter (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) (s : ℝ≥0) :
    HasCondDistrib (fun ω ↦ pathAfter s (X ω)) (fun ω ↦ X ω s) (solutionKernel (hc.shift s)) P := by
  obtain ⟨F, W, hF, hW, hi, hXF, hκ⟩ := hX.exists_pathAfter_eq hc hBc s
  have hXs : Measurable fun ω ↦ X ω s := (hX.measurable_apply s).mono (ℱ.le s) le_rfl
  have hF' : Measurable fun p : (ι → ℝ) × C(ℝ≥0, J → ℝ) ↦ (p.1, F p) := measurable_fst.prodMk hF
  have hind : IndepFun (fun ω ↦ X ω s) W P := (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left hi.symm (hX.measurable_apply s).comap_le)
  refine ⟨(hXs.prodMk (hX.restart hBc s).measurable).aemeasurable, ?_⟩
  rw [Measure.map_congr (g := (fun p ↦ (p.1, F p)) ∘ fun ω ↦ (X ω s, W ω))
      (hXF.mono fun ω hω ↦ by simp [hω]), ← Measure.map_map hF' (hXs.prodMk hW),
    hind.map_prod_eq_prod_map_map hXs.aemeasurable hW.aemeasurable]
  ext S hS
  rw [Measure.map_apply hF' hS, Measure.prod_apply (hF' hS), Measure.compProd_apply hS]
  refine lintegral_congr fun x ↦ ?_
  have hFx : Measurable fun w ↦ F (x, w) := hF.comp measurable_prodMk_left
  rw [← hκ, Measure.map_apply hFx (measurable_prodMk_left hS)]
  rfl

/-! ### The transition law -/

/-- The law at the time `t` of the solution that is at `x` at the time `s`, as a kernel in `x`. It
is meant for `s ≤ t`; for `t < s` it is the point mass at `x` (`transitionKernel_of_le`). -/
def transitionKernel (hc : IsLipschitzCoeff b σ) (s t : ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) :=
  (solutionKernel (hc.shift s)).map fun w ↦ w (t - s)

instance (hc : IsLipschitzCoeff b σ) (s t : ℝ≥0) : IsMarkovKernel (transitionKernel hc s t) :=
  Kernel.IsMarkovKernel.map _ (ContinuousMap.measurable_eval _)

/-- **The meaning of the transition law.** Let `Y` solve the equation with the coefficients moved by
`s`, on any space and for any filtration, from the point `x`. Then `transitionKernel hc s t x` is
the law of `Y (t - s)`: the solution is started at `x` and run for `t - s`. Coefficients that do not
depend on time are not changed by the move. -/
theorem SolvesSDE.map_eq_transitionKernel (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {s : ℝ≥0} {Y : Ω → C(ℝ≥0, ι → ℝ)}
    (hY : SolvesSDE hB (fun t ↦ b (s + t)) (fun t ↦ σ (s + t)) Y) {x : ι → ℝ}
    (hx : ∀ᵐ ω ∂P, Y ω 0 = x) (t : ℝ≥0) :
    P.map (fun ω ↦ Y ω (t - s)) = transitionKernel hc s t x := by
  have he := ContinuousMap.measurable_eval (X := ℝ≥0) (Y := ι → ℝ) (t - s)
  rw [transitionKernel, Kernel.map_apply _ he, ← hY.map_eq_solutionKernel (hc.shift s) hBc hx,
    Measure.map_map he hY.measurable]
  rfl

/-- For `t ≤ s` the transition law is the point mass. -/
theorem transitionKernel_of_le (hc : IsLipschitzCoeff b σ) {s t : ℝ≥0} (hts : t ≤ s) (x : ι → ℝ) :
    transitionKernel hc s t x = Measure.dirac x := by
  rw [transitionKernel, Kernel.map_apply _ (ContinuousMap.measurable_eval _),
    tsub_eq_zero_of_le hts, map_eval_zero_solutionKernel]

/-- **Coefficients that do not depend on time.** The transition law from `s` to `t` is the one from
`0` to `t - s`: the solution is started at `x` at time zero and run for `t - s`. -/
theorem transitionKernel_eq_of_const (hc : IsLipschitzCoeff b σ) (hb : ∀ t, b t = b 0)
    (hσ : ∀ t, σ t = σ 0) (s t : ℝ≥0) :
    transitionKernel hc s t = transitionKernel hc 0 (t - s) := by
  have h1 (r : ℝ≥0) : (fun t ↦ b (r + t)) = b := funext fun t ↦ (hb _).trans (hb t).symm
  have h2 (r : ℝ≥0) : (fun t ↦ σ (r + t)) = σ := funext fun t ↦ (hσ _).trans (hσ t).symm
  simp only [transitionKernel, h1, h2, tsub_zero]

/-- **The Markov property at one time.** For `s ≤ t` the conditional law of `X t` given `ℱ s` is the
transition law from `X s`: for `f` strongly measurable with `f (X t)` integrable,
`𝔼[f (X t) | ℱ s] = ∫ f d(transitionKernel hc s t (X s))`. -/
theorem SolvesSDE.condExp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hc : IsLipschitzCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : SolvesSDE hB b σ X) {s t : ℝ≥0} (hst : s ≤ t) {f : (ι → ℝ) → E}
    (hf : StronglyMeasurable f) (hfi : Integrable (fun ω ↦ f (X ω t)) P) :
    P[fun ω ↦ f (X ω t) | ℱ s] =ᵐ[P] fun ω ↦ ∫ z, f z ∂(transitionKernel hc s t (X ω s)) := by
  have he := ContinuousMap.measurable_eval (X := ℝ≥0) (Y := ι → ℝ) (t - s)
  have h := hX.condExp_pathAfter hc hBc s (hf.comp_measurable he)
  simp only [Function.comp_apply, pathAfter_apply, add_tsub_cancel_of_le hst] at h
  refine (h hfi).trans (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [transitionKernel, Kernel.map_apply _ he, integral_map he.aemeasurable hf.aestronglyMeasurable]

/-- For `s ≤ t` the conditional law of `X t` given `X s` is the transition law. -/
theorem SolvesSDE.hasCondDistrib (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) {s t : ℝ≥0}
    (hst : s ≤ t) :
    HasCondDistrib (fun ω ↦ X ω t) (fun ω ↦ X ω s) (transitionKernel hc s t) P := by
  have h := (hX.hasCondDistrib_pathAfter hc hBc s).comp_left
    (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := ι → ℝ) (t - s))
  simp only [Function.comp_def, pathAfter_apply, add_tsub_cancel_of_le hst] at h
  exact h

/-- **A solution is a Markov process** for the filtration it is adapted to. -/
theorem SolvesSDE.isMarkovProcess (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) :
    IsMarkovProcess (fun t ω ↦ X ω t) ℱ P := by
  intro s t hst f hf ⟨C, hC⟩
  have hXs : MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance ≤ ℱ s :=
    (hX.measurable_apply s).comap_le
  have h1 := hX.condExp_eq hc hBc hst hf.stronglyMeasurable (.of_bound
    (hf.comp ((hX.measurable_apply t).mono (ℱ.le t) le_rfl)).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC _))
  have h2 : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance]
      fun ω ↦ ∫ z, f z ∂(transitionKernel hc s t (X ω s)) :=
    hf.stronglyMeasurable.integral_kernel.comp_measurable (comap_measurable _)
  refine h1.trans (((condExp_condExp_of_le hXs (ℱ.le s)).symm.trans
    ((condExp_congr_ae h1).trans ?_)).symm)
  rw [condExp_of_stronglyMeasurable (hXs.trans (ℱ.le s)) h2 (integrable_condExp.congr h1)]

end Space

/-- **The Chapman–Kolmogorov equation.** -/
theorem transitionKernel_comp (hc : IsLipschitzCoeff b σ) {r s t : ℝ≥0} (hrs : r ≤ s)
    (hst : s ≤ t) :
    transitionKernel hc s t ∘ₖ transitionKernel hc r s = transitionKernel hc r t := by
  ext1 x
  obtain ⟨Ω, _, P, _, ℱ, B, hB, Y, hBc, hY⟩ := (hc.shift r).exists_solvesSDE_from
  obtain ⟨hX, hx⟩ := hY x
  have hlaw := hX.map_eq_transitionKernel hc hBc hx
  have hshift : transitionKernel (hc.shift r) (s - r) (t - r) = transitionKernel hc s t := by
    have h1 (u : ℝ≥0) : r + (s - r + u) = s + u := by rw [← add_assoc, add_tsub_cancel_of_le hrs]
    simp only [transitionKernel, h1, tsub_tsub_tsub_cancel_right hrs]
  have h := (hX.hasCondDistrib (hc.shift r) hBc (tsub_le_tsub_right hst r)).map_eq
  have hm (u : ℝ≥0) : Measurable fun ω ↦ Y x ω u :=
    (ContinuousMap.measurable_eval u).comp hX.measurable
  rw [hshift, hlaw] at h
  rw [Kernel.comp_apply, ← hlaw t, ← Measure.snd_compProd, ← h,
    Measure.snd_map_prodMk₀ (hm _).aemeasurable (hm _).aemeasurable]

/-! ### Dependence on the start -/

/-- **The Feller property on path space.** The law of the solution depends continuously on its
start, for weak convergence: the mean of a bounded continuous functional of the path is a continuous
function of the start. -/
theorem continuous_integral_solutionKernel (hc : IsLipschitzCoeff b σ)
    (G : C(ℝ≥0, ι → ℝ) →ᵇ ℝ) : Continuous fun x ↦ ∫ w, G w ∂(solutionKernel hc x) := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, Y, hBc, hY⟩ := hc.exists_solvesSDE_from
  refine continuous_iff_seqContinuous.2 fun x x₀ hx ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have h1 : Tendsto (fun n ↦ ‖x (ns n) - x₀‖ₑ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ x (ns n) - x₀) atTop (𝓝 0) := by
      simpa using (hx.comp hns).sub_const x₀
    simpa using h2.eNorm
  obtain ⟨ms, -, hms⟩ := extraction_forall_of_eventually' (P := fun n m ↦
    ‖x (ns m) - x₀‖ₑ ≤ 2⁻¹ ^ n) fun n ↦ eventually_atTop.1
      (h1.eventually_le_const (ENNReal.pow_pos (by norm_num) n))
  refine ⟨ms, ?_⟩
  have h2 := SolvesSDE.ae_tendsto hc hBc (fun n ↦ (hY (x (ns (ms n)))).1) (hY x₀).1 fun n ↦ by
    filter_upwards [(hY (x (ns (ms n)))).2, (hY x₀).2] with ω h4 h5
    rw [h4, h5]
    exact hms n
  have hG : Measurable G := G.continuous.measurable
  simp only [← (hY _).1.map_eq_solutionKernel hc hBc (hY _).2, Function.comp_apply,
    integral_map (hY _).1.measurable.aemeasurable hG.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖G‖)
    (fun n ↦ (hG.comp (hY _).1.measurable).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ G.norm_coe_le_norm _)
    (h2.mono fun ω hω ↦ (G.continuous.tendsto _).comp hω)

/-- **The Feller property.** For a bounded continuous function `f` of the state, the mean of `f` at
the time `t` is a continuous function of the state at the time `s`. -/
theorem continuous_integral_transitionKernel (hc : IsLipschitzCoeff b σ) (s t : ℝ≥0)
    (f : (ι → ℝ) →ᵇ ℝ) : Continuous fun x ↦ ∫ z, f z ∂(transitionKernel hc s t x) := by
  have he := ContinuousMap.measurable_eval (X := ℝ≥0) (Y := ι → ℝ) (t - s)
  simp only [transitionKernel, Kernel.map_apply _ he,
    integral_map he.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact continuous_integral_solutionKernel (hc.shift s)
    (f.compContinuous ⟨fun w ↦ w (t - s), ContinuousEvalConst.continuous_eval_const _⟩)

/-! ### The scalar strong solution -/

/-- **The strong solution of the scalar equation is Markov.** Let `X` be the strong solution on
`[0, T]` of `dX = b(X) dt + σ(X) dW` with Lipschitz `b` and `σ` (`IsLipschitzSDESolution`). For
`s ≤ t ≤ T` the conditional law of `X t` given the past of `W` up to `s` is the law of the solution
started at `X s` and run for `t - s`. The state space of the kernel is `Unit → ℝ`. -/
theorem IsLipschitzSDESolution.condExp_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {b σ : ℝ → ℝ} {Lb Lσ T : ℝ≥0} {x₀ : ℝ}
    {X : ℝ≥0 → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    {H : Lp ℝ 2 (trimMeasureT (μ := P) T (natFiltration hWm))}
    (hX : IsLipschitzSDESolution T hWm b σ x₀ X H) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {f : ℝ → E} (hf : StronglyMeasurable f) (hfi : Integrable (fun ω ↦ f (X t ω)) P) :
    P[fun ω ↦ f (X t ω) | natFiltration hWm s] =ᵐ[P] fun ω ↦
      ∫ z, f (z ()) ∂(transitionKernel (isLipschitzCoeff_scalar hb hσ) s t fun _ ↦ X s ω) := by
  obtain ⟨Z, hZ, -, hZX⟩ := hX.exists_solvesSDE hW hWm hWc hb hσ
  have hc := isLipschitzCoeff_scalar hb hσ
  have hf' : StronglyMeasurable fun z : Unit → ℝ ↦ f (z ()) :=
    hf.comp_measurable (measurable_pi_apply ())
  have h1 : (fun ω ↦ f (Z ω t ())) =ᵐ[P] fun ω ↦ f (X t ω) :=
    hZX.mono fun ω hω ↦ congrArg f (hω t htT)
  have h3 : P[fun ω ↦ f (X t ω) | nullAugmentation (natFiltration hWm) P s] =ᵐ[P] fun ω ↦
      ∫ z, f (z ()) ∂(transitionKernel hc s t fun _ ↦ X s ω) := by
    refine (condExp_congr_ae h1.symm).trans
      ((hZ.condExp_eq hc (fun _ ↦ hWc) hst hf' (hfi.congr h1.symm)).trans ?_)
    filter_upwards [hZX] with ω hω
    rw [show Z ω s = fun _ ↦ X s ω from funext fun _ ↦ hω s (hst.trans htT)]
  have hm : StronglyMeasurable[natFiltration hWm s] fun ω ↦
      ∫ z, f (z ()) ∂(transitionKernel hc s t fun _ ↦ X s ω) :=
    (hf'.integral_kernel (κ := transitionKernel hc s t)).comp_measurable
      (@Measurable.of_eval _ _ _ (_) _ _ fun _ ↦ (hX.predictable.stronglyAdapted s).measurable)
  have h5 : natFiltration hWm s ≤ nullAugmentation (natFiltration hWm) P s := le_sup_left
  refine (condExp_condExp_of_le h5 (Filtration.le _ s)).symm.trans
    ((condExp_congr_ae h3).trans ?_)
  rw [condExp_of_stronglyMeasurable (Filtration.le _ s) hm (integrable_condExp.congr h3)]

end MathFinLib.FilteredIto
