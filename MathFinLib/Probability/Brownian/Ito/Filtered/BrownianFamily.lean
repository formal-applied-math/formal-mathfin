/-
Copyright (c) 2026 Anoop R. Menon, Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Granville Gu, Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.FilteredBrownian
public import MathFinLib.Probability.Brownian.BrownianStrongMarkov
public import MathFinLib.Probability.Martingales.CompletedFiltration
public import BrownianMotion.Auxiliary.Filtration
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Brownian families on one filtration

A family `B : J → ℝ≥0 → Ω → ℝ` of Brownian motions on one filtration `ℱ`: each member is a
Brownian motion adapted to `ℱ`, the whole paths of the members are independent, and for every
time `s` the vector of all increments after `s` is independent of `ℱ s`. The last field is
the joint form of the Markov property of a multi-dimensional Brownian motion: a filtration
that reveals the joint future of the members is excluded even when each member's future is
still independent of the past.

The pair of independent drivers of the filtered Itô stack is the family on `Fin 2`, `![B, Z]`;
the section "Two members" gives it the accessors (`left`, `right`, `swap`, ...) its users read.

## Main definitions

* `IsBrownianFamily`

## Main results

* `IsBrownianFamily.indepFun_future`
* `IsBrownianFamily.filtered`
* `IsBrownianFamily.singleton`
* `IsBrownianFamily.nullAugmentation`: the `μ`-null sets may be added to the filtration.
* `IsBrownianFamily.sup_const`
* `IsBrownianFamily.shift`: the increments after a time `r`.
* `IsBrownianFamily.comp`
* `IsBrownianFamily.hasLaw_sum`: the law of a linear combination of the members at one time.
* `IsBrownianFamily.indepFun_paths`
* `IsBrownianFamily.continuous_pair`
* `isBrownianFamily_natFiltration`: a Brownian motion is a family with one member on its natural
  filtration.

## Source

The structure is Anoop R. Menon's `BrownianFiltration` (MindFormal, commit `f21542b`, file
`MindFormal/Tools/BrownianFiltration.lean`, Apache-2.0). Changes in this port: the members are
`IsPreBrownianReal` laws (continuity of paths is a separate hypothesis of the Itô formula, as in
the filtered stack); the independence of the future is stated for the vector of increments
indexed by `J → ℝ≥0`; the restriction to a subfamily, the filtered Brownian motion of each
member and the `Fin 2` accessors are new, and replace Granville Gu's `IndependentPair`, which
this structure generalises (its fields are the case `J = Fin 2`).

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, independent increments, filtration, MSC 60J65
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonNoise
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω J K : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Brownian motions `B j` on one filtration `ℱ`: each is a Brownian motion under `μ` adapted
to `ℱ`; their whole paths are independent; and for every time `s` the vector of all increments
after `s` is independent of `ℱ s`. -/
structure IsBrownianFamily (B : J → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) :
    Prop where
  law : ∀ j, IsPreBrownianReal (B j) μ
  adapted : ∀ j, StronglyAdapted ℱ (B j)
  paths_independent : iIndepFun (fun j ω t ↦ B j t ω) μ
  future_independent : ∀ s : ℝ≥0, Indep (ℱ s)
    (MeasurableSpace.comap (fun ω j u ↦ B j (s + u) ω - B j s ω) inferInstance) μ

namespace IsBrownianFamily

/-- What is known at `s` is independent of the vector of all increments after `s`. -/
theorem indepFun_future (h : IsBrownianFamily B ℱ μ) {s : ℝ≥0} {f : Ω → ℝ}
    (hf : Measurable[ℱ s] f) :
    IndepFun f (fun ω j u ↦ B j (s + u) ω - B j s ω) μ := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (h.future_independent s) hf.comap_le

/-- Every member of a Brownian family is a Brownian motion of the filtration. -/
theorem filtered (h : IsBrownianFamily B ℱ μ) (j : J) : IsFilteredPreBrownian (B j) ℱ μ :=
  isFilteredPreBrownian_of_indep_shift (h.law j).toIsPreBrownianReal (h.adapted j) fun _ _ hf ↦
    (h.indepFun_future hf).comp measurable_id (measurable_pi_apply j)

/-- A Brownian motion relative to `ℱ` is a one-member Brownian family on `ℱ`. -/
theorem singleton {W : ℝ≥0 → Ω → ℝ} (h : IsFilteredPreBrownian W ℱ μ) :
    IsBrownianFamily (fun _ : Unit ↦ W) ℱ μ where
  law _ := h.toIsPreBrownianReal
  adapted _ := h.stronglyAdapted
  paths_independent := by
    have : IsProbabilityMeasure μ := h.isGaussianProcess.isProbabilityMeasure
    exact iIndepFun.of_subsingleton
  future_independent s := by
    refine indep_of_indep_of_le_right (h.indep_randomShift s).symm ?_
    let constPath : (ℝ≥0 → ℝ) → Unit → ℝ≥0 → ℝ := fun f _ ↦ f
    have hm : Measurable constPath := measurable_pi_iff.mpr fun _ ↦ measurable_id
    change MeasurableSpace.comap (constPath ∘ MathFinLib.randomShift W (fun _ ↦ s))
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le

/-- Adjoining information independent of the entire original filtration at time zero
preserves the Brownian family. -/
theorem sup_const [IsProbabilityMeasure μ] (h : IsBrownianFamily B ℱ μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ) (hIndep : Indep m₀ (⨆ t, ℱ t) μ) :
    IsBrownianFamily B (ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀) μ where
  law := h.law
  adapted j t := (h.adapted j t).mono (show ℱ t ≤ ℱ t ⊔ m₀ from le_sup_left)
  paths_independent := h.paths_independent
  future_independent s := by
    let restart : Ω → J → ℝ≥0 → ℝ := fun ω j u ↦ B j (s + u) ω - B j s ω
    have hm (j : J) (t : ℝ≥0) : Measurable[⨆ t, ℱ t] (B j t) :=
      (h.adapted j t).measurable.mono (le_iSup (fun t ↦ ℱ t) t) le_rfl
    have hRestart : Measurable[⨆ t, ℱ t] restart := by
      let : MeasurableSpace Ω := ⨆ t, ℱ t
      exact Measurable.of_eval fun j ↦ Measurable.of_eval fun u ↦ (hm j (s + u)).sub (hm j s)
    exact MathFinLib.indep_sup_of_indep_sup (ℱ.le s) hm₀
      ((hRestart.mono (iSup_le ℱ.le) le_rfl).comap_le) (h.future_independent s)
      (indep_of_indep_of_le_right hIndep (sup_le (le_iSup (fun t ↦ ℱ t) s) hRestart.comap_le))

/-- A Brownian family stays a Brownian family when the `μ`-null sets are added to its
filtration. The completed filtration has the `μ`-null sets at time zero, and coefficients adapted
to `ℱ` remain adapted to it. -/
theorem nullAugmentation [IsProbabilityMeasure μ] (hB : IsBrownianFamily B ℱ μ) :
    IsBrownianFamily B (MathFinLib.ItoLocalMartingale.nullAugmentation ℱ μ) μ := by
  refine hB.sup_const MathFinLib.ItoLocalMartingale.nullsAlg_le ?_
  have h := MathFinLib.indep_sup_nullsAlg (μ := μ) (indep_bot_right (⨆ t, ℱ t))
  rw [bot_sup_eq] at h
  exact h.symm

/-- **Restart.** The increments of a Brownian family after `r` are a Brownian family on the
filtration `t ↦ ℱ (r + t)`. -/
theorem shift (h : IsBrownianFamily B ℱ μ) (r : ℝ≥0) :
    IsBrownianFamily (fun j t ω ↦ B j (r + t) ω - B j r ω)
      (ℱ.indexComap (f := (r + ·)) add_right_mono) μ where
  law j := (h.law j).shift r
  adapted j t := (h.adapted j (r + t)).sub ((h.adapted j r).mono (ℱ.mono le_self_add))
  paths_independent := h.paths_independent.comp (fun _ (w : ℝ≥0 → ℝ) t ↦ w (r + t) - w r)
    fun _ ↦ by fun_prop
  future_independent s := by
    have he : (fun ω j u ↦ B j (r + (s + u)) ω - B j r ω - (B j (r + s) ω - B j r ω))
        = fun ω j u ↦ B j (r + s + u) ω - B j (r + s) ω := by
      simp only [sub_sub_sub_cancel_right, add_assoc]
    rw [he]
    exact h.future_independent (r + s)

omit [MeasurableSpace Ω] in
/-- The increments after `r` have continuous paths. -/
theorem continuous_shift (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (r : ℝ≥0) (j : J) (ω : Ω) :
    Continuous fun t ↦ B j (r + t) ω - B j r ω :=
  ((hBc j ω).comp (continuous_const_add r)).sub continuous_const

/-- Two distinct members have independent paths. -/
theorem indepFun_paths (h : IsBrownianFamily B ℱ μ) {j k : J} (hjk : j ≠ k) :
    IndepFun (fun ω t ↦ B j t ω) (fun ω t ↦ B k t ω) μ :=
  h.paths_independent.indepFun hjk

/-- A subfamily of a Brownian family, along an injective reindexing, is a Brownian family. -/
theorem comp (h : IsBrownianFamily B ℱ μ) {e : K → J} (he : Function.Injective e) :
    IsBrownianFamily (fun k ↦ B (e k)) ℱ μ where
  law k := h.law (e k)
  adapted k := h.adapted (e k)
  paths_independent := h.paths_independent.precomp he
  future_independent s := by
    refine indep_of_indep_of_le_right (h.future_independent s) ?_
    rw [show (fun ω k u ↦ B (e k) (s + u) ω - B (e k) s ω) =
        (fun (x : J → ℝ≥0 → ℝ) k ↦ x (e k)) ∘ (fun ω j u ↦ B j (s + u) ω - B j s ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k)).comap_le

/-- Two distinct members form a Brownian family on `Fin 2`. -/
theorem pair (h : IsBrownianFamily B ℱ μ) {j k : J} (hjk : j ≠ k) :
    IsBrownianFamily ![B j, B k] ℱ μ := by
  have he : Function.Injective ![j, k] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [hjk, hjk.symm] at hab
  have hfun : (fun i ↦ B (![j, k] i)) = ![B j, B k] := by
    funext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact h.comp he

theorem memLp (h : IsBrownianFamily B ℱ μ) (j : J) (t : ℝ≥0) : MemLp (B j t) 2 μ :=
  ((h.law j).hasLaw_eval t).memLp (memLp_id_gaussianReal 2)

/-- The combination `∑ j, a j * B j t` is `N(0, (∑ j, a j ^ 2) t)`. -/
theorem hasLaw_sum [Fintype J] (h : IsBrownianFamily B ℱ μ) (a : J → ℝ) (t : ℝ≥0) :
    HasLaw (fun ω ↦ ∑ j, a j * B j t ω) (gaussianReal 0 ((∑ j, a j ^ 2) * t).toNNReal) μ := by
  have hind : iIndepFun (fun j ω ↦ a j * B j t ω) μ :=
    h.paths_independent.comp (fun j x ↦ a j * x t) fun j ↦ by fun_prop
  have hg := hind.hasGaussianLaw_fun_sum fun j ↦
    ((h.law j).isGaussianProcess.hasGaussianLaw_eval t).fun_smul (a j)
  simp only [smul_eq_mul] at hg
  have hL (j : J) : MemLp (fun ω ↦ a j * B j t ω) 2 μ := (h.memLp j t).const_mul (a j)
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hmean : ∫ ω, ∑ j, a j * B j t ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ (hL j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (h.law j).integral_eval, mul_zero]
  have hvar : Var[fun ω ↦ ∑ j, a j * B j t ω; μ] = (∑ j, a j ^ 2) * t := by
    have hv := IndepFun.variance_sum (s := Finset.univ) (fun j _ ↦ hL j)
      fun j _ k _ hjk ↦ hind.indepFun hjk
    rw [show (∑ j, fun ω ↦ a j * B j t ω) = fun ω ↦ ∑ j, a j * B j t ω from
      funext fun ω ↦ Finset.sum_apply _ _ _] at hv
    rw [hv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [variance_const_mul, ((h.law j).hasLaw_eval t).variance_eq, variance_id_gaussianReal]
  exact ⟨hg.aemeasurable, by rw [hg.map_eq_gaussianReal, hmean, hvar]⟩

/-! ### Two members -/

section Pair

variable {B Z : ℝ≥0 → Ω → ℝ}

theorem left_law (h : IsBrownianFamily ![B, Z] ℱ μ) : IsPreBrownianReal B μ := h.law 0

theorem right_law (h : IsBrownianFamily ![B, Z] ℱ μ) : IsPreBrownianReal Z μ := h.law 1

theorem left_adapted (h : IsBrownianFamily ![B, Z] ℱ μ) : StronglyAdapted ℱ B := h.adapted 0

theorem right_adapted (h : IsBrownianFamily ![B, Z] ℱ μ) : StronglyAdapted ℱ Z := h.adapted 1

/-- The first member of a pair is a Brownian motion of the filtration. -/
theorem left (h : IsBrownianFamily ![B, Z] ℱ μ) : IsFilteredPreBrownian B ℱ μ := h.filtered 0

/-- The second member of a pair is a Brownian motion of the filtration. -/
theorem right (h : IsBrownianFamily ![B, Z] ℱ μ) : IsFilteredPreBrownian Z ℱ μ := h.filtered 1

/-- The two members of a pair have independent paths. -/
theorem paths_independent_pair (h : IsBrownianFamily ![B, Z] ℱ μ) :
    IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ Z t ω) μ :=
  h.indepFun_paths (show (0 : Fin 2) ≠ 1 by decide)

/-- What is known at `s` is independent of the joint future increments of the two members. -/
theorem joint_future_independent (h : IsBrownianFamily ![B, Z] ℱ μ) {s : ℝ≥0} {f : Ω → ℝ}
    (hf : Measurable[ℱ s] f) :
    IndepFun f (fun ω ↦ (fun u ↦ B (s + u) ω - B s ω, fun u ↦ Z (s + u) ω - Z s ω)) μ :=
  (h.indepFun_future hf).comp measurable_id
    ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2)))

/-- Continuity of the paths of the two members, as continuity of the paths of the pair. -/
theorem continuous_pair (hBc : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω)
    (hZc : ∀ ω, Continuous fun u : ℝ≥0 ↦ Z u ω) (j : Fin 2) (ω : Ω) :
    Continuous fun u : ℝ≥0 ↦ (![B, Z] j) u ω := by
  fin_cases j
  exacts [hBc ω, hZc ω]

/-- The pair with its members exchanged. -/
theorem swap (h : IsBrownianFamily ![B, Z] ℱ μ) : IsBrownianFamily ![Z, B] ℱ μ := by
  have hfun : (fun i ↦ ![B, Z] (![1, 0] i)) = ![Z, B] := by
    funext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact h.comp (by decide : Function.Injective (![1, 0] : Fin 2 → Fin 2))

end Pair

end IsBrownianFamily

/-- **A Brownian motion is a Brownian family with one member** on its natural filtration: the
future increments are independent of the natural σ-algebra (`shift_indep_natural`). -/
theorem isBrownianFamily_natFiltration [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) :
    IsBrownianFamily (fun _ : Unit ↦ B) (ItoIntegralL2.natFiltration hBmeas) μ where
  law _ := hB
  adapted _ := ItoIntegralL2.stronglyAdapted_natFiltration hBmeas
  paths_independent := iIndepFun.of_subsingleton
  future_independent s := by
    refine indep_of_indep_of_le_right (shift_indep_natural hB hBmeas s).symm ?_
    have hg : Measurable (fun (f : ℝ≥0 → ℝ) (_ : Unit) ↦ f) :=
      measurable_pi_iff.2 fun _ ↦ measurable_id
    exact le_of_eq_of_le (MeasurableSpace.comap_comp (f := fun (f : ℝ≥0 → ℝ) (_ : Unit) ↦ f)
      (g := fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω)).symm (MeasurableSpace.comap_mono hg.comap_le)

end MathFinLib.FilteredIto.CommonNoise
