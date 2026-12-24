/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.Skorokhod
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableModification

/-!
# Reflected processes: the Skorokhod map on adapted processes

The Skorokhod map `Γ y = y + sup_{s ≤ t} (−y s)⁺` of `Skorokhod` acts on paths indexed by a compact
real interval. A reflected stochastic process lives on `ℝ≥0 × Ω` and has to be adapted. This file
moves the map to that setting in two steps.

* `runMax y t` is the same running maximum, taken over the countable grid `{j / (n + 1)}` only, so
  that it is a countable supremum and hence `ℱ t`-measurable when `y` is adapted. On a path that is
  continuous on `[0, T]` it equals the regulator of `Skorokhod` (`runMax_eq_regulator`), by
  approximating each time by grid points from below.
* `reflectedProc Y t ω = Y t ω + runMax (Y · ω) t` is adapted when `Y` is, and has continuous paths
  where `Y` does.

## Main definitions

* `MathFinLib.ReflectedProcess.runMax`: the adapted running negative-part maximum.
* `MathFinLib.ReflectedProcess.pathOf`: a path continuous on `[0, T]` as a continuous map on
  `HorizonTime T`.
* `MathFinLib.ReflectedProcess.reflectedProc`: `Y + runMax Y`.

## Main results

* `MathFinLib.ReflectedProcess.runMax_eq_regulator`: on a path continuous on `[0, T]`, `runMax`
  is the regulator of the Skorokhod problem.
* `MathFinLib.ReflectedProcess.stronglyAdapted_runMax`,
  `MathFinLib.ReflectedProcess.stronglyAdapted_reflectedProc`: adaptedness of `runMax` and of
  `reflectedProc Y`.
* `MathFinLib.ReflectedProcess.reflectedProc_error`: the Skorokhod map is `2`-Lipschitz in the
  running supremum norm, at the level of `reflectedProc`.
* `MathFinLib.ReflectedProcess.isRegulatorOn_runMax`,
  `MathFinLib.ReflectedProcess.IsRegulatorOn.eq_runMax`: `runMax` solves the Skorokhod problem on
  `[0, T]`, and nothing else does.

## References

* [A. V. Skorokhod, *Stochastic equations for diffusion processes in a bounded
  region*][Skorokhod1961]
* [P.-L. Lions, A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][LionsSznitman1984]

## Tags

Skorokhod map, reflected process, running maximum, adapted process, MSC 60J65, MSC 60H10
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set MathFinLib.Skorokhod MathFinLib.FilteredIto
open scoped NNReal ENNReal

namespace MathFinLib.ReflectedProcess

/-- The `p`-th time of the dyadic-like grid `{j / (n + 1)}`, for `p = (n, j)`. -/
def gridTime (p : ℕ × ℕ) : ℝ≥0 := (p.2 : ℝ≥0) / ((p.1 : ℝ≥0) + 1)

/-- The running negative-part maximum `sup_{s ≤ t} (−y s)⁺`, taken over the countable grid. A
countable supremum, so measurable when `y` is adapted; on a continuous path it is the regulator
(`runMax_eq_regulator`). -/
def runMax (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ⨆ p : ℕ × ℕ, if gridTime p ≤ t then max (-y (gridTime p)) 0 else 0

/-- A path continuous on `[0, T]`, as a continuous map on the compact interval `HorizonTime T`. -/
def pathOf (y : ℝ≥0 → ℝ) (T : ℝ≥0) (hy : ContinuousOn y (Icc 0 T)) :
    C(HorizonTime (T : ℝ), ℝ) :=
  ⟨fun s ↦ y s.1.toNNReal, hy.comp_continuous (continuous_real_toNNReal.comp continuous_subtype_val)
    fun s ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr s.2.2⟩⟩

theorem pathOf_apply {y : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T)) {x : ℝ≥0}
    (hx : x ≤ T) :
    pathOf y T hy ⟨x, x.coe_nonneg, by exact_mod_cast hx⟩ = y x := by
  simp [pathOf]

/-- **The adapted running maximum is the regulator.** On a path continuous on `[0, T]`, the grid
supremum `runMax y t` is the regulator of `Skorokhod` at `t ≤ T`. -/
theorem runMax_eq_regulator {y : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T)) {t : ℝ≥0}
    (ht : t ≤ T) :
    runMax y t = regulator (pathOf y T hy) ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩ := by
  set P := pathOf y T hy
  set τ : HorizonTime (T : ℝ) := ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩ with hτ
  have hterm : ∀ p : ℕ × ℕ,
      (if gridTime p ≤ t then max (-y (gridTime p)) 0 else 0) ≤ regulator P τ := by
    intro p
    split_ifs with h
    · have hT : gridTime p ≤ T := h.trans ht
      have := le_regulator P ⟨(gridTime p : ℝ), (gridTime p).coe_nonneg, by exact_mod_cast hT⟩ τ
        (by exact_mod_cast h)
      rwa [pathOf_apply hy hT] at this
    · exact (reflection_nonneg P τ).1
  have hbdd : BddAbove (range fun p : ℕ × ℕ ↦
      if gridTime p ≤ t then max (-y (gridTime p)) 0 else 0) :=
    ⟨regulator P τ, forall_mem_range.2 hterm⟩
  refine le_antisymm (ciSup_le hterm) ?_
  obtain ⟨s, hs, hreg⟩ := regulator_attained P τ
  rw [hreg]
  set x : ℝ≥0 := ⟨s.1, s.2.1⟩ with hx
  have hxt : x ≤ t := by exact_mod_cast hs
  have hxT : x ≤ T := hxt.trans ht
  have hs' : s = ⟨(x : ℝ), x.coe_nonneg, by exact_mod_cast hxT⟩ := rfl
  rw [hs', pathOf_apply hy hxT]
  have hlim : Tendsto (fun n : ℕ ↦ max (-y (gridPoint n x)) 0) atTop (𝓝 (max (-y x) 0)) := by
    have hmem : ∀ n, gridPoint n x ∈ Icc (0 : ℝ≥0) T := fun n ↦
      ⟨zero_le, (gridPoint_le n x).trans hxT⟩
    have hyt : Tendsto (fun n : ℕ ↦ y (gridPoint n x)) atTop (𝓝 (y x)) :=
      (hy x ⟨zero_le, hxT⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_gridPoint x, Eventually.of_forall hmem⟩)
    exact (hyt.neg.max tendsto_const_nhds)
  refine le_of_tendsto' hlim fun n ↦ ?_
  set m := ⌈x * ((n : ℝ≥0) + 1)⌉₊ - 1 with hm
  have hgt : gridTime (n, m) = gridPoint n x := rfl
  have hle : gridTime (n, m) ≤ t := hgt ▸ (gridPoint_le n x).trans hxt
  have := le_ciSup hbdd (n, m)
  rw [if_pos hle] at this
  exact this

theorem reflection_pathOf_apply {y : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T))
    {t : ℝ≥0} (ht : t ≤ T) :
    reflection (pathOf y T hy) ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩ = y t + runMax y t := by
  rw [runMax_eq_regulator hy ht, reflection, ContinuousMap.add_apply, pathOf_apply hy ht]
  rfl

/-- The reflected process `Y + runMax Y`: the Skorokhod map of every path. -/
def reflectedProc {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y t ω + runMax (fun s ↦ Y s ω) t

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The running maximum of an adapted process is adapted: it is a countable supremum of
`ℱ t`-measurable terms. -/
theorem stronglyAdapted_runMax {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ fun t ω ↦ runMax (fun s ↦ Y s ω) t := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine Measurable.stronglyMeasurable (Measurable.iSup fun p ↦ ?_)
  by_cases h : gridTime p ≤ t
  · simp only [h, if_true]
    exact ((hY (gridTime p)).measurable.mono (ℱ.mono h) le_rfl).neg.max measurable_const
  · simp only [h, if_false]
    exact measurable_const

/-- **The reflected process of an adapted process is adapted.** -/
theorem stronglyAdapted_reflectedProc {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (reflectedProc Y) := fun t ↦ (hY t).add (stronglyAdapted_runMax hY t)

/-- The reflected process has continuous paths wherever the input does. -/
theorem continuousOn_reflectedProc {y : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (fun t ↦ y t + runMax y t) (Icc 0 T) := by
  set P := pathOf y T hy
  have hc : Continuous fun t : ℝ≥0 ↦ reflection P
      (Set.projIcc (0 : ℝ) (T : ℝ) T.coe_nonneg (t : ℝ)) :=
    (reflection P).continuous.comp (continuous_projIcc.comp NNReal.continuous_coe)
  refine hc.continuousOn.congr fun t ht ↦ ?_
  have htT : t ≤ T := ht.2
  have hproj : Set.projIcc (0 : ℝ) (T : ℝ) T.coe_nonneg (t : ℝ)
      = ⟨t, t.coe_nonneg, by exact_mod_cast htT⟩ :=
    Set.projIcc_of_mem _ ⟨t.coe_nonneg, by exact_mod_cast htT⟩
  show y t + runMax y t = reflection P (Set.projIcc (0 : ℝ) (T : ℝ) T.coe_nonneg (t : ℝ))
  rw [hproj, reflection_pathOf_apply hy htT]

/-- The reflection of a continuous path is continuous. -/
theorem continuous_reflectedProc {y : ℝ≥0 → ℝ} (hy : Continuous y) :
    Continuous fun t ↦ y t + runMax y t :=
  continuous_iff_continuousAt.2 fun t ↦
    (continuousOn_reflectedProc (T := t + 1) hy.continuousOn).continuousAt
      (mem_of_superset (Iic_mem_nhds (lt_add_one t)) fun _ hs ↦ ⟨zero_le, hs⟩)

/-- The running maximum of a continuous path is continuous. -/
theorem continuous_runMax {y : ℝ≥0 → ℝ} (hy : Continuous y) : Continuous (runMax y) :=
  ((continuous_reflectedProc hy).sub hy).congr fun _ ↦ add_sub_cancel_left _ _

/-- **The Skorokhod map is `2`-Lipschitz in the running supremum norm.** If two paths continuous on
`[0, T]` stay within `δ` of each other up to `t`, their reflections at `t` are within `2δ`. -/
theorem reflectedProc_error {y y' : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T))
    (hy' : ContinuousOn y' (Icc 0 T)) {t : ℝ≥0} (ht : t ≤ T) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s ≤ t, |y s - y' s| ≤ δ) :
    |(y t + runMax y t) - (y' t + runMax y' t)| ≤ 2 * δ := by
  have := reflection_error (pathOf y T hy) (pathOf y' T hy')
    ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩ hδ fun s hs ↦ by
      have hxT : s.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr s.2.2
      have hxt : s.1.toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hs
      exact h _ hxt
  rwa [reflection_pathOf_apply hy ht, reflection_pathOf_apply hy' ht] at this

@[simp] theorem runMax_zero : runMax (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  funext t
  simp [runMax]

/-- The Skorokhod map in `ℝ≥0∞` form: the distance of two reflected paths at `t` is at most twice
the running supremum of the distance of the paths. -/
theorem reflectedProc_enorm_le {y y' : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T))
    (hy' : ContinuousOn y' (Icc 0 T)) {t : ℝ≥0} (ht : t ≤ T) :
    ‖(y t + runMax y t) - (y' t + runMax y' t)‖ₑ ≤ 2 * ⨆ s ≤ t, ‖y s - y' s‖ₑ := by
  set S := ⨆ s ≤ t, ‖y s - y' s‖ₑ with hS
  rcases eq_or_ne S ⊤ with h | h
  · rw [h, ENNReal.mul_top two_ne_zero]
    exact le_top
  · have hδ : ∀ s ≤ t, |y s - y' s| ≤ S.toReal := fun s hs ↦ by
      have h1 : ‖y s - y' s‖ₑ ≤ S := le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖y s - y' s‖ₑ) s hs
      have h2 := (ENNReal.ofReal_le_iff_le_toReal h).1 ((ofReal_norm _).le.trans h1)
      simpa using h2
    have h3 := reflectedProc_error hy hy' ht ENNReal.toReal_nonneg hδ
    rw [← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |(y t + runMax y t) - (y' t + runMax y' t)|
        ≤ ENNReal.ofReal (2 * S.toReal) := ENNReal.ofReal_le_ofReal h3
      _ = 2 * S := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal h,
          ENNReal.ofReal_ofNat]

/-- **The Skorokhod problem at the zero floor on `[0, T]`**, for paths indexed by `ℝ≥0`: `k` is a
regulator of `y` if it starts at `0`, is continuous and nondecreasing, keeps `y + k` nonnegative,
and is constant on every interval where `y + k` is positive. -/
structure IsRegulatorOn (T : ℝ≥0) (y k : ℝ≥0 → ℝ) : Prop where
  /-- The regulator starts at zero. -/
  initial : k 0 = 0
  /-- The regulator is continuous. -/
  continuousOn : ContinuousOn k (Icc 0 T)
  /-- The regulator is nondecreasing. -/
  monotoneOn : MonotoneOn k (Icc 0 T)
  /-- The corrected path stays nonnegative. -/
  nonneg : ∀ t ≤ T, 0 ≤ y t + k t
  /-- The regulator is flat on any interval where the corrected path is positive. -/
  flat : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → (∀ t ∈ Icc a b, 0 < y t + k t) → k a = k b

/-- The Skorokhod problem on `[0, T]` only sees the path on `[0, T]`. -/
theorem IsRegulatorOn.congr_left {T : ℝ≥0} {y y' k : ℝ≥0 → ℝ} (hk : IsRegulatorOn T y k)
    (h : ∀ t ≤ T, y t = y' t) : IsRegulatorOn T y' k where
  initial := hk.initial
  continuousOn := hk.continuousOn
  monotoneOn := hk.monotoneOn
  nonneg t ht := h t ht ▸ hk.nonneg t ht
  flat a b hab hb hpos := hk.flat a b hab hb fun t ht ↦ by
    rw [h t (ht.2.trans hb)]
    exact hpos t ht

/-- **The running maximum solves the Skorokhod problem** for a continuous path starting at or above
the floor. -/
theorem isRegulatorOn_runMax {y : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T))
    (hy0 : 0 ≤ y 0) : IsRegulatorOn T y (runMax y) := by
  set P := pathOf y T hy
  have hH : (0 : ℝ) ≤ T := T.coe_nonneg
  have hP0 : 0 ≤ P ⟨0, le_rfl, hH⟩ := by simpa [P, pathOf] using hy0
  have hreg := isRegulator_regulatorCM hH P hP0
  have hrun : ∀ t (ht : t ≤ T), runMax y t
      = regulatorCM P ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩ := fun t ht ↦
    runMax_eq_regulator hy ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun 0 zero_le]
    exact hreg.initial
  · refine ((continuousOn_reflectedProc hy).sub hy).congr fun t _ ↦ ?_
    simp
  · intro s hs t ht hst
    rw [hrun s hs.2, hrun t ht.2]
    exact hreg.monotone (show (⟨s, s.coe_nonneg, by exact_mod_cast hs.2⟩ : HorizonTime (T : ℝ))
      ≤ ⟨t, t.coe_nonneg, by exact_mod_cast ht.2⟩ from by exact_mod_cast hst)
  · intro t ht
    rw [← reflection_pathOf_apply hy ht]
    exact (reflection_nonneg P _).2
  · intro a b hab hbT hpos
    rw [hrun a (hab.trans hbT), hrun b hbT]
    refine hreg.flat _ _ (by exact_mod_cast hab) fun τ hτ ↦ ?_
    have hτT : τ.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr τ.2.2
    have hτmem : τ.1.toNNReal ∈ Icc a b :=
      ⟨(Real.le_toNNReal_iff_coe_le τ.2.1).mpr hτ.1, Real.toNNReal_le_iff_le_coe.mpr hτ.2⟩
    have hτeq : τ = ⟨(τ.1.toNNReal : ℝ), NNReal.coe_nonneg _, by exact_mod_cast hτT⟩ :=
      Subtype.ext (Real.coe_toNNReal _ τ.2.1).symm
    exact (hpos _ hτmem).trans_eq
      ((reflection_pathOf_apply hy hτT).symm.trans (congrArg (reflection P) hτeq.symm))

/-- **Uniqueness for the Skorokhod problem on `[0, T]`.** Every regulator of a continuous path is
its running maximum. -/
theorem IsRegulatorOn.eq_runMax {y k : ℝ≥0 → ℝ} {T : ℝ≥0} (hy : ContinuousOn y (Icc 0 T))
    (hk : IsRegulatorOn T y k) : ∀ t ≤ T, k t = runMax y t := by
  set P := pathOf y T hy
  set K := pathOf k T hk.continuousOn
  have hreg : IsRegulator T.coe_nonneg P K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [K, pathOf] using hk.initial
    · intro s t hst
      exact hk.monotoneOn ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr s.2.2⟩
        ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr t.2.2⟩ (Real.toNNReal_le_toNNReal hst)
    · intro t
      exact hk.nonneg _ (Real.toNNReal_le_iff_le_coe.mpr t.2.2)
    · intro a b hab hpos
      refine hk.flat _ _ (Real.toNNReal_le_toNNReal hab)
        (Real.toNNReal_le_iff_le_coe.mpr b.2.2) fun r hr ↦ ?_
      have hrT : r ≤ T := hr.2.trans (Real.toNNReal_le_iff_le_coe.mpr b.2.2)
      have hτ : (⟨(r : ℝ), r.coe_nonneg, by exact_mod_cast hrT⟩ : HorizonTime (T : ℝ))
          ∈ Set.Icc a b :=
        ⟨(Real.toNNReal_le_iff_le_coe.mp hr.1), (Real.le_toNNReal_iff_coe_le b.2.1).mp hr.2⟩
      simpa [P, K, pathOf] using hpos _ hτ
  intro t ht
  have h := congrArg (fun F : C(HorizonTime (T : ℝ), ℝ) ↦
    F ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩) hreg.eq_regulatorCM
  rw [pathOf_apply hk.continuousOn ht] at h
  rw [h, runMax_eq_regulator hy ht]
  rfl

end MathFinLib.ReflectedProcess
