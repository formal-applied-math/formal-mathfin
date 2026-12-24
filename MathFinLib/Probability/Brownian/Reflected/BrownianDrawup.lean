/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.Skorokhod
public import MathFinLib.Probability.Brownian.ReflectionPrinciple
public import MathFinLib.Probability.Gaussian.GaussianAbsTail
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Reflected Brownian motion at a fixed time

The Skorokhod reflection of a Brownian path at a fixed time `T` has the half-normal law of
`|B_T|`. Pathwise, the reflected endpoint is the maximum of the *reversed* increments: for
`B 0 = 0`,

  `Γ(B)_T = B_T + sup_{s ≤ T} (-B_s) = sup_{s ≤ T} (B_T - B_s)`,

and `u ↦ B_T - B_{T-u}` on `[0, T]` is again a Brownian motion, so the reflection principle for
its running maximum applies: `P(Γ(B)_T ≥ a) = P(sup_{u ≤ T} B'_u ≥ a) = 2 P(B_T ≥ a)`.

## Main definitions

* `MathFinLib.BrownianReversal.reverse`: the increments before `T` reversed, those after kept.
* `MathFinLib.BrownianReversal.samplePath`: a Brownian sample on the compact horizon `[0, T]`.
* `MathFinLib.BrownianReversal.reflectedEndpoint`: the terminal value of its Skorokhod reflection.

## Main results

* `MathFinLib.BrownianReversal.reverse_brownian`: reversing the increments before `T` leaves the
  law of Brownian motion unchanged.
* `MathFinLib.BrownianReversal.le_reflectedEndpoint_iff`: pathwise, the endpoint reaches `a` iff the
  reversed path does.
* `MathFinLib.BrownianReversal.reflectedEndpoint_tail`: `P(Γ(B)_T ≥ a) = 2 P(B_T ≥ a)` for `a > 0`.
* `MathFinLib.BrownianReversal.reflectedEndpoint_hasLaw`: `Γ(B)_T` has the law of `|B_T|`.

## Source

The time reversal, the endpoint identity and the tail are Anoop R. Menon's, from MindFormal (commit
`f21542b`, `MindFormal/Tools/BrownianTimeReversal.lean`, Apache-2.0). Changes in this port: the
tail is proved from this library's reflection principle `IsBrownianReal.reflection_principle` (for
positive levels), where MindFormal's version covers the level `0` too; the passage from the tail to
the law `(gaussianReal 0 T).map abs` is new; the drawup lemma is not ported.

## References

* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.8
* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/BrownianTimeReversal.lean`

## Tags

reflected Brownian motion, time reversal, reflection principle, Skorokhod map, half-normal law,
MSC 60J65
-/

@[expose] public section

noncomputable section

namespace MathFinLib.BrownianReversal

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFinLib.Skorokhod

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Reverse the increments before `T`; keep the later increments. -/
def reverse (B : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then B T ω - B (T - t) ω else B t ω - B 0 ω

theorem reverse_isGaussianProcess (hB : IsBrownianReal B μ) (T : ℝ≥0) :
    IsGaussianProcess (reverse B T) μ := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro t
  by_cases ht : t ≤ T
  · refine ⟨{T, T - t},
      { toFun := fun x ↦ x ⟨T, by simp⟩ - x ⟨T - t, by simp⟩
        map_add' := by intros; dsimp; ring
        map_smul' := by intros; dsimp; ring }, ?_⟩
    intro ω
    simp [reverse, ht]
  · refine ⟨{t, 0},
      { toFun := fun x ↦ x ⟨t, by simp⟩ - x ⟨0, by simp⟩
        map_add' := by intros; dsimp; ring
        map_smul' := by intros; dsimp; ring }, ?_⟩
    intro ω
    simp [reverse, ht]

/-- **Finite-horizon increment reversal is still a Brownian motion.** -/
theorem reverse_brownian (hB : IsBrownianReal B μ) (T : ℝ≥0) :
    IsBrownianReal (reverse B T) μ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hL (t) : MemLp (B t) 2 μ := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hm (t) := (hL t).integrable one_le_two
  refine ⟨(reverse_isGaussianProcess hB T).isPreBrownianReal_of_covariance
    (fun t ↦ ?_) (fun s t hst ↦ ?_), ?_⟩
  · by_cases ht : t ≤ T <;> simp only [reverse, ht, ite_true, ite_false]
    all_goals rw [integral_sub (hm _) (hm _), hB.integral_eval, hB.integral_eval, sub_self]
  · have hcov (a b c d : ℝ≥0) :
        cov[fun ω ↦ B a ω - B b ω, fun ω ↦ B c ω - B d ω; μ] =
          (min a c : ℝ≥0) - (min a d : ℝ≥0) -
            ((min b c : ℝ≥0) - (min b d : ℝ≥0)) := by
      change cov[B a - B b, B c - B d; μ] = _
      rw [covariance_sub_left (hL a) (hL b) ((hL c).sub (hL d)),
        covariance_sub_right (hL a) (hL c) (hL d),
        covariance_sub_right (hL b) (hL c) (hL d)]
      simp only [hB.covariance_fun_eval]
    change cov[fun ω ↦ reverse B T s ω, fun ω ↦ reverse B T t ω; μ] = _
    by_cases ht : t ≤ T
    · have hs := hst.trans ht
      simp only [reverse, ht, hs, ite_true]
      rw [hcov, min_self, min_eq_right (tsub_le_self : T - t ≤ T),
        min_eq_left (tsub_le_self : T - s ≤ T),
        min_eq_right (tsub_le_tsub_left hst T),
        NNReal.coe_sub hs, NNReal.coe_sub ht]
      ring
    · by_cases hs : s ≤ T
      · simp only [reverse, ht, hs, ite_true, ite_false]
        rw [hcov, min_eq_left (le_of_not_ge ht), min_zero, min_zero,
          min_eq_left ((tsub_le_self : T - s ≤ T).trans (le_of_not_ge ht)),
          NNReal.coe_sub hs]
        simp
      · simp only [reverse, ht, hs, ite_false]
        rw [hcov, min_eq_left hst, min_zero, zero_min, min_self]
        simp
  · filter_upwards [hB.cont] with ω hc
    unfold reverse
    apply Continuous.if_le
      (continuous_const.sub (hc.comp (by fun_prop : Continuous (fun t : ℝ≥0 ↦ T - t))))
      (hc.sub continuous_const) continuous_id continuous_const
    intro t ht
    change t = T at ht
    subst t
    simp

/-- A Brownian sample on the real-time interval `[0, T]` of the Skorokhod map. -/
def samplePath (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) (ω : Ω) :
    C(HorizonTime (T : ℝ), ℝ) :=
  ⟨fun t ↦ B ⟨t, t.2.1⟩ ω, (hc ω).comp (by fun_prop)⟩

/-- The terminal value of the minimal zero-floor reflection of the sample path. -/
def reflectedEndpoint (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) (ω : Ω) : ℝ :=
  reflection (samplePath hc T ω) ⟨T, T.coe_nonneg, le_rfl⟩

omit [MeasurableSpace Ω] in
/-- **Pathwise, the reflected endpoint is the maximum of the reversed increments.** For a path
with `B 0 = 0`, `Γ(B)_T ≥ a` iff the reversed path reaches `a`. This is not a pathwise
identification of the reflected process with absolute Brownian motion. -/
theorem le_reflectedEndpoint_iff (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0)
    {ω : Ω} (h0 : B 0 ω = 0) (a : ℝ) :
    a ≤ reflectedEndpoint hc T ω ↔ ∃ t ≤ T, a ≤ reverse B T t ω := by
  let f := samplePath hc T ω
  let e : HorizonTime (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
  have he : reflectedEndpoint hc T ω = B T ω + regulator f e := rfl
  rw [he]
  constructor
  · intro ha
    obtain ⟨s, _, hs⟩ := regulator_attained f e
    let u : ℝ≥0 := ⟨s, s.2.1⟩
    have hu : u ≤ T := s.2.2
    change regulator f e = max (-(B u ω)) 0 at hs
    by_cases hb : 0 ≤ B u ω
    · refine ⟨T, le_rfl, ?_⟩
      simp only [reverse, le_refl, ite_true, tsub_self, h0, sub_zero]
      rw [hs, max_eq_right (neg_nonpos.mpr hb), add_zero] at ha
      exact ha
    · refine ⟨T - u, tsub_le_self, ?_⟩
      rw [reverse, ite_eq_left (tsub_le_self : T - u ≤ T), tsub_tsub_cancel_of_le hu]
      rw [hs, max_eq_left (neg_nonneg.mpr (le_of_not_ge hb))] at ha
      linarith
  · rintro ⟨t, ht, ha⟩
    let s : HorizonTime (T : ℝ) :=
      ⟨((T - t : ℝ≥0) : ℝ), (T - t).coe_nonneg, by exact_mod_cast (tsub_le_self : T - t ≤ T)⟩
    have hr := (le_max_left (-(f s)) 0).trans (le_regulator f s e (by
      exact s.2.2))
    change -(B (T - t) ω) ≤ regulator f e at hr
    rw [reverse, ite_eq_left ht] at ha
    linarith

/-- **The reflected Brownian endpoint tail.** The path is the minimal Skorokhod reflection, and
its upper tail at a positive level is twice the centred Gaussian upper tail. -/
theorem reflectedEndpoint_tail (hB : IsBrownianReal B μ)
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ reflectedEndpoint hc T ω} = 2 * (gaussianReal 0 T).real (Ici a) := by
  have he : {ω | a ≤ reflectedEndpoint hc T ω} =ᵐ[μ]
      {ω | ∃ t ≤ T, a ≤ reverse B T t ω} := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    exact le_reflectedEndpoint_iff hc T hω a
  have hrev := reverse_brownian hB T
  have h1 : μ {ω | ∃ t ≤ T, a ≤ reverse B T t ω} = 2 * μ {ω | a ≤ reverse B T T ω} :=
    hrev.reflection_principle ha
  have h2 : μ.real {ω | a ≤ reverse B T T ω} = (gaussianReal 0 T).real (Ici a) :=
    (hrev.hasLaw_eval T).measureReal_eq (p := fun x ↦ a ≤ x) measurableSet_Ici
  rw [measureReal_congr he, Measure.real, h1, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ← Measure.real, h2]

/-- **The Skorokhod reflection of Brownian motion at a time `T`** has the half-normal law of
`|B_T|`: `Γ(B)_T ∼ |N(0, T)|`. The sections of `B` are measurable and its paths continuous. -/
theorem reflectedEndpoint_hasLaw (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) :
    HasLaw (reflectedEndpoint hc T) ((gaussianReal 0 T).map abs) μ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hpath : Measurable (samplePath hc T) :=
    ContinuousMap.measurable_iff_eval.mpr fun s ↦ hm ⟨s, s.2.1⟩
  have hmeas : Measurable (reflectedEndpoint hc T) :=
    (lipschitzWith_reflection_apply (⟨T, T.coe_nonneg, le_rfl⟩ : HorizonTime (T : ℝ))
      ).continuous.measurable.comp hpath
  refine ⟨hmeas.aemeasurable, ?_⟩
  apply Measure.ext_of_Ici
  intro a
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map (reflectedEndpoint hc T)).real (Ici a) = _
  rw [map_measureReal_apply hmeas measurableSet_Ici]
  change μ.real {ω | a ≤ reflectedEndpoint hc T ω} = ((gaussianReal 0 T).map abs).real (Ici a)
  by_cases ha : 0 < a
  · rw [reflectedEndpoint_tail hB hc T ha, gaussianReal_map_abs_real_Ici ha]
  · have ha' : a ≤ 0 := le_of_not_gt ha
    rw [gaussianReal_map_abs_real_Ici_of_nonpos _ ha']
    have hx : {ω | a ≤ reflectedEndpoint hc T ω} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ha'.trans (reflection_nonneg (samplePath hc T ω) _).2
    rw [hx, probReal_univ]

end MathFinLib.BrownianReversal
