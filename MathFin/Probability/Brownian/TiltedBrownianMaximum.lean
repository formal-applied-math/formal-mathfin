/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.ReflectionPrinciple
public import MathFin.Probability.Gaussian.StandardNormal
public import MathFin.Probability.Laws.Esscher

/-!
# The running maximum of a Brownian motion with drift

For a Brownian motion `Y` under `Q`, the measure `Q̃ = Q.withDensity (exp(ν Y_T − ν² T / 2))` is
the Cameron–Martin tilt that gives `Y` the drift `ν` on `[0, T]` (`Y_t = W_t + ν t`, `W` Brownian
under `Q̃`). The probability under `Q̃` that `Y` reaches a level `β > 0` by time `T` is

  `Q̃(∃ s ≤ T, β ≤ Y_s) = Φ((νT − β)/√T) + e^{2νβ} · Φ((−νT − β)/√T)`.

It is the sum of two terms. On `{Y_T ≥ β}` the path has reached the level, and the tilt turns the
Gaussian law of `Y_T` into `N(νT, T)`. On `{∃ s ≤ T, β ≤ Y_s} ∩ {Y_T < β}` the joint reflection
identity (`IsBrownianReal.reflection_inter_lt`) says the law of `Y_T` is the reflection `z ↦ 2β − z`
of `N(0, T)` restricted to `(β, ∞)`; the tilt `e^{ν(2β − z)}` is `e^{2νβ}` times the tilt by `−ν`,
which turns `N(0, T)` into `N(−νT, T)`.

The measure `Q̃` is the Girsanov measure of the drift (Cameron–Martin): the passage from this
statement to the law of `W_t + ν t` under the original measure is made where the Girsanov
theorem for the whole time line lives, in `Models/BlackScholes`.

## Main results

* `gaussianReal_withDensity_exp`: the tilt `e^{θy − θ²v/2}` takes `N(0, v)` to `N(θv, v)`.
* `ProbabilityTheory.IsBrownianReal.withDensity_exp_exists_ge`: the probability above.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.8, (8.3)
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §7.2.2

## Tags

running maximum, Brownian motion with drift, first passage, reflection principle, Girsanov
theorem, Cameron–Martin, MSC 60J65
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section Gaussian

/-- **The exponential tilt of a centred Gaussian.** `e^{θy − θ²v/2}` is the density of `N(θv, v)`
with respect to `N(0, v)` (Mathlib's `Measure.tilted` with the exponential moment divided out,
`gaussianReal_tilted_const_mul`). -/
lemma gaussianReal_withDensity_exp (v : ℝ≥0) (θ : ℝ) :
    (gaussianReal 0 v).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (θ * y - θ ^ 2 * v / 2)))
      = gaussianReal (θ * v) v := by
  have hint : ∫ x, Real.exp (θ * x) ∂(gaussianReal 0 v) = Real.exp (v * θ ^ 2 / 2) := by
    rw [integral_exp_mul_gaussianReal, zero_mul, zero_add]
  calc (gaussianReal 0 v).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (θ * y - θ ^ 2 * v / 2)))
      = (gaussianReal 0 v).tilted (θ * ·) := by
        rw [Measure.tilted]
        refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        beta_reduce
        rw [hint, ← Real.exp_sub]
        congr 2
        ring
    _ = gaussianReal (0 + θ * v) v := gaussianReal_tilted_const_mul 0 v θ
    _ = gaussianReal (θ * v) v := by rw [zero_add]

/-- **The upper tail of a Gaussian in terms of `Φ`.** For `T ≠ 0`,
`N(c, T)((b, ∞)) = Φ((c − b)/√T)`. -/
lemma gaussianReal_Ioi_eq_ofReal_Phi {T : ℝ≥0} (hT : T ≠ 0) (c b : ℝ) :
    gaussianReal c T (Set.Ioi b) = ENNReal.ofReal (Phi ((c - b) / Real.sqrt T)) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT))
  have hlaw : HasLaw (fun x : ℝ ↦ (x - c) / Real.sqrt T) (gaussianReal 0 1) (gaussianReal c T) :=
    hasLaw_sub_div_of_gaussianReal HasLaw.id hs (Real.sq_sqrt (NNReal.coe_nonneg T)).symm
  have hset : {x : ℝ | (b - c) / Real.sqrt T < (x - c) / Real.sqrt T} = Set.Ioi b := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioi]
    rw [div_lt_div_iff_of_pos_right hs]
    constructor <;> intro h <;> linarith
  calc gaussianReal c T (Set.Ioi b)
      = gaussianReal c T {x : ℝ | (b - c) / Real.sqrt T < (x - c) / Real.sqrt T} := by
        rw [hset]
    _ = gaussianReal 0 1 (Set.Ioi ((b - c) / Real.sqrt T)) :=
        hlaw.measure_eq (p := fun y ↦ (b - c) / Real.sqrt T < y) measurableSet_Ioi
    _ = ENNReal.ofReal (Phi (-((b - c) / Real.sqrt T))) := by
        rw [← gaussianReal_Ioi_toReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal (Phi ((c - b) / Real.sqrt T)) := by
        rw [← neg_div, neg_sub]

/-- The same for the closed tail, since `N(c, T)` has no atoms. -/
lemma gaussianReal_Ici_eq_ofReal_Phi {T : ℝ≥0} (hT : T ≠ 0) (c b : ℝ) :
    gaussianReal c T (Set.Ici b) = ENNReal.ofReal (Phi ((c - b) / Real.sqrt T)) := by
  haveI := nullSingletonClass_gaussianReal (μ := c) hT
  rw [← gaussianReal_Ioi_eq_ofReal_Phi hT c b]
  exact (measure_congr Ioi_ae_eq_Ici).symm

end Gaussian

section Tilted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}

/-- A Brownian motion is at a given level at a given positive time with probability zero. -/
lemma BrownianReflection.measure_level_eq_zero_of_ne_zero (hB : IsPreBrownianReal Y Q) {t : ℝ≥0}
    (ht : t ≠ 0) (a : ℝ) : Q {ω | Y t ω = a} = 0 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) ht
  exact ((hB.hasLaw_eval t).measure_eq (p := fun x ↦ x = a) (measurableSet_singleton a)).trans
    (measure_singleton a)

/-- **The joint reflection identity with a closed endpoint constraint.** For `T ≠ 0`, `β > 0` and
`x ≤ β`, `Q(∃ s ≤ T, β ≤ Y_s, Y_T ≤ x) = N(0, T)((2β − x, ∞))`. -/
lemma BrownianReflection.measure_exists_inter_le_eq (hB : IsBrownianReal Y Q) {T : ℝ≥0}
    (hT : T ≠ 0) {β x : ℝ} (hβ : 0 < β) (hx : x ≤ β) :
    Q ({ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω} ∩ {ω | Y T ω ≤ x})
      = gaussianReal 0 T (Set.Ioi (2 * β - x)) := by
  have hlaw : Q {ω | 2 * β - x < Y T ω} = gaussianReal 0 T (Set.Ioi (2 * β - x)) :=
    (hB.hasLaw_eval T).measure_eq (p := fun y ↦ 2 * β - x < y) measurableSet_Ioi
  have hJ := hB.reflection_inter_lt (t := T) hβ hx
  have hnull := BrownianReflection.measure_level_eq_zero_of_ne_zero hB.toIsPreBrownianReal hT x
  refine le_antisymm ?_ ?_
  · calc Q ({ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω} ∩ {ω | Y T ω ≤ x})
        ≤ Q (({ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω} ∩ {ω | Y T ω < x}) ∪ {ω | Y T ω = x}) :=
          measure_mono fun ω ⟨hC, hle⟩ ↦
            (lt_or_eq_of_le (show Y T ω ≤ x from hle)).imp (⟨hC, ·⟩) id
      _ ≤ Q ({ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω} ∩ {ω | Y T ω < x}) + Q {ω | Y T ω = x} :=
          measure_union_le _ _
      _ = _ := by rw [hnull, add_zero, hJ, hlaw]
  · rw [← hlaw, ← hJ]
    exact measure_mono fun ω ⟨hC, hlt⟩ ↦ ⟨hC, (show Y T ω < x from hlt).le⟩

/-- **The law of the endpoint on the crossing event.** On `{∃ s ≤ T, β ≤ Y_s}`, the law of `Y_T`
restricted to `(−∞, β)` is the reflection `z ↦ 2β − z` of `N(0, T)` restricted to `(β, ∞)`. -/
lemma BrownianReflection.map_restrict_exists_eq (hB : IsBrownianReal Y Q)
    (hm : ∀ t, Measurable (Y t)) {T : ℝ≥0} (hT : T ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ((Q.restrict {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω}).map (Y T)).restrict (Set.Iio β)
      = ((gaussianReal 0 T).restrict (Set.Ioi β)).map (fun z ↦ 2 * β - z) := by
  haveI : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  haveI := nullSingletonClass_gaussianReal (μ := 0) hT
  have hg : Measurable fun z : ℝ ↦ 2 * β - z := by fun_prop
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  have hL : (((Q.restrict {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω}).map (Y T)).restrict
        (Set.Iio β)) (Set.Iic a)
      = Q (Y T ⁻¹' (Set.Iic a ∩ Set.Iio β) ∩ {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω}) := by
    rw [Measure.restrict_apply measurableSet_Iic,
      Measure.map_apply (hm T) (measurableSet_Iic.inter measurableSet_Iio),
      Measure.restrict_apply (hm T (measurableSet_Iic.inter measurableSet_Iio))]
  have hR : (((gaussianReal 0 T).restrict (Set.Ioi β)).map (fun z ↦ 2 * β - z)) (Set.Iic a)
      = gaussianReal 0 T ((fun z : ℝ ↦ 2 * β - z) ⁻¹' Set.Iic a ∩ Set.Ioi β) := by
    rw [Measure.map_apply hg measurableSet_Iic, Measure.restrict_apply (hg measurableSet_Iic)]
  rw [hL, hR]
  rcases le_or_gt β a with hba | hab
  · have e1 : Set.Iic a ∩ Set.Iio β = Set.Iio β :=
      Set.inter_eq_right.2 fun y hy ↦ (hy.trans_le hba).le
    have e2 : (fun z : ℝ ↦ 2 * β - z) ⁻¹' Set.Iic a ∩ Set.Ioi β = Set.Ioi β :=
      Set.inter_eq_right.2 fun z hz ↦ by
        have : β < z := hz
        show 2 * β - z ≤ a
        linarith
    rw [e1, e2]
    have hJ := hB.reflection_inter_lt (t := T) hβ (le_refl β)
    have hlaw : Q {ω | β < Y T ω} = gaussianReal 0 T (Set.Ioi β) :=
      (hB.hasLaw_eval T).measure_eq (p := fun y ↦ β < y) measurableSet_Ioi
    have h2 : 2 * β - β = β := by ring
    rw [h2] at hJ
    calc Q (Y T ⁻¹' Set.Iio β ∩ {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω})
        = Q ({ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω} ∩ {ω | Y T ω < β}) :=
          congrArg Q (Set.inter_comm _ _)
      _ = _ := hJ.trans hlaw
  · have e1 : Set.Iic a ∩ Set.Iio β = Set.Iic a :=
      Set.inter_eq_left.2 fun y hy ↦ lt_of_le_of_lt hy hab
    have e2 : (fun z : ℝ ↦ 2 * β - z) ⁻¹' Set.Iic a ∩ Set.Ioi β = Set.Ici (2 * β - a) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro ⟨h1, -⟩
        linarith
      · intro h
        exact ⟨by linarith, by linarith⟩
    rw [e1, e2]
    calc Q (Y T ⁻¹' Set.Iic a ∩ {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω})
        = Q ({ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω} ∩ {ω | Y T ω ≤ a}) :=
          congrArg Q (Set.inter_comm _ _)
      _ = gaussianReal 0 T (Set.Ioi (2 * β - a)) :=
          BrownianReflection.measure_exists_inter_le_eq hB hT hβ hab.le
      _ = gaussianReal 0 T (Set.Ici (2 * β - a)) := measure_congr Ioi_ae_eq_Ici

end Tilted

section Main

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}

/-- **The running maximum of a Brownian motion with drift.** Let `Y` be a Brownian motion under
`Q` with measurable sections, `T > 0`, `β > 0`, and `Q̃ = Q.withDensity (exp(ν Y_T − ν² T / 2))`
the Cameron–Martin tilt by the drift `ν`. Then

  `Q̃(∃ s ≤ T, β ≤ Y_s) = Φ((νT − β)/√T) + e^{2νβ} · Φ((−νT − β)/√T)`.

The first term is `Q̃(Y_T ≥ β)` (Gaussian law `N(νT, T)` of `Y_T` under `Q̃`); the second is the
tilted reflected mass `Q̃(∃ s ≤ T, β ≤ Y_s, Y_T < β)`, from the joint reflection identity. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.withDensity_exp_exists_ge
    (hB : IsBrownianReal Y Q) (hm : ∀ t, Measurable (Y t)) {T : ℝ≥0} (hT : T ≠ 0) (ν : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    (Q.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (ν * Y T ω - ν ^ 2 * T / 2)))
        {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω}
      = ENNReal.ofReal (Phi ((ν * T - β) / Real.sqrt T)
          + Real.exp (2 * ν * β) * Phi ((-ν * T - β) / Real.sqrt T)) := by
  haveI : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  let C : Set Ω := {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ Y s ω}
  let h : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (ν * y - ν ^ 2 * T / 2))
  have hh : Measurable h :=
    (Real.measurable_exp.comp ((measurable_const.mul measurable_id).sub_const _)).ennreal_ofReal
  have hg : Measurable fun z : ℝ ↦ ENNReal.ofReal (Real.exp (-ν * z - (-ν) ^ 2 * T / 2)) :=
    (Real.measurable_exp.comp ((measurable_const.mul measurable_id).sub_const _)).ennreal_ofReal
  have hA : MeasurableSet {ω | Y T ω < β} := measurableSet_lt (hm T) measurable_const
  have hdiff : C \ {ω | Y T ω < β} = {ω | β ≤ Y T ω} := by
    ext ω
    simp only [C, Set.mem_diff, Set.mem_setOf_eq, not_lt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨T, le_rfl, h⟩, h⟩⟩
  -- the law of the endpoint
  have hlaw : (Q.map (Y T)) = gaussianReal 0 T := (hB.hasLaw_eval T).map_eq
  -- the part of the event where the path ends above `β`
  have hP1 : (Q.withDensity fun ω ↦ h (Y T ω)) {ω | β ≤ Y T ω}
      = ENNReal.ofReal (Phi ((ν * T - β) / Real.sqrt T)) := by
    rw [withDensity_apply _ (measurableSet_le measurable_const (hm T))]
    calc ∫⁻ ω in {ω | β ≤ Y T ω}, h (Y T ω) ∂Q
        = ∫⁻ y in Set.Ici β, h y ∂(Q.map (Y T)) :=
          (setLIntegral_map measurableSet_Ici hh (hm T)).symm
      _ = (gaussianReal 0 T).withDensity h (Set.Ici β) := by
          rw [hlaw, withDensity_apply _ measurableSet_Ici]
      _ = gaussianReal (ν * T) T (Set.Ici β) := by
          rw [show (gaussianReal 0 T).withDensity h = gaussianReal (ν * T) T from
            gaussianReal_withDensity_exp T ν]
      _ = _ := gaussianReal_Ici_eq_ofReal_Phi hT _ _
  -- the part where it ends below `β`
  have hP2 : (Q.withDensity fun ω ↦ h (Y T ω)) (C ∩ {ω | Y T ω < β})
      = ENNReal.ofReal (Real.exp (2 * ν * β))
          * ENNReal.ofReal (Phi ((-ν * T - β) / Real.sqrt T)) := by
    rw [withDensity_apply' _ _, Set.inter_comm, ← Measure.restrict_restrict hA]
    calc ∫⁻ ω in {ω | Y T ω < β}, h (Y T ω) ∂(Q.restrict C)
        = ∫⁻ y in Set.Iio β, h y ∂((Q.restrict C).map (Y T)) :=
          (setLIntegral_map measurableSet_Iio hh (hm T)).symm
      _ = ∫⁻ y, h y ∂(((gaussianReal 0 T).restrict (Set.Ioi β)).map (fun z ↦ 2 * β - z)) := by
          exact congrArg (fun μ ↦ ∫⁻ y, h y ∂μ)
            (BrownianReflection.map_restrict_exists_eq hB hm hT hβ)
      _ = ∫⁻ z in Set.Ioi β, h (2 * β - z) ∂(gaussianReal 0 T) :=
          lintegral_map hh (by fun_prop)
      _ = ∫⁻ z in Set.Ioi β, ENNReal.ofReal (Real.exp (2 * ν * β))
            * ENNReal.ofReal (Real.exp (-ν * z - (-ν) ^ 2 * T / 2)) ∂(gaussianReal 0 T) := by
          refine lintegral_congr fun z ↦ ?_
          simp only [h]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          ring
      _ = ENNReal.ofReal (Real.exp (2 * ν * β))
            * (gaussianReal 0 T).withDensity
              (fun z ↦ ENNReal.ofReal (Real.exp (-ν * z - (-ν) ^ 2 * T / 2))) (Set.Ioi β) := by
          rw [lintegral_const_mul _ hg, withDensity_apply _ measurableSet_Ioi]
      _ = _ := by
          rw [gaussianReal_withDensity_exp T (-ν), gaussianReal_Ioi_eq_ofReal_Phi hT]
  have hsum := measure_inter_add_diff (μ := Q.withDensity fun ω ↦ h (Y T ω)) C hA
  rw [hdiff, hP1, hP2] at hsum
  show (Q.withDensity fun ω ↦ h (Y T ω)) C = _
  rw [← hsum, ENNReal.ofReal_add (Phi_nonneg _) (mul_nonneg (Real.exp_pos _).le (Phi_nonneg _)),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact add_comm _ _

end Main

end MathFin
