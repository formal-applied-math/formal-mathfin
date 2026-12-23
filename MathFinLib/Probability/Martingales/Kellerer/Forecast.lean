/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Analysis.CylinderApproximation
public import MathFinLib.Probability.Martingales.Kellerer.ProcessLaw
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The mean square of a forecast

`forecast P m Z = E[E[Z | m]²]` measures how well the information `m` predicts the payoff `Z`: the
larger it is, the better. For a payoff with values in `[-1, 1]` it is the best score
`E[2 H Z - H²]` of a bounded predictor `H` known to `m`, and a predictor misses it by its mean
square distance to the conditional expectation. So the forecast is a supremum of scores. When `m`
is the σ-algebra of a set of dates of a process, predictors that are continuous functions of
finitely many values are enough. Their scores are continuous in the law once the marginals are
fixed, so the forecast is lower semicontinuous. If the process is continuous in probability, the
value at the last date can be replaced by a slightly earlier one, so the forecast given the raw
past is left-continuous.

## Main definitions

* `forecast P m Z`: the mean square of the conditional expectation of `Z` given `m`.

## Main results

* `integral_sq_condExp_sub`, `forecast_mono`: the gain from more information is the mean square of
  the revision, hence nonnegative.
* `condExp_ae_eq_of_forecast_le`: if more information does not raise the forecast, the conditional
  expectations coincide.
* `integral_test_le_forecast`: a bounded predictor scores at most the forecast.
* `forecast_congr_measure`: the forecast depends only on the law on a σ-algebra that measures the
  information and the payoff.
* `exists_cylinder_forecast`, `exists_lipschitz_forecast`: continuous functions of finitely many
  values, or Lipschitz functions of one value, come within any `ε` of the forecast.
* `lowerSemicontinuousOn_forecast`: with fixed marginals the forecast is lower semicontinuous in
  the law.
* `exists_lt_forecast`: for a process continuous in probability, the forecast given the raw past is
  left-continuous.

## References

* [Z. Liu, *A multidimensional Kellerer theorem for the raw natural
  filtration*][Liu2026Kellerer]

## Tags

conditional expectation, forecast, prediction, lower semicontinuity, raw filtration, Kellerer
theorem, MSC 60G44, MSC 60A10
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal unitInterval

namespace MathFinLib

section General

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {Z H : Ω → ℝ}

/-- The mean square of the conditional expectation of `Z` given `m`. -/
noncomputable def forecast (P : Measure Ω) (m : MeasurableSpace Ω) (Z : Ω → ℝ) : ℝ :=
  ∫ ω, (P[Z | m]) ω ^ 2 ∂P

/-- The score of a bounded predictor `H` known to `m` is the forecast minus the mean square
distance of `H` to the conditional expectation. -/
private lemma integral_test_eq [IsProbabilityMeasure P] (hm : m ≤ mΩ) (hZ : Measurable Z)
    (hb : ∀ ω, |Z ω| ≤ 1) (hH : Measurable[m] H) {C : ℝ} (hHb : ∀ᵐ ω ∂P, |H ω| ≤ C) :
    ∫ ω, (2 * H ω * Z ω - H ω ^ 2) ∂P =
      forecast P m Z - ∫ ω, (H ω - (P[Z | m]) ω) ^ 2 ∂P := by
  have hYm : Measurable (P[Z | m]) := stronglyMeasurable_condExp.measurable.mono hm le_rfl
  have hHm : Measurable H := hH.mono hm le_rfl
  have hZi : Integrable Z P := .of_bound hZ.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hYi : Integrable (P[Z | m]) P := integrable_condExp
  have hHH : Integrable (fun ω ↦ H ω ^ 2) P := by
    simpa only [pow_two] using (Integrable.of_bound hHm.aestronglyMeasurable C hHb).bdd_mul
      hHm.aestronglyMeasurable hHb
  have hYY : Integrable (fun ω ↦ (P[Z | m]) ω ^ 2) P := by
    simpa only [pow_two] using hYi.bdd_mul hYm.aestronglyMeasurable
      (ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hb))
  have hHZ : Integrable (fun ω ↦ H ω * Z ω) P := hZi.bdd_mul hHm.aestronglyMeasurable hHb
  have hHY : Integrable (fun ω ↦ H ω * (P[Z | m]) ω) P :=
    hYi.bdd_mul hHm.aestronglyMeasurable hHb
  have key : ∫ ω, H ω * Z ω ∂P = ∫ ω, H ω * (P[Z | m]) ω ∂P := by
    refine (integral_condExp (f := H * Z) hm).symm.trans (integral_congr_ae ?_)
    exact condExp_mul_of_stronglyMeasurable_left hH.stronglyMeasurable hHZ hZi
  have h1 : ∫ ω, (2 * H ω * Z ω - H ω ^ 2) ∂P =
      2 * ∫ ω, H ω * Z ω ∂P - ∫ ω, H ω ^ 2 ∂P := by
    simp_rw [mul_assoc]
    rw [integral_sub (hHZ.const_mul 2) hHH, integral_const_mul]
  have hi : Integrable (fun ω ↦ 2 * (H ω * (P[Z | m]) ω) - H ω ^ 2) P :=
    (hHY.const_mul 2).sub hHH
  have h2 : ∫ ω, (H ω - (P[Z | m]) ω) ^ 2 ∂P =
      forecast P m Z - (2 * ∫ ω, H ω * (P[Z | m]) ω ∂P - ∫ ω, H ω ^ 2 ∂P) := by
    rw [forecast, ← integral_const_mul, ← integral_sub (hHY.const_mul 2) hHH,
      ← integral_sub hYY hi]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [h1, h2, key]
  ring

/-- Pythagoras: the gain from more information is the mean square of the revision. -/
theorem integral_sq_condExp_sub [IsProbabilityMeasure P] (hm : m ≤ m') (hm' : m' ≤ mΩ)
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) :
    ∫ ω, ((P[Z | m']) ω - (P[Z | m]) ω) ^ 2 ∂P = forecast P m' Z - forecast P m Z := by
  have hY : Measurable[m] (P[Z | m]) := stronglyMeasurable_condExp.measurable
  have hYb := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (m := m) (ae_of_all _ hb)
  have h1 := integral_test_eq (hm.trans hm') hZ hb hY hYb
  rw [integral_test_eq hm' hZ hb (hY.mono hm le_rfl) hYb] at h1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, sub_zero] at h1
  simp_rw [sub_sq_comm ((P[Z | m']) _)]
  linarith

/-- More information forecasts better. -/
theorem forecast_mono [IsProbabilityMeasure P] (hm : m ≤ m') (hm' : m' ≤ mΩ)
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) : forecast P m Z ≤ forecast P m' Z := by
  rw [← sub_nonneg, ← integral_sq_condExp_sub hm hm' hZ hb]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The forecast is a mean square, so it is nonnegative. -/
lemma forecast_nonneg : 0 ≤ forecast P m Z := integral_nonneg fun _ ↦ sq_nonneg _

/-- The forecast of a payoff with values in `[-1, 1]` is at most one. -/
lemma forecast_le_one [IsProbabilityMeasure P] (hb : ∀ ω, |Z ω| ≤ 1) :
    forecast P m Z ≤ 1 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const (1 : ℝ))
    ?_).trans (by simp)
  filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (m := m) (ae_of_all _ hb)] with ω hω
  exact (sq_le_one_iff_abs_le_one _).2 hω

/-- If more information does not help, the two forecasts coincide. -/
theorem condExp_ae_eq_of_forecast_le [IsProbabilityMeasure P] (hm : m ≤ m') (hm' : m' ≤ mΩ)
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) (h : forecast P m' Z ≤ forecast P m Z) :
    P[Z | m'] =ᵐ[P] P[Z | m] := by
  have h0 : ∫ ω, ((P[Z | m']) ω - (P[Z | m]) ω) ^ 2 ∂P = 0 := by
    rw [integral_sq_condExp_sub hm hm' hZ hb, forecast_mono hm hm' hZ hb |>.antisymm h, sub_self]
  have hi : Integrable (fun ω ↦ ((P[Z | m']) ω - (P[Z | m]) ω) ^ 2) P := by
    refine .of_bound (((stronglyMeasurable_condExp.mono hm').sub
      (stronglyMeasurable_condExp.mono (hm.trans hm'))).pow 2).aestronglyMeasurable 4 ?_
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (m := m) (ae_of_all _ hb),
      ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (m := m') (ae_of_all _ hb)] with ω h1 h2
    rw [abs_le] at h1 h2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).1 h0] with ω hω
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

/-- Every bounded `m`-measurable predictor scores at most the forecast. -/
theorem integral_test_le_forecast [IsProbabilityMeasure P] (hm : m ≤ mΩ) (hZ : Measurable Z)
    (hb : ∀ ω, |Z ω| ≤ 1) (hH : Measurable[m] H) (hHb : ∃ C, ∀ ω, |H ω| ≤ C) :
    ∫ ω, (2 * H ω * Z ω - H ω ^ 2) ∂P ≤ forecast P m Z := by
  obtain ⟨C, hC⟩ := hHb
  rw [integral_test_eq hm hZ hb hH (ae_of_all _ hC)]
  exact sub_le_self _ (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The forecast of a known payoff is its mean square. -/
theorem forecast_of_measurable [IsProbabilityMeasure P] (hm : m ≤ mΩ) (hZ : Measurable[m] Z)
    (hb : ∀ ω, |Z ω| ≤ 1) : forecast P m Z = ∫ ω, Z ω ^ 2 ∂P := by
  rw [forecast, condExp_of_stronglyMeasurable hm hZ.stronglyMeasurable
    (.of_bound (hZ.mono hm le_rfl).aestronglyMeasurable 1 (ae_of_all _ hb))]

/-- The forecast depends only on the restriction of the law to a σ-algebra that measures both
the information and the payoff. -/
theorem forecast_congr_measure [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hm : m ≤ m')
    (hm' : m' ≤ mΩ) (hPQ : ∀ A, MeasurableSet[m'] A → P A = Q A) (hZ : Measurable[m'] Z)
    (hb : ∀ ω, |Z ω| ≤ 1) : forecast P m Z = forecast Q m Z := by
  have htrim : P.trim hm' = Q.trim hm' := by
    refine @Measure.ext _ m' _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hm' hA, trim_measurableSet_eq hm' hA, hPQ A hA]
  have hint {f : Ω → ℝ} (hf : StronglyMeasurable[m'] f) : ∫ ω, f ω ∂P = ∫ ω, f ω ∂Q := by
    rw [integral_trim hm' hf, htrim, ← integral_trim hm' hf]
  have hY : StronglyMeasurable[m] (P[Z | m]) := stronglyMeasurable_condExp
  have hZi (R : Measure Ω) [IsProbabilityMeasure R] : Integrable Z R :=
    .of_bound (hZ.mono hm' le_rfl).aestronglyMeasurable 1 (ae_of_all _ hb)
  have hYi : Integrable (P[Z | m]) Q := by
    refine integrable_of_integrable_trim hm' (htrim ▸ ?_)
    exact integrable_condExp.trim hm' (hY.mono hm)
  have h : P[Z | m] =ᵐ[Q] Q[Z | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (hm.trans hm') (hZi Q)
      (fun s _ _ ↦ hYi.integrableOn) (fun s hs _ ↦ ?_) hY.aestronglyMeasurable
    have hsΩ := hm' _ (hm _ hs)
    rw [← integral_indicator hsΩ, ← integral_indicator hsΩ,
      ← hint ((hY.mono hm).indicator (hm _ hs)), ← hint (hZ.stronglyMeasurable.indicator (hm _ hs)),
      integral_indicator hsΩ, integral_indicator hsΩ, setIntegral_condExp (hm.trans hm') (hZi P) hs]
  refine (hint ((hY.mono hm).pow 2)).trans (integral_congr_ae ?_)
  exact h.mono fun ω hω ↦ by simp only [Pi.pow_apply, hω]

/-- Forecasting a forecast: replacing the payoff by its conditional expectation given more
information changes nothing. -/
theorem forecast_congr_of_condExp [IsProbabilityMeasure P] {Z' : Ω → ℝ} (hm : m ≤ m')
    (hm' : m' ≤ mΩ) (h : P[Z | m'] =ᵐ[P] Z') : forecast P m Z = forecast P m Z' := by
  refine integral_congr_ae ?_
  filter_upwards [(condExp_condExp_of_le hm hm').symm.trans (condExp_congr_ae h)] with ω hω
  simp only [hω]

end General

/-! ### Predictors that nearly reach the forecast -/

section Predictors

variable {Ω X : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → ℝ}

/-- A predictor close in mean to the conditional expectation nearly reaches the forecast. -/
private lemma forecast_sub_le_integral_test {H Y : Ω → ℝ}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1)
    (hH : Measurable[m] H) (hHb : ∀ ω, |H ω| ≤ 1) (hY : Y =ᵐ[P] P[Z | m]) {ε : ℝ}
    (h : ∫ ω, |Y ω - H ω| ∂P ≤ ε / 2) :
    forecast P m Z - ε ≤ ∫ ω, (2 * H ω * Z ω - H ω ^ 2) ∂P := by
  rw [integral_test_eq hm hZ hb hH (ae_of_all _ hHb)]
  have hYb := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (m := m) (ae_of_all _ hb)
  have hi : Integrable (fun ω ↦ 2 * |Y ω - H ω|) P :=
    ((integrable_condExp.congr hY.symm).sub (.of_bound (hH.mono hm le_rfl).aestronglyMeasurable 1
      (ae_of_all _ hHb))).abs.const_mul 2
  have : ∫ ω, (H ω - (P[Z | m]) ω) ^ 2 ∂P ≤ ∫ ω, 2 * |Y ω - H ω| ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hi ?_
    filter_upwards [hY, hYb] with ω h1 h2
    have h3 : |H ω - (P[Z | m]) ω| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (hHb ω) h2).trans (by norm_num))
    rw [h1, abs_sub_comm, ← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  rw [integral_const_mul] at this
  linarith

end Predictors

section Coordinates

variable {T E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

omit [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
/-- Reading values at dates in `A` is measurable for the σ-algebra of `A`. -/
private lemma measurable_cylinderEvents_of_mem {ι : Type*} {A : Set T} {j : ι → T}
    (h : ∀ i, j i ∈ A) : Measurable[cylinderEvents A] fun (ω : T → E) i ↦ ω (j i) :=
  @Measurable.of_eval _ _ _ (cylinderEvents A) _ _ fun i ↦ measurable_cylinderEvent_apply (h i)

omit [CompleteSpace E] in
/-- Bounded continuous functions of finitely many values in `S` reach the forecast. -/
theorem exists_cylinder_forecast (P : ProcessLaw T E) (S : Set T) {Z : (T → E) → ℝ}
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset T) (g : (F → E) →ᵇ ℝ), (F : Set T) ⊆ S ∧ (∀ x, |g x| ≤ 1) ∧
      forecast P.toMeasure (cylinderEvents S) Z - ε ≤
        ∫ ω, (2 * g (F.restrict ω) * Z ω - g (F.restrict ω) ^ 2) ∂P.toMeasure := by
  obtain ⟨φ, hφ, hφb, hφY⟩ := exists_factor_condExp (P := P.toMeasure) zero_le_one
    (S.domRestrict : (T → E) → S → E) hb
  obtain ⟨F, g, hgb, hg⟩ := exists_cylinder_approx (P.toMeasure.map S.domRestrict) hφ hφb
    (half_pos hε)
  rw [← cylinderEvents_eq_comap_domRestrict] at hφY
  have hgm : Measurable fun x : S → E ↦ g (F.restrict x) :=
    g.continuous.measurable.comp (Finset.measurable_restrict F)
  rw [integral_map (Set.measurable_restrict S).aemeasurable
    (continuous_abs.measurable.comp (hφ.sub hgm)).aestronglyMeasurable] at hg
  have hF (i : F) : (i : S).1 ∈ F.map (.subtype (· ∈ S)) := Finset.mem_map_of_mem _ i.2
  exact ⟨F.map (.subtype (· ∈ S)), g.compContinuous ⟨fun y i ↦ y ⟨_, hF i⟩, by fun_prop⟩,
    by simp, fun x ↦ hgb _, forecast_sub_le_integral_test cylinderEvents_le_pi hZ hb
      (hgm.comp (measurable_cylinderEvents_of_mem Subtype.prop)) (fun ω ↦ hgb _) hφY hg⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- For one date, bounded Lipschitz functions of the value reach the forecast. -/
theorem exists_lipschitz_forecast (P : ProcessLaw T E) (u : T) {Z : (T → E) → ℝ}
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : NNReal) (g : E → ℝ), LipschitzWith K g ∧ (∀ x, |g x| ≤ 1) ∧
      forecast P.toMeasure (cylinderEvents {u}) Z - ε ≤
        ∫ ω, (2 * g (ω u) * Z ω - g (ω u) ^ 2) ∂P.toMeasure := by
  obtain ⟨φ, hφ, hφb, hφY⟩ := exists_factor_condExp (P := P.toMeasure) zero_le_one
    (fun ω : T → E ↦ ω u) hb
  obtain ⟨K, g, hgL, hgb, hg⟩ := exists_lipschitz_approx (P.toMeasure.map fun ω ↦ ω u) hφ hφb
    (half_pos hε)
  have hgm := hgL.continuous.measurable
  rw [integral_map (measurable_pi_apply u).aemeasurable
    (continuous_abs.measurable.comp (hφ.sub hgm)).aestronglyMeasurable] at hg
  rw [← cylinderEvents_singleton] at hφY
  exact ⟨K, g, hgL, hgb, forecast_sub_le_integral_test cylinderEvents_le_pi hZ hb
    (hgm.comp (measurable_cylinderEvent_apply rfl)) (fun ω ↦ hgb _) hφY hg⟩

/-- With the marginals fixed, the forecast of a bounded Borel function of one value is lower
semicontinuous in the law. -/
theorem lowerSemicontinuousOn_forecast (μ : T → ProbabilityMeasure E) (S : Set T) (t : T)
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    LowerSemicontinuousOn
      (fun P : ProcessLaw T E ↦ forecast P.toMeasure (cylinderEvents S) (fun ω ↦ f (ω t)))
      (ProcessLaw.withMarginals μ) := by
  intro P hP y hy
  have hZ : Measurable fun ω : T → E ↦ f (ω t) := hf.comp (measurable_pi_apply t)
  obtain ⟨F, g, hFS, hgb, hg⟩ := exists_cylinder_forecast P S hZ (fun ω ↦ hb _)
    (half_pos (sub_pos.2 hy))
  have hgm : Measurable[cylinderEvents S] fun ω : T → E ↦ g (F.restrict ω) :=
    g.continuous.measurable.comp (measurable_cylinderEvents_of_mem fun i : F ↦ hFS i.2)
  have hsplit (Q : ProcessLaw T E) :
      ∫ ω, (2 * g (F.restrict ω) * f (ω t) - g (F.restrict ω) ^ 2) ∂Q.toMeasure =
        2 * ∫ ω, g (F.restrict ω) * f (ω t) ∂Q.toMeasure -
          ∫ ω, (g * g) (F.restrict ω) ∂Q.toMeasure := by
    have hgm' := (hgm.mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable (μ := Q.toMeasure)
    have hgi : Integrable (fun ω ↦ g (F.restrict ω)) Q.toMeasure :=
      .of_bound hgm' 1 (ae_of_all _ fun ω ↦ hgb _)
    have h1 : Integrable (fun ω ↦ g (F.restrict ω) * f (ω t)) Q.toMeasure :=
      hgi.mul_bdd hZ.aestronglyMeasurable (ae_of_all _ fun ω ↦ hb _)
    have h2 : Integrable (fun ω ↦ (g * g) (F.restrict ω)) Q.toMeasure :=
      hgi.mul_bdd hgm' (ae_of_all _ fun ω ↦ hgb _)
    rw [← integral_const_mul, ← integral_sub (h1.const_mul 2) h2]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [FunLike.coe_mul, Pi.mul_apply]
    ring
  have hcont : ContinuousWithinAt (fun Q : ProcessLaw T E ↦
      ∫ ω, (2 * g (F.restrict ω) * f (ω t) - g (F.restrict ω) ^ 2) ∂Q.toMeasure)
      (ProcessLaw.withMarginals μ) P := by
    simp_rw [hsplit]
    exact ((ProcessLaw.continuousOn_integral_cylinder_mul μ F g t hf ⟨1, hb⟩ P hP).const_mul
      2).sub (ProcessLaw.continuous_integral_cylinder F (g * g)).continuousWithinAt
  filter_upwards [hcont.eventually_const_lt (show y < _ by linarith)] with Q hQ
  exact hQ.trans_le (integral_test_le_forecast cylinderEvents_le_pi hZ (fun ω ↦ hb _) hgm
    ⟨1, fun ω ↦ hgb _⟩)

omit [CompleteSpace E] in
/-- **Left continuity of the raw forecast**: nothing is learnt at a single date by a process
that is continuous in probability. This is where the raw filtration matters. -/
theorem exists_lt_forecast (P : ProcessLaw I E)
    (hP : ProcessLaw.EquicontinuousInProbability {P}) {u : I} (hu : 0 < u) {Z : (I → E) → ℝ}
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ s < u, forecast P.toMeasure (cylinderEvents (Iic u)) Z - ε ≤
      forecast P.toMeasure (cylinderEvents (Iic s)) Z := by
  classical
  obtain ⟨F, g, hFS, hgb, hg⟩ := exists_cylinder_forecast P (Iic u) hZ hb (half_pos hε)
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  -- the value at `r` tends to the value at `u` in probability as `r ↑ u`
  have hlim : TendstoInMeasure P.toMeasure (fun (r : I) (ω : I → E) ↦ ω r) (𝓝[<] u)
      fun ω ↦ ω u := by
    rw [tendstoInMeasure_iff_dist]
    refine fun η hη ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
    obtain ⟨d, hd, h⟩ := hP η hη δ hδ
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hd)] with r hr
    exact h P rfl r u hr
  obtain ⟨r, hr, hrω⟩ := hlim.exists_seq_tendsto_ae'
  -- the predictor that reads the value at `r` instead of the value at `u`
  let G (r : I) (ω : I → E) : ℝ := g fun i ↦ ω (if (i : I) = u then r else i)
  have hGm {A : Set I} {r : I} (h : ∀ i : F, (if (i : I) = u then r else i) ∈ A) :
      Measurable[cylinderEvents A] (G r) :=
    g.continuous.measurable.comp (measurable_cylinderEvents_of_mem h)
  have hscore : Tendsto (fun n ↦ ∫ ω, (2 * G (r n) ω * Z ω - G (r n) ω ^ 2) ∂P.toMeasure) atTop
      (𝓝 (∫ ω, (2 * g (F.restrict ω) * Z ω - g (F.restrict ω) ^ 2) ∂P.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 3) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · have := (hGm (r := r n) fun i ↦ mem_univ _).mono cylinderEvents_le_pi le_rfl
      exact (((this.const_mul 2).mul hZ).sub (this.pow_const 2)).aestronglyMeasurable
    · have h1 : |G (r n) ω| ≤ 1 := hgb _
      have h2 := hb ω
      rw [Real.norm_eq_abs, abs_le] at *
      constructor <;> nlinarith
    · filter_upwards [hrω] with ω hω
      have : Tendsto (fun n ↦ G (r n) ω) atTop (𝓝 (g (F.restrict ω))) := by
        refine (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i ↦ ?_)
        by_cases hi : (i : I) = u
        · simpa [hi] using hω
        · simp [hi]
      exact ((this.const_mul 2).mul_const _).sub (this.pow 2)
  have hF : ∀ᶠ s in 𝓝[<] u, s < u ∧ ∀ i : F, (if (i : I) = u then s else i) ∈ Iic s := by
    refine eventually_mem_nhdsWithin.and (eventually_all.2 fun i ↦ ?_)
    by_cases hi : (i : I) = u
    · simp [hi]
    · simp only [hi, ite_false, mem_Iic]
      exact mem_nhdsWithin_of_mem_nhds
        (Ici_mem_nhds (lt_of_le_of_ne (hFS i.2) hi))
  obtain ⟨n, ⟨hn, hnF⟩, hns⟩ := ((hr.eventually hF).and
    (hscore.eventually_const_lt (sub_lt_self _ (half_pos hε)))).exists
  refine ⟨r n, hn, ?_⟩
  have := integral_test_le_forecast (P := P.toMeasure) cylinderEvents_le_pi hZ hb (hGm hnF)
    ⟨1, fun ω ↦ hgb _⟩
  linarith

end Coordinates

end MathFinLib
