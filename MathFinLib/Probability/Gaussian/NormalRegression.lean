/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia
-/
module

public import MathFinLib.Probability.Gaussian.GaussianShift
public import MathFinLib.Probability.Gaussian.MonotoneStein
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Regressing a normal signal on a transform of it plus normal noise

Let `V, U ~ N(0, 1)` be independent and let `Y = φ(V) + U` for a Borel function `φ`. A Borel `p`
with `p(Y) = E[V | Y]` is a regression function of `V` on `Y`. This file proves two facts about it
that hold for every Borel `φ`, with no monotonicity or growth condition on `φ`:

* `p` grows at most linearly, `|p y| ≤ |y| + C` for almost every `y`;
* the error `V − p(Y)` satisfies `0 ≤ E[(ψ(V) − Y)(V − p(Y))]`, for every monotone `ψ` that makes
  `ψ(V) − Y` square integrable.

For the growth bound, split the posterior mean of `|V|` at `t = |y| + R`, where `|φ(V)| ≤ R` has
positive probability. The part below `t` contributes at most `t`. Above it, the Gaussian tail
moment `2ϕ(t)` is at most a constant times the density of `Y` at `y`. For the second fact, take
`m = p(Y)` in `(V − m)(ψ(V) − ψ(m)) ≥ 0` and remove the functions of `Y`, to which the error is
orthogonal.

## Main definitions

* `IsNormalRegression φ p`: `p(Y)` is square integrable and `V − p(Y)` is orthogonal to every square
  integrable function of `Y`, for `Y = φ(V) + U` on the product of two standard normal laws.

## Main results

* `isNormalRegression_iff_condExp`: on any probability space with a standard normal pair `(V, U)`,
  `IsNormalRegression φ p` says `p(Y) = E[V | Y]` almost surely.
* `IsNormalRegression.exists_growth`: `|p y| ≤ |y| + C` for almost every `y`.
* `IsNormalRegression.integral_mul_nonneg`: `0 ≤ E[(ψ(V) − Y)(V − p(Y))]` for monotone `ψ`.

## Implementation notes

`IsNormalRegression` states `p(Y) = E[V | Y]` through its projection property, because that form
passes to another probability space by a change of variables. `isNormalRegression_iff_condExp` is
the bridge to Mathlib's `condExp`.

## References

* [P. K. Monteiro and R. Tourky, *The One-Period Gaussian Kyle Model Has Exactly One
  Equilibrium*][MonteiroTourky2026], Lemma 2.3, which proves that `p(x + U)` is integrable
  without the growth bound

## Tags

regression function, posterior mean, Gaussian noise, conditional expectation, association
inequality, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

local notation "γ" => gaussianReal 0 1
local notation "ρ" => gaussianPDFReal 0 1

/-- The tail first moment of `|V|` on both sides: `E[|V|; |V| > t] = 2ϕ(t)` for `t ≥ 0`. -/
lemma setLIntegral_abs_gaussianReal (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ v in {v : ℝ | t < |v|}, ENNReal.ofReal |v| ∂γ = 2 * ENNReal.ofReal (ρ t) := by
  have hρ : Measurable ρ := measurable_gaussianPDFReal _ _
  have hset : {v : ℝ | t < |v|} = Ioi t ∪ Iio (-t) := by
    ext v; simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, mem_Iio]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  have h1 : ∫⁻ v in Ioi t, ENNReal.ofReal (ρ v) * ENNReal.ofReal |v| = ENNReal.ofReal (ρ t) := by
    rw [← lintegral_Ioi_mul_gaussianPDFReal ht]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv : t < v := hv
    simp only [abs_of_pos (ht.trans_lt hv)]
    rw [mul_comm, ENNReal.ofReal_mul (ht.trans hv.le)]
  have h2 : ∫⁻ v in Iio (-t), ENNReal.ofReal (ρ v) * ENNReal.ofReal |v|
      = ENNReal.ofReal (ρ t) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
        (measurableSet_Iio (a := -t))
        (f := fun x ↦ ENNReal.ofReal (ρ x) * ENNReal.ofReal |x|) (by fun_prop)
    simp only [gaussianPDFReal_zero_one_neg, abs_neg, neg_preimage, neg_Iio, neg_neg] at this
    rw [← this, h1]
  have hm : MeasurableSet {v : ℝ | t < |v|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop) hm,
    hset, lintegral_union measurableSet_Iio (by
      rw [Set.disjoint_left]; intro a (ha : t < a) (hb : a < -t); linarith)]
  simp only [Pi.mul_apply, gaussianPDF]
  rw [h1, h2, two_mul]

/-- The posterior mean of `|V|` given `Y = y` is at most `|y| + C`, written without dividing by the
density of `Y`. -/
lemma exists_lintegral_abs_mul_gaussianPDFReal_le {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
    ∫⁻ v, ENNReal.ofReal |v| * ENNReal.ofReal (ρ (y - φ v)) ∂γ
      ≤ ENNReal.ofReal (|y| + C) * ∫⁻ v, ENNReal.ofReal (ρ (y - φ v)) ∂γ := by
  have hρ : Measurable ρ := measurable_gaussianPDFReal _ _
  have hanti {x y : ℝ} (h : |x| ≤ |y|) : ρ y ≤ ρ x := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [sq_le_sq.2 h])) (by positivity)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 0 < γ {v | |φ v| ≤ R} := by
    by_contra! h
    have h0 : γ (⋃ R : ℕ, {v | |φ v| ≤ R}) = 0 :=
      measure_iUnion_null fun R ↦ nonpos_iff_eq_zero.1 (h R)
    rw [show (⋃ R : ℕ, {v | |φ v| ≤ R}) = univ from
      eq_univ_of_forall fun v ↦ mem_iUnion.2 (exists_nat_ge |φ v|)] at h0
    simp at h0
  set r : ℝ := (γ).real {v | |φ v| ≤ R} with hr
  have hr0 : 0 < r := ENNReal.toReal_pos hR.ne' (measure_ne_top _ _)
  have hρ0 : 0 ≤ ρ 0 := gaussianPDFReal_nonneg _ _ _
  refine ⟨R + 2 * ρ 0 / r, by positivity, fun y ↦ ?_⟩
  set t : ℝ := |y| + R with ht
  have ht0 : 0 ≤ t := by positivity
  set q := ∫⁻ v, ENNReal.ofReal (ρ (y - φ v)) ∂γ with hq
  have hlow : ENNReal.ofReal (ρ t) * ENNReal.ofReal r ≤ q := by
    have hm : MeasurableSet {v | |φ v| ≤ R} := measurableSet_le (by fun_prop) measurable_const
    rw [hr, ofReal_measureReal, ← setLIntegral_const]
    refine (setLIntegral_mono' hm fun v (hv : |φ v| ≤ R) ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    exact ENNReal.ofReal_le_ofReal (hanti
      (((abs_sub _ _).trans (by rw [ht]; gcongr)).trans (le_abs_self t)))
  have hm : MeasurableSet {v : ℝ | t < |v|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  calc ∫⁻ v, ENNReal.ofReal |v| * ENNReal.ofReal (ρ (y - φ v)) ∂γ
      ≤ ∫⁻ v, (ENNReal.ofReal t * ENNReal.ofReal (ρ (y - φ v)) +
          {v : ℝ | t < |v|}.indicator (fun v ↦ ENNReal.ofReal |v|) v *
            ENNReal.ofReal (ρ 0)) ∂γ := by
        refine lintegral_mono fun v ↦ ?_
        by_cases h : t < |v|
        · rw [indicator_of_mem (by exact h)]
          refine le_add_left ?_
          gcongr
          exact hanti (by simp)
        · refine le_add_right ?_
          gcongr; exact not_lt.1 h
    _ = ENNReal.ofReal t * q + 2 * ENNReal.ofReal (ρ t) * ENNReal.ofReal (ρ 0) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_mul_const _ (Measurable.indicator (by fun_prop) hm), lintegral_indicator hm,
          setLIntegral_abs_gaussianReal t ht0]
    _ ≤ ENNReal.ofReal t * q + ENNReal.ofReal (2 * ρ 0 / r) * q := by
        refine add_le_add le_rfl ?_
        calc 2 * ENNReal.ofReal (ρ t) * ENNReal.ofReal (ρ 0)
            = ENNReal.ofReal (2 * ρ 0 / r) * (ENNReal.ofReal (ρ t) * ENNReal.ofReal r) := by
              have := gaussianPDFReal_nonneg 0 1 t
              rw [← ENNReal.ofReal_mul this, ← ENNReal.ofReal_mul (by positivity),
                show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp
          _ ≤ _ := by gcongr
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add ht0 (by positivity), ht, add_assoc]

local notation "ν" => Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

/-- The first coordinate of a standard normal pair is square integrable. -/
lemma memLp_fst_prod_gaussianReal : MemLp (fun z : ℝ × ℝ ↦ z.1) 2 ν :=
  (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst

/-- The second coordinate of a standard normal pair is square integrable. -/
lemma memLp_snd_prod_gaussianReal : MemLp (fun z : ℝ × ℝ ↦ z.2) 2 ν :=
  (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd

/-- `p` is a regression function of `V` on `Y = φ(V) + U`, for independent `V, U ~ N(0, 1)`: `p(Y)`
is square integrable and the error `V − p(Y)` is orthogonal to every square integrable `k(Y)`. This
is the projection form of `p(Y) = E[V | Y]`; see `isNormalRegression_iff_condExp`. -/
structure IsNormalRegression (φ p : ℝ → ℝ) : Prop where
  measurable_signal : Measurable φ
  measurable : Measurable p
  memLp : MemLp (fun z : ℝ × ℝ ↦ p (φ z.1 + z.2)) 2 ν
  integral_mul_eq_zero (k : ℝ → ℝ) : Measurable k →
    MemLp (fun z : ℝ × ℝ ↦ k (φ z.1 + z.2)) 2 ν →
      ∫ z, k (φ z.1 + z.2) * (z.1 - p (φ z.1 + z.2)) ∂ν = 0

variable {φ p : ℝ → ℝ}

/-- **The bridge to conditional expectation.** Let `(V, U)` be a standard normal pair on any
probability space. Then `IsNormalRegression φ p` holds if and only if
`p(φ(V) + U) = E[V | φ(V) + U]` almost surely. -/
theorem isNormalRegression_iff_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V U : Ω → ℝ} (hV : Measurable V) (hU : Measurable U)
    (hlaw : μ.map (fun ω ↦ (V ω, U ω)) = ν) (hφ : Measurable φ) (hp : Measurable p) :
    IsNormalRegression φ p ↔ (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ]
      μ[V | MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance] := by
  have hZ : Measurable fun ω ↦ (V ω, U ω) := by fun_prop
  have hY : Measurable fun ω ↦ φ (V ω) + U ω := by fun_prop
  have hL {g : ℝ × ℝ → ℝ} (hg : Measurable g) : MemLp g 2 ν ↔ MemLp (fun ω ↦ g (V ω, U ω)) 2 μ := by
    rw [← hlaw, memLp_map_measure_iff hg.aestronglyMeasurable hZ.aemeasurable]; rfl
  have hI {g : ℝ × ℝ → ℝ} (hg : Measurable g) : ∫ z, g z ∂ν = ∫ ω, g (V ω, U ω) ∂μ := by
    rw [← hlaw, integral_map hZ.aemeasurable hg.aestronglyMeasurable]
  have hV2 : MemLp V 2 μ := (hL measurable_fst).1 memLp_fst_prod_gaussianReal
  constructor
  · rintro ⟨-, -, hL2, horth⟩
    have hP2 : MemLp (fun ω ↦ p (φ (V ω) + U ω)) 2 μ := (hL (by fun_prop)).1 hL2
    refine ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le (hV2.integrable one_le_two)
      (fun _ _ _ ↦ (hP2.integrable one_le_two).integrableOn) ?_
      (hp.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable
    rintro _ ⟨B, hB, rfl⟩ -
    have hk : Measurable (B.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hB
    have h := horth _ hk (MemLp.of_bound (hk.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ (norm_indicator_le_norm_self _ _).trans (by simp)))
    rw [hI (by fun_prop)] at h
    have e (ω : Ω) : B.indicator (1 : ℝ → ℝ) (φ (V ω) + U ω) * (V ω - p (φ (V ω) + U ω))
        = ((fun ω ↦ φ (V ω) + U ω) ⁻¹' B).indicator (fun ω ↦ V ω - p (φ (V ω) + U ω)) ω := by
      by_cases hω : φ (V ω) + U ω ∈ B <;> simp [indicator, hω]
    simp only [e] at h
    rw [integral_indicator (hY hB), integral_sub (hV2.integrable one_le_two).integrableOn
      (hP2.integrable one_le_two).integrableOn] at h
    linarith
  · intro heff
    have hP2 : MemLp (fun ω ↦ p (φ (V ω) + U ω)) 2 μ :=
      (memLp_congr_ae heff).2 (hV2.condExp one_le_two)
    refine ⟨hφ, hp, (hL (by fun_prop)).2 hP2, fun k hk hkL ↦ ?_⟩
    have hK2 : MemLp (fun ω ↦ k (φ (V ω) + U ω)) 2 μ := (hL (by fun_prop)).1 hkL
    have iKV : Integrable (fun ω ↦ k (φ (V ω) + U ω) * V ω) μ := hK2.integrable_mul hV2
    have iKP : Integrable (fun ω ↦ k (φ (V ω) + U ω) * p (φ (V ω) + U ω)) μ :=
      hK2.integrable_mul hP2
    have e : ∫ ω, k (φ (V ω) + U ω) * V ω ∂μ
        = ∫ ω, k (φ (V ω) + U ω) * p (φ (V ω) + U ω) ∂μ := by
      rw [← integral_condExp hY.comap_le]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        (hk.comp (comap_measurable _)).stronglyMeasurable iKV (hV2.integrable one_le_two),
        heff] with ω h h'
      exact h.trans (by rw [Pi.mul_apply, h']; rfl)
    rw [hI (by fun_prop)]
    simp only [mul_sub]
    rw [integral_sub iKV iKP, e, sub_self]

/-- The posterior bound, integrated over the event `Y ∈ B`. -/
lemma exists_lintegral_indicator_mul_abs_le (hφ : Measurable φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Set ℝ, MeasurableSet B →
    ∫⁻ z, B.indicator 1 (φ z.1 + z.2) * ENNReal.ofReal |z.1| ∂ν
      ≤ ∫⁻ z, B.indicator 1 (φ z.1 + z.2) * ENNReal.ofReal (|φ z.1 + z.2| + C) ∂ν := by
  have hρ : Measurable ρ := measurable_gaussianPDFReal _ _
  obtain ⟨C, hC, h⟩ := exists_lintegral_abs_mul_gaussianPDFReal_le hφ
  refine ⟨C, hC, fun B hB ↦ ?_⟩
  have hI : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  have e1 : ∀ v, ∫⁻ u, B.indicator 1 (φ v + u) * ENNReal.ofReal |v| ∂γ
      = ∫⁻ y, B.indicator 1 y * ENNReal.ofReal |v| * ENNReal.ofReal (ρ (y - φ v)) := fun v ↦
    lintegral_comp_add_gaussianReal (φ v) (G := fun y ↦ B.indicator 1 y * ENNReal.ofReal |v|)
      (by fun_prop)
  have e2 : ∀ v, ∫⁻ u, B.indicator 1 (φ v + u) * ENNReal.ofReal (|φ v + u| + C) ∂γ
      = ∫⁻ y, B.indicator 1 y * ENNReal.ofReal (|y| + C) * ENNReal.ofReal (ρ (y - φ v)) := fun v ↦
    lintegral_comp_add_gaussianReal (φ v) (G := fun y ↦ B.indicator 1 y * ENNReal.ofReal (|y| + C))
      (by fun_prop)
  simp only [e1, e2]
  rw [lintegral_lintegral_swap (f := fun v y ↦ B.indicator 1 y * ENNReal.ofReal |v| *
      ENNReal.ofReal (ρ (y - φ v))) (by fun_prop),
    lintegral_lintegral_swap (f := fun v y ↦ B.indicator 1 y * ENNReal.ofReal (|y| + C) *
      ENNReal.ofReal (ρ (y - φ v))) (by fun_prop)]
  refine lintegral_mono fun y ↦ ?_
  simp only [mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop)]
  gcongr
  exact h y

/-- **A regression function grows at most linearly**: `|p y| ≤ |y| + C` for almost every `y`. -/
theorem IsNormalRegression.exists_growth (hreg : IsNormalRegression φ p) :
    ∃ C : ℝ, ∀ᵐ y, |p y| ≤ |y| + C := by
  obtain ⟨hφ, hp, hL2, horth⟩ := hreg
  obtain ⟨C, hC, h⟩ := exists_lintegral_indicator_mul_abs_le hφ
  refine ⟨C, ?_⟩
  have key : ∀ N : ℕ, ∀ᵐ y, ¬ (|y| + C < |p y| ∧ |y| ≤ N) := by
    intro N
    set B : Set ℝ := {y | |y| + C < |p y| ∧ |y| ≤ N} with hBdef
    have hB : MeasurableSet B :=
      (measurableSet_lt (f := fun y ↦ |y| + C) (g := fun y ↦ |p y|) (by fun_prop)
        (by fun_prop)).inter
        (measurableSet_le (f := fun y : ℝ ↦ |y|) (by fun_prop) measurable_const)
    have hY : Measurable fun z : ℝ × ℝ ↦ φ z.1 + z.2 := by fun_prop
    set S : Set (ℝ × ℝ) := (fun z : ℝ × ℝ ↦ φ z.1 + z.2) ⁻¹' B with hS
    have hSm : MeasurableSet S := hY hB
    let k : ℝ → ℝ := B.indicator fun y ↦ if 0 ≤ p y then 1 else -1
    have hsg : Measurable fun y ↦ if 0 ≤ p y then (1 : ℝ) else -1 :=
      Measurable.ite (measurableSet_le measurable_const hp) measurable_const measurable_const
    have hk : Measurable k := hsg.indicator hB
    have hkb : ∀ y, |k y| ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ B
      · simp only [k, indicator_of_mem hy]
        split_ifs <;> simp
      · simp [k, indicator_of_notMem hy]
    have hkL : MemLp (fun z : ℝ × ℝ ↦ k (φ z.1 + z.2)) 2 ν :=
      MemLp.of_bound (hk.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ hkb _)
    have i1 : Integrable (fun z : ℝ × ℝ ↦ k (φ z.1 + z.2) * z.1) ν :=
      hkL.integrable_mul memLp_fst_prod_gaussianReal
    have i2 : Integrable (fun z : ℝ × ℝ ↦ k (φ z.1 + z.2) * p (φ z.1 + z.2)) ν :=
      hkL.integrable_mul hL2
    have h0 := horth k hk hkL
    simp_rw [mul_sub] at h0
    rw [integral_sub i1 i2, sub_eq_zero] at h0
    have iV : Integrable (fun z : ℝ × ℝ ↦ |z.1|) ν :=
      (memLp_fst_prod_gaussianReal.integrable one_le_two).abs
    have iP : Integrable (fun z : ℝ × ℝ ↦ |p (φ z.1 + z.2)|) ν := (hL2.integrable one_le_two).abs
    have hkp : (fun z : ℝ × ℝ ↦ k (φ z.1 + z.2) * p (φ z.1 + z.2))
        = S.indicator fun z ↦ |p (φ z.1 + z.2)| := by
      ext z
      by_cases hz : φ z.1 + z.2 ∈ B
      · rw [indicator_of_mem (show z ∈ S from hz)]; simp only [k, indicator_of_mem hz]
        split_ifs with h
        · rw [abs_of_nonneg h, one_mul]
        · rw [abs_of_neg (not_le.1 h), neg_one_mul]
      · rw [indicator_of_notMem (show z ∉ S from hz)]; simp [k, indicator_of_notMem hz]
    have hle1 : ∫ z in S, |p (φ z.1 + z.2)| ∂ν ≤ ∫ z in S, |z.1| ∂ν := by
      rw [← integral_indicator hSm, ← hkp, ← h0, ← integral_indicator hSm]
      refine integral_mono i1 (iV.indicator hSm) fun z ↦ ?_
      by_cases hz : φ z.1 + z.2 ∈ B
      · rw [indicator_of_mem (show z ∈ S from hz)]
        calc k (φ z.1 + z.2) * z.1 ≤ |k (φ z.1 + z.2)| * |z.1| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ 1 * |z.1| := by gcongr; exact hkb _
          _ = _ := one_mul _
      · rw [indicator_of_notMem (show z ∉ S from hz)]; simp [k, indicator_of_notMem hz]
    have iY : IntegrableOn (fun z : ℝ × ℝ ↦ |φ z.1 + z.2| + C) S ν := by
      refine Measure.integrableOn_of_bounded (M := N + C) (measure_ne_top _ _) (by fun_prop) ?_
      refine (ae_restrict_iff' hSm).2 (ae_of_all _ fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have : |φ z.1 + z.2| ≤ N := hz.2
      linarith
    have hle2 : ∫ z in S, |z.1| ∂ν ≤ ∫ z in S, (|φ z.1 + z.2| + C) ∂ν := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) (by fun_prop),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) (by fun_prop)]
      refine ENNReal.toReal_mono iY.lintegral_lt_top.ne ?_
      have hh := h B hB
      have conv : ∀ G : ℝ × ℝ → ℝ≥0∞, ∫⁻ z, B.indicator 1 (φ z.1 + z.2) * G z ∂ν
          = ∫⁻ z in S, G z ∂ν := fun G ↦ by
        rw [← lintegral_indicator hSm]
        congr 1 with z
        by_cases hz : φ z.1 + z.2 ∈ B
        · rw [indicator_of_mem (show z ∈ S from hz), indicator_of_mem hz]; simp
        · rw [indicator_of_notMem (show z ∉ S from hz), indicator_of_notMem hz]; simp
      rwa [conv, conv] at hh
    have hzero : ∫ z in S, (|p (φ z.1 + z.2)| - (|φ z.1 + z.2| + C)) ∂ν = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg hSm fun z hz ↦ (sub_pos.2 hz.1).le)
      rw [integral_sub iP.integrableOn iY]; linarith
    have hν : ν S = 0 := by
      rw [setIntegral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hSm).2 (ae_of_all _ fun z hz ↦ (sub_pos.2 hz.1).le))
        (iP.integrableOn.sub iY)] at hzero
      have := (ae_restrict_iff' hSm).1 hzero
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 this)
      simp only [mem_ofPred_eq, not_forall]
      exact ⟨hz, (sub_pos.2 hz.1).ne'⟩
    have h3 : ∀ᵐ z ∂ν, z ∉ S := measure_eq_zero_iff_ae_notMem.1 hν
    obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod h3).exists
    exact ae_of_ae_comp_add_gaussianReal one_ne_zero (x := φ v) (q := fun y ↦ y ∉ B) hv
  filter_upwards [ae_all_iff.2 key] with y hy
  by_contra hlt
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  exact hy N ⟨not_le.1 hlt, hN⟩

/-- **The regression error is associated with the signal.** For a monotone `ψ` with `ψ(V) − Y`
square integrable, `0 ≤ E[(ψ(V) − Y)(V − p(Y))]`. -/
theorem IsNormalRegression.integral_mul_nonneg (hreg : IsNormalRegression φ p)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψL : MemLp (fun z : ℝ × ℝ ↦ ψ z.1 - (φ z.1 + z.2)) 2 ν) :
    0 ≤ ∫ z, (ψ z.1 - (φ z.1 + z.2)) * (z.1 - p (φ z.1 + z.2)) ∂ν := by
  obtain ⟨hφ, hp, hL2, horth⟩ := hreg
  have hY : Measurable fun z : ℝ × ℝ ↦ φ z.1 + z.2 := by fun_prop
  have hψm : Measurable ψ := hψ.measurable
  have hD : MemLp (fun z : ℝ × ℝ ↦ z.1 - p (φ z.1 + z.2)) 2 ν := memLp_fst_prod_gaussianReal.sub hL2
  have iZ : Integrable (fun z : ℝ × ℝ ↦ (ψ z.1 - (φ z.1 + z.2)) * (z.1 - p (φ z.1 + z.2))) ν :=
    hψL.integrable_mul hD
  let B : ℕ → Set ℝ := fun N ↦ {y | |y| + |ψ (p y)| ≤ N}
  have hB : ∀ N, MeasurableSet (B N) := fun N ↦
    measurableSet_le (f := fun y ↦ |y| + |ψ (p y)|) (by fun_prop) measurable_const
  let S : ℕ → Set (ℝ × ℝ) := fun N ↦ (fun z : ℝ × ℝ ↦ φ z.1 + z.2) ⁻¹' B N
  have hS : ∀ N, MeasurableSet (S N) := fun N ↦ hY (hB N)
  have hlim := tendsto_integral_of_dominated_convergence (μ := Measure.prod γ γ)
    (F := fun N ↦ (S N).indicator
      fun z : ℝ × ℝ ↦ (ψ z.1 - (φ z.1 + z.2)) * (z.1 - p (φ z.1 + z.2)))
    (f := fun z : ℝ × ℝ ↦ (ψ z.1 - (φ z.1 + z.2)) * (z.1 - p (φ z.1 + z.2)))
    (fun z ↦ ‖(ψ z.1 - (φ z.1 + z.2)) * (z.1 - p (φ z.1 + z.2))‖)
    (fun N ↦ iZ.aestronglyMeasurable.indicator (hS N)) iZ.norm
    (fun N ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _) (ae_of_all _ fun z ↦ by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|φ z.1 + z.2| + |ψ (p (φ z.1 + z.2))|)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [indicator_of_mem]
      exact hN₀.trans (Nat.cast_le.2 hN))
  refine ge_of_tendsto' hlim fun N ↦ ?_
  let k : ℝ → ℝ := (B N).indicator fun y ↦ ψ (p y) - y
  have hk : Measurable k := Measurable.indicator (by fun_prop) (hB N)
  have hkL : MemLp (fun z : ℝ × ℝ ↦ k (φ z.1 + z.2)) 2 ν := by
    refine MemLp.of_bound (hk.comp hY).aestronglyMeasurable N (ae_of_all _ fun z ↦ ?_)
    by_cases hz : φ z.1 + z.2 ∈ B N
    · simp only [k, indicator_of_mem hz, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by rw [add_comm]; exact hz)
    · simp [k, indicator_of_notMem hz]
  refine (horth k hk hkL).symm.le.trans
    (integral_mono (hkL.integrable_mul hD) (iZ.indicator (hS N)) fun z ↦ ?_)
  by_cases hz : φ z.1 + z.2 ∈ B N
  · simp only [k, indicator_of_mem hz, indicator_of_mem (show z ∈ S N from hz)]
    have h1 : 0 ≤ (ψ z.1 - ψ (p (φ z.1 + z.2))) * (z.1 - p (φ z.1 + z.2)) :=
      (hψ.monovary monotone_id).sub_mul_sub_nonneg _ _
    linarith
  · simp [k, indicator_of_notMem hz, indicator_of_notMem (show z ∉ S N from hz)]

end MathFinLib
