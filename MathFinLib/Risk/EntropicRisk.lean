/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Choice.Utility.CertaintyEquivalent
public import MathFinLib.Probability.Laws.Entropy.Bounds
public import MathFinLib.Risk.Coherent
public import MathFinLib.Risk.ConvexRepresentation
public import MathFinLib.Risk.LawInvariance
public import MathFinLib.Risk.UtilityDerivation
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Moments.MGFAnalytic

import MathFinLib.Probability.Laws.DonskerVaradhan

/-!
# Entropic risk: the certainty equivalent of exponential utility

The **entropic risk measure** of a loss `X` with risk aversion `γ > 0` is
`ρ_γ(X) = γ⁻¹ log E[exp (γ X)]`. It is the cash amount an agent with exponential utility
`u(x) = −exp (−γ x)` is indifferent to paying instead of bearing the loss: the position `−X` is
acceptable under `u` at wealth `0` exactly when `ρ_γ(X) ≤ 0` (`acceptableUnderUtility_exp_iff`).
This is the joint of the choice limb with the risk limb: the acceptance set of `UtilityDerivation`,
for the exponential utility, is the acceptance set of the entropic risk measure.

The entropic risk measure is the standard example of a **convex risk measure that is not coherent**
(`isConvexRiskMeasure_entropicRisk`, `not_isCoherentRiskMeasure_entropicRisk`): convexity is Hölder
(weighted AM-GM under the expectation), and positive homogeneity fails because `ρ_γ(c X)` is the
entropic risk at aversion `c γ`, not `c ρ_γ(X)`. It is law invariant
(`isLawInvariant_entropicRisk`).

For a Gaussian loss `N(m, v)` the Gaussian moment generating function gives the closed form
`ρ_γ(X) = m + γ v / 2` (`entropicRisk_gaussianReal`): the mean plus a risk premium proportional to
the variance. For a Gaussian position `X ~ N(m, v)`, whose loss is `−X`, that is `−m + γ v / 2`
(`entropicRisk_neg_gaussianReal`).

The **dual representation** is the Gibbs variational principle: the entropic risk is the supremum
over the probability measures `Q` of finite relative entropy `H(Q | P)` (Mathlib's `klDiv`)
under which `X` is integrable of `E_Q[X] − γ⁻¹ H(Q | P)`, and the supremum is attained at the
Esscher tilt `dQ/dP ∝ exp (γ X)` when `X` is integrable under it (`isGreatest_entropicRisk_dual`).
The inequality is Gibbs' inequality for the relative entropy of `Q` against the tilt.

On the essentially bounded losses of a probability space this is the representation of a convex
risk measure with its **least penalty** (`convexRisk_representation`): the entropic risk is
represented by the penalty `H(Q | P) / γ` (`isRepresentedByPenalty_entropicRisk`), so it is a convex
risk measure with the Fatou property, and no smaller penalty represents it
(`leastPenalty_entropicRisk`). The minimality is the Donsker–Varadhan formula for the relative
entropy.

The convexity statement `isConvexRiskMeasure_entropicRisk` for all integrable losses and the
acceptance statement are made on a finite state space with a probability
measure, where every loss is integrable and `exp (γ X)` is too: on a general space `E[exp (γ X)]`
may be infinite, which Lean's Bochner integral reads as `0`, so convexity on all integrable
losses would be a statement about that junk value. The acceptance statement is made
against `acceptableUnderUtility`, which works on finite weights `p i = P {i}`.

## Main definitions

* `entropicRisk`: `ρ_γ(X) = γ⁻¹ log E[exp (γ X)]`.

## Main results

* `isConvexRiskMeasure_entropicRisk`: on a finite probability space, `ρ_γ` is a convex risk measure.
* `not_isCoherentRiskMeasure_entropicRisk`: it is not coherent: positive homogeneity fails on a
  fair coin.
* `acceptableUnderUtility_exp_iff`: the position `−L` is acceptable under exponential utility at
  wealth `0` iff `ρ_γ(L) ≤ 0`.
* `entropicRisk_le_entropicRisk_iff`, `entropicRisk_smul`, `entropicRisk_add_eq_tilted`:
  comparison through exponential moments, scaling against risk aversion, and additivity under
  the tilt.
* `tendsto_entropicRisk_zero`: for a loss with exponential moments of both signs, the
  zero-risk-aversion limit is the expectation.
* `isLawInvariant_entropicRisk`: `ρ_γ` depends on the loss only through its law.
* `entropicRisk_gaussianReal`, `entropicRisk_neg_gaussianReal`: `ρ_γ(X) = m + γ v / 2` for a loss
  `X ~ N(m, v)`, and `−m + γ v / 2` for a position.
* `certaintyEquivalent_caraUtility_eq_neg_entropicRisk`: the CARA certainty equivalent of a
  position `X` is `−ρ_a(−X)`.
* `integral_sub_inv_mul_klDiv_le_entropicRisk`, `isGreatest_entropicRisk_dual`: the dual
  representation `ρ_γ(X) = max_Q (E_Q[X] − γ⁻¹ H(Q | P))`.
* `entropicRisk_sub_dual_eq_klDiv_tilted`: the Gibbs gap equals relative entropy against the tilt,
  divided by risk aversion.
* `isRepresentedByPenalty_entropicRisk`, `leastPenalty_entropicRisk`: on bounded losses the entropic
  risk is represented by the penalty `H(Q | P) / γ`, and this is its least penalty.

## References

* [H. Föllmer and A. Schied, *Convex measures of risk and trading constraints*][FollmerSchied2002]
* [J. W. Pratt, *Risk aversion in the small and in the large*][Pratt1964]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete
  Time*][FollmerSchied], §4.9 and Theorem 4.33
* [M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, IV*][DonskerVaradhan1983]

## Tags

entropic risk, certainty equivalent, exponential utility, convex risk measure, acceptance set,
Hölder inequality, Gibbs variational principle, relative entropy, Gaussian, MSC 91G70, MSC 91B16,
JEL G32, JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped Topology

/-- The **entropic risk** of a loss `X` at risk aversion `γ`: `γ⁻¹ log E[exp (γ X)]`. -/
noncomputable def entropicRisk {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (γ : ℝ) : ℝ :=
  γ⁻¹ * log (∫ ω, exp (γ * X ω) ∂P)

/-- Two entropic risks at the same positive risk aversion compare as their exponential
moments. -/
theorem entropicRisk_le_entropicRisk_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NeZero P] {X Y : Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hX : Integrable (fun ω ↦ exp (γ * X ω)) P) (hY : Integrable (fun ω ↦ exp (γ * Y ω)) P) :
    entropicRisk X P γ ≤ entropicRisk Y P γ ↔
      ∫ ω, exp (γ * X ω) ∂P ≤ ∫ ω, exp (γ * Y ω) ∂P :=
  (mul_le_mul_iff_right₀ (inv_pos.2 hγ)).trans
    (log_le_log_iff (integral_exp_pos hX) (integral_exp_pos hY))

/-- Scaling the loss by `a ≠ 0` scales the risk by `a` and multiplies the risk aversion by
`a`. -/
theorem entropicRisk_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a γ : ℝ}
    (ha : a ≠ 0) (X : Ω → ℝ) :
    entropicRisk (a • X) P γ = a * entropicRisk X P (a * γ) := by
  have he (ω : Ω) : γ * (a • X) ω = a * γ * X ω := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [entropicRisk, he]
  field_simp

/-- Changing from the physical law to the tilt of a loss splits the entropic risk of
a sum into the original loss's risk and the additional loss's risk under the tilt. -/
theorem entropicRisk_add_eq_tilted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {γ : ℝ}
    (hX : Integrable (fun ω ↦ exp (γ * X ω)) P)
    (hXY : Integrable (fun ω ↦ exp (γ * (X + Y) ω)) P) :
    entropicRisk (X + Y) P γ = entropicRisk X P γ +
      entropicRisk Y (P.tilted fun ω ↦ γ * X ω) γ := by
  have hZ := integral_exp_pos hX
  have hZY := integral_exp_pos hXY
  simp only [entropicRisk]
  rw [integral_exp_tilted]
  have he (ω : Ω) : ((fun ν ↦ γ * X ν) + fun ν ↦ γ * Y ν) ω = γ * (X + Y) ω := by
    simp only [Pi.add_apply, mul_add]
  simp only [he, log_div hZY.ne' hZ.ne']
  ring

/-- The entropic risk of a loss with exponential moments of both signs tends to the expectation as
risk aversion decreases to zero. -/
theorem tendsto_entropicRisk_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {H : Ω → ℝ} (hi : 0 ∈ interior (integrableExpSet H Q)) :
    Filter.Tendsto (fun γ ↦ entropicRisk H Q γ) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂Q)) := by
  have h := (analyticAt_cgf hi).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero hi, probReal_univ, div_one] at h
  have hzero : cgf H Q 0 = 0 := by simp
  have ht := h.tendsto_slope_zero_right
  simp only [zero_add, smul_eq_mul, hzero, sub_zero] at ht
  simpa only [cgf, mgf, entropicRisk] using ht

/-- On a finite probability space the entropic risk tends to the expectation as risk aversion
decreases to zero. -/
theorem tendsto_entropicRisk_zero_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] (H : Ω → ℝ) :
    Filter.Tendsto (fun γ ↦ entropicRisk H Q γ) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂Q)) :=
  tendsto_entropicRisk_zero (by
    simp [show integrableExpSet H Q = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite])

/-- **Entropic risk is law invariant**: `E[exp (γ X)]` is an integral against the law of `X`. -/
theorem isLawInvariant_entropicRisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ) :
    IsLawInvariant P fun X ↦ entropicRisk X P γ := by
  have key {X : Ω → ℝ} (hX : AEMeasurable X P) :
      ∫ ω, exp (γ * X ω) ∂P = ∫ x, exp (γ * x) ∂(P.map X) :=
    (integral_map (f := fun x ↦ exp (γ * x)) hX
      (Continuous.aestronglyMeasurable (by fun_prop))).symm
  intro X Y hX hY h
  simp only [entropicRisk, key hX, key hY, h]

/-- The weighted AM-GM step of the Hölder inequality, normalised by `A` and `B`. -/
lemma rpow_mul_rpow_le {A B s t a b : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    s ^ a * t ^ b ≤ A ^ a * B ^ b * (a * (s / A) + b * (t / B)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted ha hb (div_pos hs hA).le (div_pos ht hB).le hab
  rw [Real.div_rpow hs.le hA.le, Real.div_rpow ht.le hB.le] at h
  have hA' := Real.rpow_pos_of_pos hA a
  have hB' := Real.rpow_pos_of_pos hB b
  calc s ^ a * t ^ b = A ^ a * B ^ b * (s ^ a / A ^ a * (t ^ b / B ^ b)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

section Finite

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {P : Measure ι} [IsProbabilityMeasure P] {γ : ℝ} {X Y : ι → ℝ}

omit [Fintype ι] in
lemma integral_exp_mul_pos (γ : ℝ) (X : ι → ℝ) [Finite ι] : 0 < ∫ ω, exp (γ * X ω) ∂P :=
  integral_exp_pos (f := fun ω ↦ γ * X ω) .of_finite

omit [Fintype ι] in
/-- Entropic risk is monotone. -/
theorem entropicRisk_mono [Finite ι] (hγ : 0 < γ) (h : X ≤ᵐ[P] Y) :
    entropicRisk X P γ ≤ entropicRisk Y P γ := by
  have := integral_mono_ae (μ := P) .of_finite .of_finite
    (h.mono fun ω hω ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hγ.le))
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (integral_exp_mul_pos γ X) this)
    (inv_nonneg.2 hγ.le)

omit [Fintype ι] in
/-- Entropic risk is cash invariant: `ρ_γ(X + m) = ρ_γ(X) + m`. -/
theorem entropicRisk_add_const [Finite ι] (hγ : 0 < γ) (X : ι → ℝ) (m : ℝ) :
    entropicRisk (fun ω ↦ X ω + m) P γ = entropicRisk X P γ + m := by
  have e (ω : ι) : exp (γ * (X ω + m)) = exp (γ * m) * exp (γ * X ω) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [entropicRisk, e, integral_const_mul]
  rw [Real.log_mul (exp_pos _).ne' (integral_exp_mul_pos γ X).ne', Real.log_exp]
  field_simp
  ring

omit [Fintype ι] in
/-- Entropic risk is convex: Hölder's inequality `E[e^{γ(aX + bY)}] ≤ E[e^{γX}]^a E[e^{γY}]^b`
under the logarithm. -/
theorem entropicRisk_convex [Finite ι] (hγ : 0 < γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (X Y : ι → ℝ) :
    entropicRisk (fun ω ↦ a * X ω + b * Y ω) P γ ≤
      a * entropicRisk X P γ + b * entropicRisk Y P γ := by
  have hA := integral_exp_mul_pos (P := P) γ X
  have hB := integral_exp_mul_pos (P := P) γ Y
  set A := ∫ ω, exp (γ * X ω) ∂P
  set B := ∫ ω, exp (γ * Y ω) ∂P
  have pt (ω : ι) : exp (γ * (a * X ω + b * Y ω)) ≤
      A ^ a * B ^ b * (a * (exp (γ * X ω) / A) + b * (exp (γ * Y ω) / B)) := by
    refine le_of_eq_of_le ?_ (rpow_mul_rpow_le hA hB (exp_pos (γ * X ω)) (exp_pos (γ * Y ω))
      ha hb hab)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hint : ∫ ω, exp (γ * (a * X ω + b * Y ω)) ∂P ≤ A ^ a * B ^ b := by
    refine (integral_mono .of_finite .of_finite pt).trans_eq ?_
    rw [integral_const_mul, integral_add .of_finite .of_finite, integral_const_mul,
      integral_const_mul, integral_div, integral_div, div_self hA.ne', div_self hB.ne']
    rw [mul_one, mul_one, hab, mul_one]
  have hl := Real.log_le_log (integral_exp_mul_pos (P := P) γ (fun ω ↦ a * X ω + b * Y ω)) hint
  rw [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
    Real.log_rpow hA, Real.log_rpow hB] at hl
  calc entropicRisk (fun ω ↦ a * X ω + b * Y ω) P γ
      ≤ γ⁻¹ * (a * log A + b * log B) :=
        mul_le_mul_of_nonneg_left hl (inv_nonneg.2 hγ.le)
    _ = a * entropicRisk X P γ + b * entropicRisk Y P γ := by simp only [entropicRisk, A, B]; ring

omit [Fintype ι] in
/-- **Entropic risk is a convex risk measure** on a finite probability space. -/
theorem isConvexRiskMeasure_entropicRisk [Finite ι] (hγ : 0 < γ) :
    IsConvexRiskMeasure P fun X ↦ entropicRisk X P γ where
  mono _ _ _ _ h := entropicRisk_mono hγ h
  add_const _ _ m := entropicRisk_add_const hγ _ m
  convexOn := ⟨fun _ _ _ _ _ _ _ _ _ ↦ .of_finite, fun X _ Y _ _ _ ha hb hab ↦
    entropicRisk_convex hγ ha hb hab X Y⟩

/-- **Acceptance under exponential utility is entropic risk at most zero.** On a finite
probability space with the weights `p i = P {i}`, the position `−L` is acceptable under the
exponential utility `u(x) = −exp (−γ x)` at wealth `0` (`acceptableUnderUtility`) exactly when
the entropic risk `ρ_γ(L)` of the loss `L` is nonpositive. -/
theorem acceptableUnderUtility_exp_iff (hγ : 0 < γ) (L : ι → ℝ) :
    acceptableUnderUtility Finset.univ (fun i ↦ P.real {i}) (fun x ↦ -exp (-γ * x)) 0 (-L) ↔
      entropicRisk L P γ ≤ 0 := by
  have hE : ∫ ω, exp (γ * L ω) ∂P = ∑ i, P.real {i} * exp (γ * L i) := by
    rw [integral_fintype .of_finite]; simp only [smul_eq_mul]
  have hpos := integral_exp_mul_pos (P := P) γ L
  have e (i : ι) : P.real {i} * -exp (-γ * (0 + (-L) i)) = -(P.real {i} * exp (γ * L i)) := by
    rw [mul_neg]; congr 3; simp only [Pi.neg_apply, zero_add]; ring
  simp only [acceptableUnderUtility, expectedUtility]
  simp only [e, Finset.sum_neg_distrib, mul_zero, Real.exp_zero, ← hE, neg_le_neg_iff]
  simp only [entropicRisk]
  generalize ∫ ω, exp (γ * L ω) ∂P = I at hpos ⊢
  have hlog : log I ≤ 0 ↔ I ≤ 1 := by simpa using Real.log_le_log_iff hpos one_pos
  rw [← hlog]
  refine ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hγ.le) h, fun h ↦ ?_⟩
  by_contra hc
  exact absurd h (not_le.2 (mul_pos (inv_pos.2 hγ) (not_le.1 hc)))

end Finite

/-- **Entropic risk is convex and not coherent.** On a fair coin, the entropic risk of the loss
`(2, 0)` is not twice that of `(1, 0)`: positive homogeneity fails for every `γ > 0`. -/
theorem not_isCoherentRiskMeasure_entropicRisk {γ : ℝ} (hγ : 0 < γ) :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P),
      ¬ IsCoherentRiskMeasure P fun X ↦ entropicRisk X P γ := by
  let p : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (2 : ENNReal)⁻¹) (by
    rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  refine ⟨p.toMeasure, inferInstance, fun h ↦ ?_⟩
  have hw (i : Fin 2) : (p.toMeasure).real {i} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    simp [p]
  have key (a b : ℝ) : entropicRisk (![a, b] : Fin 2 → ℝ) p.toMeasure γ =
      γ⁻¹ * log ((exp (γ * a) + exp (γ * b)) / 2) := by
    rw [entropicRisk, integral_fintype .of_finite]
    simp only [Fin.sum_univ_two, hw, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2; ring
  have h2 : entropicRisk (![2, 0] : Fin 2 → ℝ) p.toMeasure γ =
      2 * entropicRisk (![1, 0] : Fin 2 → ℝ) p.toMeasure γ := by
    have := h.const_mul (X := ![1, 0]) .of_finite (c := 2) (by norm_num)
    rw [show (fun ω ↦ 2 * (![1, 0] : Fin 2 → ℝ) ω) = ![2, 0] by
      ext i; fin_cases i <;> simp] at this
    exact this
  rw [key, key] at h2
  simp only [mul_zero, Real.exp_zero, mul_one] at h2
  have hu : exp (γ * 2) = exp γ * exp γ := by rw [← Real.exp_add]; ring_nf
  have hu1 : 1 < exp γ := by linarith [Real.add_one_lt_exp hγ.ne']
  rw [hu] at h2
  have h3 : log ((exp γ ^ 2 + 1) / 2) = 2 * log ((exp γ + 1) / 2) := by
    field_simp at h2; linarith
  have h4 := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    (h3.trans (by rw [Real.log_pow]; norm_num) : log ((exp γ ^ 2 + 1) / 2) =
      log (((exp γ + 1) / 2) ^ 2))
  nlinarith [mul_pos (sub_pos.2 hu1) (sub_pos.2 hu1)]

/-! ### The Gaussian closed form -/

section Gaussian

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}

/-- **Entropic risk of a Gaussian loss**: for `X ~ N(m, v)` and `γ ≠ 0`,
`ρ_γ(X) = m + γ v / 2`, since `E[exp (γ X)] = exp (m γ + v γ² / 2)`. -/
theorem entropicRisk_gaussianReal (hX : HasLaw X (gaussianReal m v) P) {γ : ℝ} (hγ : γ ≠ 0) :
    entropicRisk X P γ = m + γ * v / 2 := by
  have h : ∫ ω, exp (γ * X ω) ∂P = exp (m * γ + v * γ ^ 2 / 2) := mgf_gaussianReal hX γ
  rw [entropicRisk, h, Real.log_exp, inv_mul_eq_iff_eq_mul₀ hγ]
  ring

/-- **Entropic risk of a Gaussian position**: the position `X ~ N(m, v)` is the loss `−X`, and
`ρ_γ(−X) = −m + γ v / 2`: minus the mean plus a risk premium proportional to the variance. -/
theorem entropicRisk_neg_gaussianReal (hX : HasLaw X (gaussianReal m v) P) {γ : ℝ} (hγ : γ ≠ 0) :
    entropicRisk (-X) P γ = -m + γ * v / 2 :=
  entropicRisk_gaussianReal (gaussianReal_neg hX) hγ

end Gaussian

/-! ### The dual representation -/

section Dual

open InformationTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {γ : ℝ}

/-- For the Esscher tilt of the loss, the relative entropy is finite and the Gibbs bound
is attained. The loss must be integrable under the tilt as well as exponentially integrable
under the reference law. -/
theorem klDiv_tilted_ne_top_and_eq_entropicRisk (hγ : 0 < γ)
    (hX : Integrable (fun ω ↦ exp (γ * X ω)) P)
    (hXt : Integrable X (P.tilted fun ω ↦ γ * X ω)) :
    let Q := P.tilted fun ω ↦ γ * X ω
    klDiv Q P ≠ ∞ ∧
      (∫ ω, X ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal = entropicRisk X P γ := by
  dsimp only
  have : IsProbabilityMeasure (P.tilted fun ω ↦ γ * X ω) := isProbabilityMeasure_tilted hX
  have hfm : AEMeasurable (fun ω ↦ γ * X ω) P :=
    (Real.measurable_log.comp_aemeasurable hX.aemeasurable).congr
      (ae_of_all _ fun ω ↦ by simp [Real.log_exp])
  have hac := tilted_absolutelyContinuous P fun ω ↦ γ * X ω
  have hll : llr (P.tilted fun ω ↦ γ * X ω) P =ᵐ[P.tilted fun ω ↦ γ * X ω]
      fun ω ↦ γ * X ω - log (∫ z, exp (γ * X z) ∂P) := by
    filter_upwards [hac.ae_le (llr_tilted_left (Measure.AbsolutelyContinuous.refl P) hX hfm),
      hac.ae_le (llr_self P)] with ω h1 h2
    simp [h1, h2]
  have hfQ : Integrable (fun ω ↦ γ * X ω) (P.tilted fun ω ↦ γ * X ω) :=
    hXt.const_mul γ
  refine ⟨klDiv_ne_top hac ((integrable_congr hll).2 (hfQ.sub (integrable_const _))), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_congr_ae hll, integral_sub hfQ (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_const_mul, entropicRisk, mul_sub, ← mul_assoc, inv_mul_cancel₀ hγ.ne',
    one_mul, sub_sub_cancel]

/-- The gap in Gibbs' variational inequality is the relative entropy against the Esscher
tilt, divided by risk aversion. In particular, the gap can vanish only for the tilt. -/
theorem entropicRisk_sub_dual_eq_klDiv_tilted (hγ : 0 < γ)
    (hX : Integrable (fun ω ↦ exp (γ * X ω)) P) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : klDiv Q P ≠ ∞) (hXQ : Integrable X Q) :
    let R := P.tilted fun ω ↦ γ * X ω
    klDiv Q R ≠ ∞ ∧
      entropicRisk X P γ - ((∫ ω, X ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal) =
        γ⁻¹ * (klDiv Q R).toReal := by
  have hγX : Integrable (fun ω ↦ γ * X ω) Q := hXQ.const_mul γ
  refine ⟨klDiv_tilted_right_ne_top hQ hγX hX, ?_⟩
  rw [toReal_klDiv_tilted_right hQ hγX hX, integral_const_mul, entropicRisk]
  field_simp
  ring

/-- **Gibbs' variational inequality** for the entropic risk: for every probability measure `Q`
with finite relative entropy against `P` and `X` integrable under `Q`,
`E_Q[X] − γ⁻¹ H(Q | P) ≤ ρ_γ(X)`. -/
theorem integral_sub_inv_mul_klDiv_le_entropicRisk (hγ : 0 < γ)
    (hX : Integrable (fun ω ↦ exp (γ * X ω)) P) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : klDiv Q P ≠ ∞) (hXQ : Integrable X Q) :
    (∫ ω, X ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal ≤ entropicRisk X P γ := by
  apply sub_nonneg.1
  rw [(entropicRisk_sub_dual_eq_klDiv_tilted hγ hX hQ hXQ).2]
  exact mul_nonneg (inv_nonneg.2 hγ.le) ENNReal.toReal_nonneg

/-- **The dual representation of the entropic risk**: `ρ_γ(X)` is the largest value of
`E_Q[X] − γ⁻¹ H(Q | P)` over the probability measures `Q` with finite relative entropy against
`P` under which `X` is integrable, and the Esscher tilt `Q ∝ exp (γ X) P` attains it. This is the
representation `ρ(X) = sup_Q (E_Q[X] − α(Q))` of a convex risk measure, with the penalty
`α(Q) = γ⁻¹ H(Q | P)`. On a finite space the integrability of `X` under the tilt is automatic
(`isGreatest_entropicRisk_dual_of_finite`). -/
theorem isGreatest_entropicRisk_dual (hγ : 0 < γ) (hX : Integrable (fun ω ↦ exp (γ * X ω)) P)
    (hXt : Integrable X (P.tilted fun ω ↦ γ * X ω)) :
    IsGreatest {r | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧ Integrable X Q ∧
        r = ∫ ω, X ω ∂Q - γ⁻¹ * (klDiv Q P).toReal} (entropicRisk X P γ) := by
  refine ⟨?_, ?_⟩
  · have : IsProbabilityMeasure (P.tilted fun ω ↦ γ * X ω) := isProbabilityMeasure_tilted hX
    obtain ⟨hK, heq⟩ := klDiv_tilted_ne_top_and_eq_entropicRisk hγ hX hXt
    exact ⟨P.tilted fun ω ↦ γ * X ω, inferInstance, hK, hXt, heq.symm⟩
  · rintro r ⟨Q, hQ, hK, hXQ, rfl⟩
    have := hQ
    exact integral_sub_inv_mul_klDiv_le_entropicRisk hγ hX hK hXQ

/-- On a finite probability space the dual representation of the entropic risk holds with no
integrability hypotheses beyond `γ > 0`. -/
theorem isGreatest_entropicRisk_dual_of_finite [Finite Ω] [MeasurableSingletonClass Ω]
    (hγ : 0 < γ) :
    IsGreatest {r | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧ Integrable X Q ∧
        r = ∫ ω, X ω ∂Q - γ⁻¹ * (klDiv Q P).toReal} (entropicRisk X P γ) :=
  isGreatest_entropicRisk_dual hγ .of_finite .of_finite

/-! ### The least penalty on bounded losses -/

omit [IsProbabilityMeasure P] in
/-- The exponential moments of a bounded loss are finite. -/
theorem integrable_exp_mul_of_bounded [IsFiniteMeasure P] (X : Lp ℝ ∞ P) (γ : ℝ) :
    Integrable (fun ω ↦ exp (γ * X ω)) P := by
  refine .of_bound (Continuous.comp_aestronglyMeasurable (g := fun x ↦ exp (γ * x)) (by fun_prop)
    (Lp.aestronglyMeasurable X)) (exp (|γ| * ‖X‖)) ((Lp.ae_le_norm_top X).mono fun ω hω ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg γ)

/-- **The entropic risk of bounded losses is represented by relative entropy over risk aversion**:
`ρ_γ(X)` is the supremum of `E_Q[X] - H(Q | P) / γ` over the probability measures `Q ≪ P`. -/
theorem isRepresentedByPenalty_entropicRisk (hγ : 0 < γ) :
    IsRepresentedByPenalty (fun X : Lp ℝ ∞ P ↦ entropicRisk X P γ)
      (fun Q ↦ ((klDiv Q P / ENNReal.ofReal γ : ℝ≥0∞) : EReal)) := by
  have hpen {Q : Measure Ω} (hK : klDiv Q P ≠ ∞) := EReal.coe_ennreal_toReal
    (ENNReal.div_ne_top hK (ENNReal.ofReal_pos.2 hγ).ne')
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofReal hγ.le, div_eq_inv_mul _ γ] at hpen
  refine isRepresentedByPenalty_iff.2 fun X c ↦ ?_
  have hX := integrable_exp_mul_of_bounded X γ
  refine ⟨fun hc Q hQ hQP ↦ ?_, fun h ↦ ?_⟩
  · by_cases hK : klDiv Q P = ∞
    · rw [hK, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top]
      exact le_top
    · rw [← hpen hK, EReal.coe_le_coe_iff]
      have := integral_sub_inv_mul_klDiv_le_entropicRisk hγ hX hK
        ((Lp.memLp X).integrable_of_ac_top hQP)
      linarith
  · have : IsProbabilityMeasure (P.tilted fun ω ↦ γ * X ω) := isProbabilityMeasure_tilted hX
    obtain ⟨Q, hQ, hK, -, he⟩ := (isGreatest_entropicRisk_dual hγ hX
      ((Lp.memLp X).integrable_of_ac_top (tilted_absolutelyContinuous P _))).1
    have hle := h Q hQ (klDiv_ne_top_iff.1 hK).1
    rw [← hpen hK, EReal.coe_le_coe_iff] at hle
    linarith

/-- On the bounded losses of a probability space the entropic risk is a convex risk measure. -/
theorem isConvexOnBoundedLosses_entropicRisk (hγ : 0 < γ) :
    IsConvexOnBoundedLosses fun X : Lp ℝ ∞ P ↦ entropicRisk X P γ :=
  (isRepresentedByPenalty_entropicRisk hγ).isConvexOnBoundedLosses

/-- On the bounded losses of a probability space the entropic risk has the Fatou property. -/
theorem hasFatouProperty_entropicRisk (hγ : 0 < γ) :
    HasFatouProperty fun X : Lp ℝ ∞ P ↦ entropicRisk X P γ :=
  (isRepresentedByPenalty_entropicRisk hγ).hasFatouProperty

/-- **The least penalty of the entropic risk is relative entropy over risk aversion.** For every
probability measure `Q ≪ P`, the supremum of `E_Q[X] - ρ_γ(X)` over the bounded losses is
`H(Q | P) / γ`, with the value `∞` on both sides if the entropy is infinite. -/
theorem leastPenalty_entropicRisk (hγ : 0 < γ) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) :
    leastPenalty (fun X : Lp ℝ ∞ P ↦ entropicRisk X P γ) Q =
      ((klDiv Q P / ENNReal.ofReal γ : ℝ≥0∞) : EReal) := by
  refine ((isRepresentedByPenalty_entropicRisk hγ).leastPenalty_le hQP).antisymm
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  induction a with
  | bot => exact bot_le
  | top => exact absurd ha not_top_lt
  | coe c =>
    have hc : ((γ * c : ℝ) : EReal) < klDiv Q P := by
      by_cases hK : klDiv Q P = ∞
      · rw [hK]
        exact EReal.coe_lt_top _
      · rw [← EReal.coe_ennreal_toReal
          (ENNReal.div_ne_top hK (ENNReal.ofReal_pos.2 hγ).ne'), EReal.coe_lt_coe_iff,
          ENNReal.toReal_div, ENNReal.toReal_ofReal hγ.le, lt_div_iff₀' hγ] at ha
        rw [← EReal.coe_ennreal_toReal hK]
        exact EReal.coe_lt_coe_iff.2 ha
    obtain ⟨_, ⟨Φ, ⟨hm, C, hC⟩, rfl⟩, h⟩ := (lt_isLUB_iff isLUB_klDiv_donskerVaradhan).1 hc
    rw [EReal.coe_lt_coe_iff] at h
    have hΦ : MemLp (fun ω ↦ γ⁻¹ * Φ ω) ∞ P :=
      (memLp_top_of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)).const_mul γ⁻¹
    have hrisk : entropicRisk (hΦ.toLp _) P γ = γ⁻¹ * log (∫ ω, exp (Φ ω) ∂P) := by
      rw [entropicRisk]
      congr 2
      refine integral_congr_ae (hΦ.coeFn_toLp.mono fun ω hω ↦ ?_)
      simp only [hω, mul_inv_cancel_left₀ hγ.ne']
    have hmean : ∫ ω, hΦ.toLp _ ω ∂Q = γ⁻¹ * ∫ ω, Φ ω ∂Q := by
      rw [integral_congr_ae (hQP.ae_eq hΦ.coeFn_toLp), integral_const_mul]
    refine le_trans ?_ (integral_sub_le_leastPenalty _ Q (hΦ.toLp _))
    rw [EReal.coe_le_coe_iff, hrisk, hmean, ← mul_sub, le_inv_mul_iff₀ hγ]
    exact h.le

end Dual

/-! ### The certainty equivalent of exponential utility -/

section CertaintyEquivalent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {a : ℝ}

/-- **The CARA certainty equivalent is minus the entropic risk**: for `a > 0` and wealth `X` with
`exp (−a X)` integrable, the certainty equivalent of `X` under `−exp (−a x)` is `−ρ_a(−X)`, minus
the entropic risk of the loss `−X`. For Gaussian wealth `N(m, v)` both sides are `m − a v / 2`
(`certaintyEquivalent_caraUtility_gaussianReal`, `entropicRisk_neg_gaussianReal`). -/
theorem certaintyEquivalent_caraUtility_eq_neg_entropicRisk (ha : 0 < a)
    (hX : Integrable (fun ω ↦ exp (-a * X ω)) P) :
    certaintyEquivalent (caraUtility a) X P = -entropicRisk (-X) P a := by
  have ha0 : a ≠ 0 := ha.ne'
  have hZ : 0 < ∫ ω, exp (-a * X ω) ∂P := integral_exp_pos (f := fun ω ↦ -a * X ω) hX
  have e (ω : Ω) : a * (-X) ω = -a * X ω := by simp
  refine certaintyEquivalent_eq_of (strictMono_caraUtility ha) ?_
  simp only [entropicRisk, e, caraUtility, integral_neg]
  have h : -a * -(a⁻¹ * log (∫ ω, exp (-a * X ω) ∂P)) = log (∫ ω, exp (-a * X ω) ∂P) := by
    field_simp
  rw [h, Real.exp_log hZ]

end CertaintyEquivalent

end MathFinLib
