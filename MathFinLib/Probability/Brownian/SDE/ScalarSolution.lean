/-
Copyright (c) 2026 Raphael Coelho, axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.ItoSolution
public import MathFinLib.Probability.Brownian.SDE.LipschitzSolution

/-!
# Scalar stochastic differential equations

`dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` for one real process `X` and finitely many Brownian motions.
This is the equation of `WeakSolution.lean` for a state with one coordinate. `IsScalarSDESolution`
says it with real coefficients and a real process, so that a model with one factor does not carry
the index of its only coordinate. It is a definition, not a second theory: every theorem about
`IsSDESolution` applies to it.

## Main definitions

* `IsScalarSDESolution hB b σ T y X`: `X` solves the equation on `[0, T]` from the start `y`.

## Main results

* `IsScalarSDESolution.hasItoDifferential`: `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ`.
* `isScalarSDESolution_iff_hasItoDifferential`: an adapted continuous process with that differential
  is a solution.
* `LipschitzCoeff.of_scalar`, `isLipschitzCoeff_scalar`, `LipschitzCoeff.of_abs_le`: Lipschitz
  functions of a real state are Lipschitz coefficients.
* `LipschitzCoeff.exists_unique_isScalarSDESolution`: existence and uniqueness on `[0, T]`.
* `exists_unique_isScalarSDESolution_of_abs_le`: the same in the usual form, for one Brownian motion
  and a start with a second moment.
* `IsLipschitzCoeff.exists_isScalarSDESolution`: one solution on all `[0, T]`.
* `IsScalarSDESolution.ae_forall_eq_of_lipschitzWith`: two solutions from one start agree.
* `IsScalarSDESolution.lintegral_iSup_sq_le`: the second moment of the maximum of a solution.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.2
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 8.2.5

## Tags

stochastic differential equation, one-dimensional diffusion, strong solution, Lipschitz
coefficient, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal

/-! ### Functions of a real state as functions of a state with one coordinate -/

section Unit

variable {E : Type*} {T K : ℝ≥0}

/-- A jointly measurable function of time and a real state, read on `Unit → ℝ`. -/
theorem measurable_uncurry_unit [MeasurableSpace E] {f : ℝ≥0 → ℝ → E}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun (t : ℝ≥0) (x : Unit → ℝ) (_ : Unit) ↦ f t (x ())) :=
  measurable_pi_iff.2 fun _ ↦ hf.comp
    (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))

/-- A Lipschitz function of a real state, read on `Unit → ℝ`. -/
theorem lipschitzWith_unit [PseudoMetricSpace E] {f : ℝ → E} (hf : LipschitzWith K f) :
    LipschitzWith K fun (x : Unit → ℝ) (_ : Unit) ↦ f (x ()) :=
  LipschitzWith.of_dist_le_mul fun x z ↦ (dist_pi_le_iff (by positivity)).2 fun _ ↦
    (hf.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x z ()) K.coe_nonneg)

/-- A state with one coordinate has the norm of its coordinate. -/
theorem enorm_unit (x : Unit → ℝ) : ‖x‖ₑ = ‖x ()‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact congrArg ENNReal.ofReal (pi_norm_const (ι := Unit) (x ()))

/-- A real random variable, read as a state with one coordinate. The `σ`-algebra is any. -/
theorem measurable_fun_unit {α : Type*} {m : MeasurableSpace α} {y : α → ℝ} (hy : Measurable y) :
    Measurable fun a (_ : Unit) ↦ y a := .of_eval fun _ ↦ hy

variable {J : Type*} [Fintype J]

/-- **Lipschitz coefficients on `[0, T]`, for a real state.** -/
theorem LipschitzCoeff.of_scalar {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hbL : ∀ t ≤ T, LipschitzWith K (b t)) (hσL : ∀ t ≤ T, LipschitzWith K (σ t))
    (hb0 : ∀ t ≤ T, ‖b t 0‖ ≤ K) (hσ0 : ∀ t ≤ T, ‖σ t 0‖ ≤ K) :
    LipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T K where
  measurable_drift := measurable_uncurry_unit hb
  measurable_diffusion := measurable_uncurry_unit hσ
  lipschitz_drift t ht := lipschitzWith_unit (hbL t ht)
  lipschitz_diffusion t ht := lipschitzWith_unit (hσL t ht)
  norm_drift_zero_le t ht := (pi_norm_le_iff_of_nonneg K.coe_nonneg).2 fun _ ↦ hb0 t ht
  norm_diffusion_zero_le t ht := (pi_norm_le_iff_of_nonneg K.coe_nonneg).2 fun _ ↦ hσ0 t ht

/-- Lipschitz functions `b` and `σⱼ` on the line, which do not depend on time, are Lipschitz
coefficients. -/
theorem isLipschitzCoeff_scalar {b : ℝ → ℝ} {σ : ℝ → J → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ fun x ↦ σ x j) :
    IsLipschitzCoeff (fun _ (x : Unit → ℝ) (_ : Unit) ↦ b (x ())) fun _ x _ ↦ σ (x ()) := fun T ↦ by
  have hσ' : LipschitzWith Lσ σ := LipschitzWith.of_dist_le_mul fun x z ↦
    (dist_pi_le_iff (by positivity)).2 fun j ↦ (hσ j).dist_le_mul x z
  have h1 : ‖b 0‖₊ ≤ max (max Lb Lσ) (max ‖b 0‖₊ ‖σ 0‖₊) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ‖σ 0‖₊ ≤ max (max Lb Lσ) (max ‖b 0‖₊ ‖σ 0‖₊) :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨max (max Lb Lσ) (max ‖b 0‖₊ ‖σ 0‖₊), .of_scalar
    (hb.continuous.measurable.comp measurable_snd) (hσ'.continuous.measurable.comp measurable_snd)
    (fun _ _ ↦ hb.weaken ((le_max_left _ _).trans (le_max_left _ _)))
    (fun _ _ ↦ hσ'.weaken ((le_max_right _ _).trans (le_max_left _ _)))
    (fun _ _ ↦ NNReal.coe_le_coe.2 h1) fun _ _ ↦ NNReal.coe_le_coe.2 h2⟩

/-- **The usual conditions for one Brownian motion**: on `[0, T]`,
`|b(t, x) - b(t, z)| + |σ(t, x) - σ(t, z)| ≤ K |x - z|`, and `|b(t, 0)| + |σ(t, 0)| ≤ K`, which is
the linear growth condition at `x = 0`. -/
theorem LipschitzCoeff.of_abs_le {b σ : ℝ≥0 → ℝ → ℝ} (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ))
    (hL : ∀ t ≤ T, ∀ x z, |b t x - b t z| + |σ t x - σ t z| ≤ K * |x - z|)
    (h0 : ∀ t ≤ T, |b t 0| + |σ t 0| ≤ K) :
    LipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      (fun t x _ (_ : Unit) ↦ σ t (x ())) T K :=
  .of_scalar (b := b) (σ := fun t x _ ↦ σ t x) hb (measurable_pi_iff.2 fun _ ↦ hσ)
    (fun t ht ↦ .of_dist_le_mul fun x z ↦
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hL t ht x z))
    (fun t ht ↦ .of_dist_le_mul fun x z ↦ (dist_pi_le_iff (by positivity)).2 fun _ ↦
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hL t ht x z))
    (fun t ht ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (h0 t ht))
    fun t ht ↦ (pi_norm_le_iff_of_nonneg K.coe_nonneg).2 fun _ ↦
      (le_add_of_nonneg_left (abs_nonneg _)).trans (h0 t ht)

end Unit

/-! ### Solutions -/

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ → ℝ}
  {σ : ℝ≥0 → ℝ → J → ℝ} {T K : ℝ≥0} {y y' : Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ}

/-- **The real process `X` solves `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ`, `X₀ = y`, on `[0, T]`**: it
is a solution in the sense of `IsSDESolution`, for a state with one coordinate. -/
def IsScalarSDESolution (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → ℝ → ℝ) (σ : ℝ≥0 → ℝ → J → ℝ)
    (T : ℝ≥0) (y : Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSDESolution hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T (fun ω (_ : Unit) ↦ y ω)
    fun t ω (_ : Unit) ↦ X t ω

namespace IsScalarSDESolution

variable {hB : IsBrownianFamily B ℱ μ}

theorem adapted (h : IsScalarSDESolution hB b σ T y X) : StronglyAdapted ℱ X := fun t ↦
  ((measurable_pi_apply ()).comp (IsSDESolution.adapted h t).measurable).stronglyMeasurable

theorem continuous (h : IsScalarSDESolution hB b σ T y X) (ω : Ω) : Continuous fun t ↦ X t ω :=
  (continuous_apply ()).comp (IsSDESolution.continuous h ω)

theorem isStronglyPredictable (h : IsScalarSDESolution hB b σ T y X) :
    IsStronglyPredictable ℱ X :=
  h.adapted.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (h.continuous ω).continuousWithinAt

/-- The solution is integrable over bounded intervals of time, on every path. -/
theorem integrableOn (h : IsScalarSDESolution hB b σ T y X) (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s ↦ X s ω) (Ioc 0 t) timeMeasure :=
  ((h.continuous ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- The solution starts from `y`, almost surely. -/
theorem zero_ae (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : IsScalarSDESolution hB b σ T y X) :
    X 0 =ᵐ[μ] y :=
  (IsSDESolution.zero_ae hBc h).mono fun _ h1 ↦ congrFun h1 ()

/-- A solution on `[0, T]` is one on each shorter interval. -/
theorem mono_horizon (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsScalarSDESolution hB b σ T y X) {t : ℝ≥0} (ht : t ≤ T) :
    IsScalarSDESolution hB b σ t y X :=
  IsSDESolution.mono_horizon hBc h ht

/-- `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` on `[0, T]`. -/
theorem hasItoDifferential (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : Measurable (Function.uncurry b)) (h : IsScalarSDESolution hB b σ T y X) :
    HasItoDifferential hB T X (fun s ω ↦ b s (X s ω)) fun j s ω ↦ σ s (X s ω) j :=
  IsSDESolution.hasItoDifferential (b := fun t x _ ↦ b t (x ())) hBc (measurable_uncurry_unit hb)
    h ()

/-- **Uniqueness for Lipschitz coefficients**: two solutions from one start agree on `[0, T]`,
almost surely. Nothing is assumed of the filtration or of the start. -/
theorem ae_forall_eq_of_lipschitzWith (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : ∀ t ≤ T, LipschitzWith K (b t)) (hσ : ∀ t ≤ T, LipschitzWith K (σ t))
    (hX : IsScalarSDESolution hB b σ T y X) (hY : IsScalarSDESolution hB b σ T y' Y)
    (h : y =ᵐ[μ] y') : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω :=
  (IsSDESolution.ae_forall_eq_of_lipschitzWith hBc (fun t ht ↦ lipschitzWith_unit (hb t ht))
    (fun t ht ↦ lipschitzWith_unit (hσ t ht)) hX hY (h.mono fun _ h1 ↦ funext fun _ ↦ h1)).mono
      fun _ h1 t ht ↦ congrFun (h1 t ht) ()

/-- **The second moment of the maximum** of a solution with Lipschitz coefficients. -/
theorem lintegral_iSup_sq_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : LipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      (fun t x _ ↦ σ t (x ())) T K)
    (h : IsScalarSDESolution hB b σ T y X) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ sdeConst Unit J T K * (∫⁻ ω, ‖y ω‖ₑ ^ 2 ∂μ + 1) := by
  simpa only [enorm_unit] using IsSDESolution.lintegral_iSup_sq_le hBc hc h

end IsScalarSDESolution

/-- **The two forms of the scalar equation.** For coefficients that are integrable along continuous
paths, `X` solves the equation on `[0, T]` from `y` exactly when it is adapted with continuous
paths, starts from `y` almost surely, and `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ`. -/
theorem isScalarSDESolution_iff_hasItoDifferential {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : PathIntegrableCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      (fun t x _ ↦ σ t (x ())) T) :
    IsScalarSDESolution hB b σ T y X ↔ StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
      X 0 =ᵐ[μ] y ∧
        HasItoDifferential hB T X (fun s ω ↦ b s (X s ω)) fun j s ω ↦ σ s (X s ω) j := by
  refine ⟨fun h ↦ ⟨h.adapted, h.continuous, h.zero_ae hBc,
    IsSDESolution.hasItoDifferential hBc hc.measurable_drift h ()⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  exact (isSDESolution_iff_hasItoDifferential hBc hc).2 ⟨fun t ↦ Measurable.stronglyMeasurable <|
    @Measurable.of_eval _ _ _ (_) _ _ fun _ ↦ (h1 t).measurable, fun ω ↦ continuous_pi fun _ ↦ h2 ω,
    h3.mono fun _ h ↦ funext fun _ ↦ h, fun _ ↦ h4⟩

/-- The coordinate of a solution on `[0, ∞)`, as a real process. -/
theorem SolvesSDE.isScalarSDESolution {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X : Ω → C(ℝ≥0, Unit → ℝ)}
    (hX : SolvesSDE hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) X)
    (hy : ∀ᵐ ω ∂μ, X ω 0 = fun _ ↦ y ω) (T : ℝ≥0) :
    IsScalarSDESolution hB b σ T y fun t ω ↦ X ω t () :=
  (forall_isSDESolution_iff hBc).2 ⟨hX, hy⟩ T

/-- **Existence and uniqueness for Lipschitz coefficients on `[0, T]`.** On a filtration that
contains the null sets at time zero, from every start that is known at time zero, the equation has a
solution, and every solution from that start agrees with it on `[0, T]`, almost surely. The start
needs no moment. -/
theorem LipschitzCoeff.exists_unique_isScalarSDESolution
    (hc : LipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      (fun t x _ ↦ σ t (x ())) T K)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y) :
    ∃ X, IsScalarSDESolution hB b σ T y X ∧
      ∀ Y, IsScalarSDESolution hB b σ T y Y → ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω := by
  obtain ⟨X, hX⟩ := hc.exists_isSDESolution h0 hB hBc (measurable_fun_unit hy)
  exact ⟨fun t ω ↦ X t ω (), hX, fun Y hY ↦
    (IsSDESolution.ae_forall_eq_of_lipschitzWith hBc hc.lipschitz_drift hc.lipschitz_diffusion hY hX
      .rfl).mono fun _ h t ht ↦ congrFun (h t ht) ()⟩

/-- **Existence and uniqueness for the equation with one Brownian motion**, in the usual form. Let
`|b(t, x) - b(t, z)| + |σ(t, x) - σ(t, z)| ≤ K |x - z|` and `|b(t, x)| + |σ(t, x)| ≤ K (1 + |x|)` on
`[0, T]`, and let the start `y` be known at time zero with a second moment. Then
`dX = b(t, X) dt + σ(t, X) dB`, `X₀ = y`, has a solution whose maximum over `[0, T]` has a second
moment, and every solution agrees with it on `[0, T]`, almost surely. The growth condition is the
textbook one; it follows from its case `x = 0`, which is all the proof uses. -/
theorem exists_unique_isScalarSDESolution_of_abs_le {b σ : ℝ≥0 → ℝ → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ))
    (hL : ∀ t ≤ T, ∀ x z, |b t x - b t z| + |σ t x - σ t z| ≤ K * |x - z|)
    (hG : ∀ t ≤ T, ∀ x, |b t x| + |σ t x| ≤ K * (1 + |x|)) (hy : Measurable[ℱ 0] y)
    (hy2 : MemLp y 2 μ) :
    ∃ X, IsScalarSDESolution (.singleton hB) b (fun t x _ ↦ σ t x) T y X ∧
      ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ≠ ∞ ∧
      ∀ Y, IsScalarSDESolution (.singleton hB) b (fun t x _ ↦ σ t x) T y Y →
        ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω := by
  have hc := LipschitzCoeff.of_abs_le hb hσ hL fun t ht ↦ by simpa using hG t ht 0
  obtain ⟨X, hX, hu⟩ := hc.exists_unique_isScalarSDESolution (b := b) (σ := fun t x _ ↦ σ t x) h0
    (.singleton hB) (fun _ ↦ hBc) hy
  have h2 : ∫⁻ ω, ‖y ω‖ₑ ^ 2 ∂μ ≠ ∞ := (memLp_two_iff_lintegral hy2.aestronglyMeasurable).1 hy2
  exact ⟨X, hX, ne_top_of_le_ne_top (by finiteness)
    (IsScalarSDESolution.lintegral_iSup_sq_le (b := b) (fun _ ↦ hBc) hc hX), hu⟩

/-- **Existence for Lipschitz coefficients.** On a filtration that contains the null sets at time
zero, from every start that is known at time zero, there is one process that solves the equation on
every `[0, T]`. The start needs no moment. -/
theorem IsLipschitzCoeff.exists_isScalarSDESolution
    (hc : IsLipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) fun t x _ ↦ σ t (x ()))
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y) :
    ∃ X, ∀ T, IsScalarSDESolution hB b σ T y X := by
  obtain ⟨X, hX, hXy⟩ := hc.exists_solvesSDE h0 hB hBc (measurable_fun_unit hy)
  exact ⟨_, hX.isScalarSDESolution hBc hXy⟩

end MathFinLib.FilteredIto
