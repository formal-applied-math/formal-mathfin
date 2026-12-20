/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.ReflectedPicard

/-!
# Strong solutions of a scalar reflected Lipschitz SDE

The equation `dX = b(X) dt + σ(X) dB + dL`, `X₀ = x₀ ≥ 0`, with `X ≥ 0` and `L` the minimal
nondecreasing process that keeps `X` nonnegative, for Lipschitz `b`, `σ` and the natural
filtration of a Brownian motion. A solution is a predictable `L²` process `X`, with a regulator
`L`, an integrand `H = σ(X)` and the integral equation

`X_t = x₀ + ∫₀ᵗ b(X_s) ds + ∫₀ᵗ H dB + L_t` for all `t ≤ T` almost surely,

where `L` solves the Skorokhod problem (`IsRegulatorOn`) for the unreflected path `X − L`: it
starts at zero, is continuous and nondecreasing, keeps `X` nonnegative, and grows only when `X` is
at zero.

A solution is a fixed point of the reflected Picard map (`ReflectedPicard`): the regulator of the
unreflected path is its running maximum (`IsRegulatorOn.eq_runMax`), so `X` is the reflection of
the unreflected path of its own class. Existence and uniqueness up to indistinguishability on every
horizon follow from the unique fixed point.

## Main definitions

* `MathFinLib.ReflectedSDE.IsReflectedSDESolution`: a strong solution of the reflected equation on
  `[0, T]`.

## Main results

* `MathFinLib.ReflectedSDE.IsReflectedSDESolution.indistinguishable`: two solutions agree, together
  with their regulators, at all times `t ≤ T` almost surely.
* `MathFinLib.ReflectedSDE.exists_reflected_lipschitz_sde_solution`: for Lipschitz `b`, `σ`, any
  horizon and any `x₀ ≥ 0`, a strong solution exists.
* `MathFinLib.ReflectedSDE.exists_continuous_reflected_lipschitz_sde`: it has continuous paths on
  `[0, T]`, and every solution agrees with it, with its regulator, up to indistinguishability.

## References

* [Skorokhod, *Diffusion processes in a bounded region*][Skorokhod1961]
* [Lions, Sznitman, *SDEs with reflecting boundary conditions*][LionsSznitman1984]

## Tags

reflected SDE, Skorokhod problem, strong solution, pathwise uniqueness, MSC 60H10
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
noncomputable section
namespace MathFinLib.ReflectedSDE
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFinLib.SDEExistence MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM
open MathFinLib.ItoIntegralProcessGeneral MathFinLib.ItoIntegralProcessContinuousModification
open MathFinLib.FilteredIto MathFinLib.ReflectedProcess
open MathFinLib.FilteredIto.CommonContinuous (itoContinuousMod)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- **A strong solution of the reflected equation `dX = b(X)dt + σ(X)dB + dL` on `[0,T]`** at the
zero floor, `X₀ = x₀`, for the natural filtration of the Brownian motion: a predictable process of
the square-integrable class with regulator `L`, whose diffusion coefficient `σ(X)` is (a
representative of) the integrand `H`, satisfying the integral equation at all times `t ≤ T` on a
single full-measure set, with `L` the Skorokhod regulator of the unreflected path `X − L`. -/
structure IsReflectedSDESolution (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (b σ : ℝ → ℝ)
    (x₀ : ℝ) (X L : ℝ≥0 → Ω → ℝ)
    (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) : Prop where
  /-- `X` is predictable. -/
  predictable : IsStronglyPredictable (natFiltration hBmeas) X
  /-- `X` is square integrable on `[0,T] × Ω` for the predictable measure. -/
  memLp : MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))
  /-- The integrand of the stochastic integral is `σ(X)`. -/
  diffusion : ⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z ↦ σ (X z.1 z.2)
  /-- The integral equation holds at all times `t ≤ T` on a single full-measure set. -/
  equation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    X t ω = x₀ + (∫ s in Set.Ioc 0 t, b (X s ω) ∂timeMeasure)
      + itoContinuousMod T hBmeas H t ω + L t ω
  /-- `L` is the regulator of the unreflected path `X − L`: it starts at zero, is continuous and
  nondecreasing, keeps `X` nonnegative and is flat where `X` is positive. -/
  regulator : ∀ᵐ ω ∂μ, IsRegulatorOn T (fun t ↦ X t ω - L t ω) (fun t ↦ L t ω)

omit [IsProbabilityMeasure μ] in
/-- Two predictable processes agreeing at all times `t ≤ T` almost surely agree almost everywhere
for the predictable measure. -/
theorem ae_trim_eq_of_ae_forall_le (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {W X : ℝ≥0 → Ω → ℝ} (hW : IsStronglyPredictable (natFiltration hBmeas) W)
    (hX : IsStronglyPredictable (natFiltration hBmeas) X)
    (h : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → W t ω = X t ω) :
    Function.uncurry W =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X := by
  have hsub : ∀ᵐ t ∂(timeMeasureT T), t ≤ T := by
    rw [timeMeasureT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.2
  refine hW.ae_eq_trim_of_stronglyMeasurable (natFiltration hBmeas).predictable_le_prod hX ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h,
    Measure.quasiMeasurePreserving_fst.ae hsub] with z h1 h2 using h1 z.1 h2

section Solutions

variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ)

include hB hBcont hb hσ

/-- The unreflected path starts at `x₀`. -/
theorem ae_unreflected_zero (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ∀ᵐ ω ∂μ, unreflected T hBmeas hb hσ x₀ Z 0 ω = x₀ := by
  have hf := hB.isFilteredPreBrownian hBmeas
  filter_upwards [driftContinuousMod_eq_setIntegral_all T hBmeas (lipComp T hBmeas b Lb hb Z),
    CommonContinuous.itoContinuousMod_modification hf T hBmeas hBcont
      (lipComp T hBmeas σ Lσ hσ Z) (zero_le : (0 : ℝ≥0) ≤ T),
    Lp.coeFn_zero ℝ 2 μ] with ω hd hi hz
  have h0 : itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ Z) 0 ω = 0 := by
    refine hi.trans ?_
    have hz0 : CommonProcessGeneral.itoProcessCLM hf T 0 hBmeas (lipComp T hBmeas σ Lσ hσ Z) = 0 :=
      CommonProcessGeneral.itoProcessCLM_zero_time hf T hBmeas _
    rw [hz0]
    exact hz
  unfold unreflected
  rw [hd 0 zero_le, h0]
  simp

/-- **A solution is the reflection of the unreflected path of its own class.** For a strong
solution `(X, L, H)`, with `Z` the class of `X`, almost surely and for all `t ≤ T`, `X` is the
predictable reflection of the unreflected path of `Z` and `L` is its running maximum. -/
theorem IsReflectedSDESolution.ae_eq_reflectedPath {X L : ℝ≥0 → Ω → ℝ}
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hX : IsReflectedSDESolution T hBmeas b σ x₀ X L H) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      X t ω = reflectedPath T hBmeas hb hσ x₀ hB hBcont (hX.memLp.toLp _) t ω
        ∧ L t ω = runMax (fun s ↦ unreflected T hBmeas hb hσ x₀ (hX.memLp.toLp _) s ω) t := by
  set Zx := hX.memLp.toLp (Function.uncurry X)
  have hZx : ⇑Zx =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X :=
    hX.memLp.coeFn_toLp
  have hG : ⇑(lipComp T hBmeas b Lb hb Zx)
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry fun s ω ↦ b (X s ω) := by
    filter_upwards [lipComp_coeFn T hBmeas hb Zx, hZx] with z h1 h2
    exact h1.trans (congrArg b h2)
  have hH : lipComp T hBmeas σ Lσ hσ Zx = H := by
    refine Lp.ext ?_
    filter_upwards [lipComp_coeFn T hBmeas hσ Zx, hZx, hX.diffusion] with z h1 h2 h3
    exact h1.trans ((congrArg σ h2).trans h3.symm)
  filter_upwards [hX.equation, hX.regulator, driftContinuousMod_ae_eq_integral T hBmeas hG,
    ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Zx,
    ae_reflectedPath_eq T hBmeas hb hσ x₀ hB hBcont Zx] with ω heq hreg hdr hc hW t ht
  have hYeq : ∀ t ≤ T, unreflected T hBmeas hb hσ x₀ Zx t ω = X t ω - L t ω := fun t ht ↦ by
    unfold unreflected
    rw [hdr t ht, hH]
    linarith [heq t ht]
  have hL := (hreg.congr_left fun t ht ↦ (hYeq t ht).symm).eq_runMax hc t ht
  refine ⟨?_, hL⟩
  rw [hW t ht, ← hL]
  linarith [hYeq t ht]

/-- **A strong solution is a fixed point of the reflected Picard map.** -/
theorem IsReflectedSDESolution.reflectedPicardMap_eq {X L : ℝ≥0 → Ω → ℝ}
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hX : IsReflectedSDESolution T hBmeas b σ x₀ X L H) :
    reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont (hX.memLp.toLp _) = hX.memLp.toLp _ := by
  refine Lp.ext ?_
  have hW : Function.uncurry (reflectedPath T hBmeas hb hσ x₀ hB hBcont (hX.memLp.toLp _))
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X :=
    ae_trim_eq_of_ae_forall_le T hBmeas
      (isStronglyPredictable_reflectedPath T hBmeas hb hσ x₀ hB hBcont _) hX.predictable
      ((hX.ae_eq_reflectedPath hB T hBmeas hBcont hb hσ x₀).mono fun ω h t ht ↦ (h t ht).1.symm)
  filter_upwards [(memLp_reflectedPath T hBmeas hb hσ x₀ hB hBcont (hX.memLp.toLp _)).coeFn_toLp,
    hX.memLp.coeFn_toLp, hW] with z h1 h2 h3
  exact h1.trans (h3.trans h2.symm)

/-- **Pathwise uniqueness for the reflected equation.** Two strong solutions with the same
coefficients and initial value agree, together with their regulators, at all times `t ≤ T` almost
surely: both classes are fixed points of the reflected Picard map, which has only one. -/
theorem IsReflectedSDESolution.indistinguishable {X Y L L' : ℝ≥0 → Ω → ℝ}
    {H K : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hX : IsReflectedSDESolution T hBmeas b σ x₀ X L H)
    (hY : IsReflectedSDESolution T hBmeas b σ x₀ Y L' K) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = Y t ω ∧ L t ω = L' t ω := by
  obtain ⟨Z₀, -, huniq⟩ := reflectedPicardMap_exists_unique_fixedPoint T hBmeas hb hσ x₀ hB hBcont
  have hZ : hX.memLp.toLp (Function.uncurry X) = hY.memLp.toLp (Function.uncurry Y) :=
    (huniq _ (hX.reflectedPicardMap_eq hB T hBmeas hBcont hb hσ x₀)).trans
      (huniq _ (hY.reflectedPicardMap_eq hB T hBmeas hBcont hb hσ x₀)).symm
  filter_upwards [hX.ae_eq_reflectedPath hB T hBmeas hBcont hb hσ x₀,
    hY.ae_eq_reflectedPath hB T hBmeas hBcont hb hσ x₀] with ω h1 h2 t ht
  rw [(h1 t ht).1, (h2 t ht).1, (h1 t ht).2, (h2 t ht).2, hZ]
  exact ⟨rfl, rfl⟩

/-- **Existence.** The unique fixed point `Z` of the reflected Picard map gives a strong solution:
`X` is the predictable reflection of the unreflected path of `Z`, `L` its running maximum and
`H = σ(Z)`. -/
theorem exists_reflected_lipschitz_sde_solution (hx₀ : 0 ≤ x₀) :
    ∃ (X L : ℝ≥0 → Ω → ℝ) (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      IsReflectedSDESolution T hBmeas b σ x₀ X L H ∧
        ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
  obtain ⟨Z, hZfix, -⟩ := reflectedPicardMap_exists_unique_fixedPoint T hBmeas hb hσ x₀ hB hBcont
  set X := reflectedPath T hBmeas hb hσ x₀ hB hBcont Z with hXdef
  set L : ℝ≥0 → Ω → ℝ := fun t ω ↦ runMax (fun s ↦ unreflected T hBmeas hb hσ x₀ Z s ω) t
    with hLdef
  set H := lipComp T hBmeas σ Lσ hσ Z
  have hZ : ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X := by
    have h : ⇑(reflectedPicardMap T hBmeas hb hσ x₀ hB hBcont Z)
        =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X :=
      (memLp_reflectedPath T hBmeas hb hσ x₀ hB hBcont Z).coeFn_toLp
    rwa [hZfix] at h
  have hG : ⇑(lipComp T hBmeas b Lb hb Z)
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z ↦ b (X z.1 z.2) := by
    filter_upwards [lipComp_coeFn T hBmeas hb Z, hZ] with z h1 h2
    exact h1.trans (congrArg b h2)
  have hH : ⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z ↦ σ (X z.1 z.2) := by
    filter_upwards [lipComp_coeFn T hBmeas hσ Z, hZ] with z h1 h2
    exact h1.trans (congrArg σ h2)
  refine ⟨X, L, H, ⟨isStronglyPredictable_reflectedPath T hBmeas hb hσ x₀ hB hBcont Z,
    memLp_reflectedPath T hBmeas hb hσ x₀ hB hBcont Z, hH, ?_, ?_⟩, ?_⟩
  · filter_upwards [ae_reflectedPath_eq T hBmeas hb hσ x₀ hB hBcont Z,
      driftContinuousMod_ae_eq_integral T hBmeas (f := fun s ω ↦ b (X s ω)) hG] with ω hW hdr t ht
    have h := hdr t ht
    have e : unreflected T hBmeas hb hσ x₀ Z t ω
        = x₀ + (∫ s in Set.Ioc 0 t, b (X s ω) ∂timeMeasure)
          + itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ Z) t ω := by
      unfold unreflected
      rw [h]
    exact (hW t ht).trans
      (congrArg (· + runMax (fun s ↦ unreflected T hBmeas hb hσ x₀ Z s ω) t) e)
  · filter_upwards [ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z,
      ae_reflectedPath_eq T hBmeas hb hσ x₀ hB hBcont Z,
      ae_unreflected_zero hB T hBmeas hBcont hb hσ x₀ Z] with ω hc hW h0
    exact (isRegulatorOn_runMax hc (by simpa [h0] using hx₀)).congr_left fun t ht ↦ by
      show unreflected T hBmeas hb hσ x₀ Z t ω
        = reflectedPath T hBmeas hb hσ x₀ hB hBcont Z t ω
          - runMax (fun s ↦ unreflected T hBmeas hb hσ x₀ Z s ω) t
      rw [hW t ht]; ring
  · filter_upwards [ae_continuousOn_unreflected T hBmeas hb hσ x₀ hB hBcont Z,
      ae_reflectedPath_eq T hBmeas hb hσ x₀ hB hBcont Z] with ω hc hW
    exact (continuousOn_reflectedProc hc).congr fun t ht ↦ hW t ht.2

/-- **Reflected Lipschitz SDEs have unique strong solutions on every horizon.** For Lipschitz `b`,
`σ`, any horizon `T` and any initial value `x₀ ≥ 0`, the equation
`dX = b(X)dt + σ(X)dB + dL`, reflected at zero, has a strong solution
(`IsReflectedSDESolution`) with continuous paths on `[0, T]`, and every strong solution agrees with
it, together with its regulator, at all times `t ≤ T` almost surely. -/
theorem exists_continuous_reflected_lipschitz_sde (hx₀ : 0 ≤ x₀) :
    ∃ (X L : ℝ≥0 → Ω → ℝ) (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      IsReflectedSDESolution T hBmeas b σ x₀ X L H ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      ∀ (X' L' : ℝ≥0 → Ω → ℝ)
        (H' : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
        IsReflectedSDESolution T hBmeas b σ x₀ X' L' H' →
          ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X' t ω = X t ω ∧ L' t ω = L t ω := by
  obtain ⟨X, L, H, hX, hc⟩ :=
    exists_reflected_lipschitz_sde_solution hB T hBmeas hBcont hb hσ x₀ hx₀
  exact ⟨X, L, H, hX, hc, fun _ _ _ hY ↦
    hY.indistinguishable hB T hBmeas hBcont hb hσ x₀ hX⟩

end Solutions

end MathFinLib.ReflectedSDE
