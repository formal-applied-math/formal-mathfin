/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# Itô's formula up to an exit from an open set

A function that is `C²` only on an open set `U` can be used in Itô's formula as long as the state
stays in a compact subset of `U`: near such a compact it agrees with a test function that is `C²`
and compactly supported on the whole space. The time to stop is the exit time `exitCap T X V` of a
continuous adapted process `X` from an open set `V` with compact closure in `U`, capped at `T`.

The last theorem is the scalar case with the open half-line. Let `V` be a continuous adapted process
that solves `dV = a dt + b dW`, `V_0 = c`, as long as it is at least `δ > 0`, and let `f` be `C²` on
`(0, ∞)`, with no condition at zero. Almost surely

`f(V_t) = f(c) + ∫₀ᵗ (f'(V) a + ½ f''(V) b²) ds + ∫₀ᵗ H dW`

at all times `t ≤ T` with `V > δ` on `[0, t]`, for every integrand `H` that equals `f'(V) b` while
`V ≥ δ`. The integrand may be anything afterwards, so one integral serves all levels `δ`. It is
the case of `ito_formula_predictable` in which the time to stop is the exit from `(δ, ∞)`.

## Main results

* `exists_itoTest_eventuallyEq`: a function `C²` on an open set agrees near a compact subset with a
  test function for Itô's formula.
* `ito_until`: Itô's formula for a scalar process while it is above a positive level.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

Itô formula, exit time, localisation, MSC 60H05, MSC 60G40
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- A function that is `C²` on an open set agrees near each point of a compact subset with a test
function for Itô's formula. -/
theorem exists_itoTest_eventuallyEq {ι : Type*} [Fintype ι] {U K : Set (ι → ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {g : (ι → ℝ) → ℝ}
    (hg : ∀ x ∈ U, ContDiffAt ℝ 2 g x) :
    ∃ f C₁ C₂, ItoTest f C₁ C₂ ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (2 : ℕ∞)) (modelWithCornersSelf ℝ (ι → ℝ)) hK.isClosed hKL
  have hχ : ContDiff ℝ 2 χ := χ.contMDiff.contDiff
  have hfC : ContDiff ℝ 2 fun x ↦ χ x * g x := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hg x hx)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hLU h)] with z hz
      rw [h0 z hz, zero_mul]
  obtain ⟨C₁, C₂, h⟩ := itoTest_of_hasCompactSupport hfC <|
    HasCompactSupport.intro hL fun x hx ↦ by rw [h0 x hx, zero_mul]
  refine ⟨_, C₁, C₂, h, fun x hx ↦ ?_⟩
  filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx)] with z hz
  rw [hz, one_mul]

/-- **Itô's formula up to the exit from `(δ, ∞)`.** -/
theorem ito_until {W V a b H : ℝ≥0 → Ω → ℝ} {c δ : ℝ} {f f' f'' : ℝ → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hV : StronglyAdapted ℱ V) (hVc : ∀ ω, Continuous fun t ↦ V t ω)
    (ha : StronglyAdapted ℱ a) (hac : ∀ ω, Continuous fun t ↦ a t ω)
    (hb : StronglyAdapted ℱ b) (hbc : ∀ ω, Continuous fun t ↦ b t ω)
    (hH : PathwiseSquareIntegrable ℱ T H) (hδ : 0 < δ) (hf : ∀ x > 0, ContDiffAt ℝ 2 f x)
    (h1 : ∀ x > 0, HasDerivAt f (f' x) x) (h2 : ∀ x > 0, HasDerivAt f' (f'' x) x)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s ≤ t, δ ≤ V s ω) → V t ω = c + driftPath a t ω
      + localItoMod hW (PathwiseSquareIntegrable.ofContinuous (T := T) hb hbc) t ω)
    (hHV : ∀ ω t, (∀ s ≤ t, δ ≤ V s ω) → H t ω = f' (V t ω) * b t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s ≤ t, δ < V s ω) → f (V t ω) = f c
      + ∫ s in Set.Ioc 0 t, (f' (V s ω) * a s ω + 1 / 2 * f'' (V s ω) * b s ω ^ 2) ∂timeMeasure
      + localItoMod hW hH t ω := by
  have hbL : PathwiseSquareIntegrable ℱ T b := .ofContinuous hb hbc
  have hB := IsBrownianFamily.singleton hW
  -- `f` as a function of time and of a state with one coordinate
  have hfC : ContDiffOn ℝ 2 f (Set.Ioi 0) := fun x hx ↦ (hf x hx).contDiffWithinAt
  have hf'' : ContinuousOn f'' (Set.Ioi 0) := by
    refine (((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1
      hfC).2.2.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).congr fun x hx ↦ ?_
    have he : deriv f =ᶠ[𝓝 x] f' := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using (h1 y hy).deriv
    exact ((h2 x hx).congr_of_eventuallyEq he).deriv.symm
  have hs : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ) (Prod.snd ⁻¹' Set.Ioi 0) :=
    continuous_snd.continuousOn
  have hC := HasC12On.of_scalar (f := fun _ x ↦ f x) (f_t := fun _ _ ↦ 0)
    (f_x := fun _ x ↦ f' x) (f_xx := fun _ x ↦ f'' x) (U := Prod.snd ⁻¹' Set.Ioi 0)
    (fun p _ ↦ hasDerivAt_const p.1 (f p.2)) (fun p hp ↦ h1 p.2 hp) (fun p hp ↦ h2 p.2 hp)
    ((HasDerivAt.continuousOn (s := Set.Ioi 0) h1).comp hs fun _ h ↦ h) continuousOn_const
    ((HasDerivAt.continuousOn (s := Set.Ioi 0) h2).comp hs fun _ h ↦ h) (hf''.comp hs fun _ h ↦ h)
  -- the time to stop is the exit from `(δ, ∞)`
  have hτ : IsStop ℱ (exitCap T V (Set.Ioi δ)) := isStop_exitCap isOpen_Ioi hV hVc
  have hmem (ω : Ω) (t : ℝ≥0) (ht : 0 < t) (htτ : t ≤ exitCap T V (Set.Ioi δ) ω) :
      ∀ s ≤ t, δ ≤ V s ω := fun s hst ↦
    mem_of_le_exitCap (hVc ω) isClosed_Ici Set.Ioi_subset_Ici_self
      (Set.Ioi_subset_Ici_self (mem_of_lt_exitCap (ht.trans_le htτ))) (hst.trans htτ)
  have hinit : ∀ᵐ ω ∂μ, δ ≤ V 0 ω → V 0 ω = c := by
    filter_upwards [heq, localItoMod_zero_ae hW hWc hbL] with ω h h0 hδ0
    rw [h 0 zero_le fun s hs' ↦ by rwa [nonpos_iff_eq_zero.1 hs'], h0]
    simp [driftPath]
  have hX : IsItoProcessUntil hB T (exitCap T V (Set.Ioi δ)) (fun _ : Unit ↦ V 0) (fun _ ↦ a)
      (fun _ _ ↦ b) (fun _ ↦ V) := by
    refine ⟨fun _ ↦ hV, fun _ ↦ hVc, fun _ ↦
      StronglyAdapted.isStronglyPredictable_of_leftContinuous ha fun ω _ ↦
        (hac ω).continuousWithinAt,
      ae_of_all _ fun ω _ ↦ (hac ω).integrableOn_Ioc, fun _ _ ↦ hbL, ?_⟩
    filter_upwards [heq, hinit, localItoMod_zero_ae hW hWc hbL] with ω h hc h0 t ht _
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    change V t ω = V 0 ω + ∫ s in Set.Ioc 0 t, a s ω ∂timeMeasure + localItoMod hW hbL t ω
    rcases eq_zero_or_pos t with rfl | htp
    · simp [h0]
    · have hm := hmem ω t htp ht
      rw [h t (ht.trans (exitCap_le _ _ ω)) hm, hc (hm 0 zero_le)]
      rfl
  have hgEq : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ exitCap T V (Set.Ioi δ) ω →
      H s ω = f' (V s ω) * b s ω := ae_of_all _ fun ω ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsT hsτ
    exact hHV ω s (hmem ω s hsT.1 hsτ)
  filter_upwards [ito_formula_predictable (ι := Unit) (J := Unit) hB (fun _ ↦ hWc)
    ((isOpen_Ioi.preimage continuous_snd).preimage (by fun_prop)) hC
    (fun _ ↦ (hV 0).measurable) hτ (fun ω ↦ exitCap_le _ _ ω) hX (g := fun _ _ ↦ H)
    (fun _ _ ↦ hH) (hgEq.mono fun ω h ↦ h.mono fun s hs' hsτ _ _ _ ↦ hs' hsτ), hinit]
    with ω h hc t ht hs'
  have key := h t (le_exitCap isOpen_Ioi (hVc ω) ht hs') fun s hst ↦ hδ.trans (hs' s hst)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at key
  rw [key, hc (hs' 0 zero_le).le]
  refine congrArg₂ (· + ·) (congrArg (f c + ·)
    (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)) rfl
  simp only [itoDriftND, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, zero_add]
  ring

end MathFinLib.FilteredIto.CommonIto
