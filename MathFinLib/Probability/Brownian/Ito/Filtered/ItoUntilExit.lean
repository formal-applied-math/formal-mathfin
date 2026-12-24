/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormula
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Exit times from open sets and Itô's formula up to an exit

A function that is `C²` only on an open set `U` can be used in Itô's formula as long as the state
stays in a compact subset of `U`: near such a compact it agrees with a test function that is `C²`
and compactly supported on the whole space. The time to stop is the exit time `exitCap T X V` of a
continuous adapted process `X` from an open set `V` with compact closure in `U`, capped at `T`.

The last theorem is the scalar case with the open half-line. Let `V` be a continuous adapted process
that solves `dV = a dt + b dW`, `V_0 = c`, as long as it is at least `δ > 0`, and let `f` be `C²` on
`(0, ∞)`, with no condition at zero. Almost surely

`f(V_t) = f(c) + ∫₀ᵗ (f'(V) a + ½ f''(V) b²) ds + ∫₀ᵗ H dW`

at all times `t ≤ T` with `V > δ` on `[0, t]`, for every integrand `H` that equals `f'(V) b` while
`V ≥ δ`. The integrand may be anything afterwards, so one integral serves all levels `δ`.

## Main definitions

* `exitCap`: the exit time from a set, capped at the horizon.

## Main results

* `exists_itoTest_eventuallyEq`: a function `C²` on an open set agrees near a compact subset with a
  test function for Itô's formula.
* `isStop_exitCap`, `mem_of_le_exitCap`, `exitCap_cases`: the capped exit time from an open set is a
  stopping time, the process is in the closure of the set up to it, and at that time it is outside
  the set unless it stayed inside up to `T`.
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
  MathFinLib.FilteredIto.CommonStopping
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

section ExitTime

variable {E : Type*} {X : ℝ≥0 → Ω → E} {V : Set E} {ω : Ω}

/-- The first time at which the path is outside `V`, capped at `T`. For a continuous path and an
open `V` it is attained. `CommonOptional.exitTime` is another time: the infimum of the rational
times in `[0, T]` at which a real process is at least a level. -/
def exitCap (T : ℝ≥0) (X : ℝ≥0 → Ω → E) (V : Set E) (ω : Ω) : ℝ≥0 :=
  (min (T : WithTop ℝ≥0) (hittingAfter X Vᶜ 0 ω)).untopA

omit mΩ in
theorem coe_exitCap (X : ℝ≥0 → Ω → E) (V : Set E) (ω : Ω) :
    (exitCap T X V ω : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) (hittingAfter X Vᶜ 0 ω) :=
  MathFinLib.coe_untopA_min _ _

omit mΩ in
theorem exitCap_le (X : ℝ≥0 → Ω → E) (V : Set E) (ω : Ω) : exitCap T X V ω ≤ T :=
  WithTop.coe_le_coe.1 ((coe_exitCap X V ω).le.trans (min_le_left _ _))

omit mΩ in
theorem mem_of_lt_exitCap {s : ℝ≥0} (hs : s < exitCap T X V ω) : X s ω ∈ V := by
  by_contra h
  have h1 := hittingAfter_le_of_mem (zero_le (a := s)) (show X s ω ∈ Vᶜ from h)
  have h2 := (coe_exitCap (T := T) X V ω).le.trans (min_le_right _ _)
  exact hs.not_ge (WithTop.coe_le_coe.1 (h2.trans h1))

variable [TopologicalSpace E]

omit mΩ in
/-- Up to and including its exit time from `V` the process is in each closed set that contains `V`
and the starting point. -/
theorem mem_of_le_exitCap {K : Set E} (hc : Continuous fun t ↦ X t ω) (hK : IsClosed K)
    (hVK : V ⊆ K) (h0 : X 0 ω ∈ K) {s : ℝ≥0} (hs : s ≤ exitCap T X V ω) : X s ω ∈ K := by
  rcases hs.lt_or_eq with h | h
  · exact hVK (mem_of_lt_exitCap h)
  rcases eq_or_ne s 0 with rfl | hs0
  · exact h0
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs0⟩
  refine hK.mem_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio s)))
    (eventually_nhdsWithin_of_forall fun r hr ↦ hVK (mem_of_lt_exitCap (T := T) (ω := ω) ?_))
  exact h ▸ hr

omit mΩ in
/-- A time up to which the process is in the open set `V` is at most the exit time. -/
theorem le_exitCap (hV : IsOpen V) (hc : Continuous fun t ↦ X t ω) {t : ℝ≥0} (ht : t ≤ T)
    (h : ∀ s ≤ t, X s ω ∈ V) : t ≤ exitCap T X V ω := by
  apply WithTop.coe_le_coe.1
  rw [coe_exitCap, le_min_iff]
  refine ⟨WithTop.coe_le_coe.2 ht, le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨s, hs, hsV⟩ := (MathFinLib.hittingAfter_le_iff_of_isClosed hV.isClosed_compl hc 0 t).1
    hlt.le
  exact hsV (h s hs.2)

omit mΩ in
/-- If the process has not left `V` by the time `T`, the capped exit time is `T`; otherwise it is
outside `V` at that time. -/
theorem exitCap_cases (hV : IsOpen V) (hc : Continuous fun t ↦ X t ω) :
    (exitCap T X V ω = T ∧ ∀ s ≤ T, X s ω ∈ V) ∨ X (exitCap T X V ω) ω ∉ V := by
  by_cases h : ∀ s ≤ T, X s ω ∈ V
  · exact Or.inl ⟨le_antisymm (exitCap_le X V ω) (le_exitCap hV hc le_rfl h), h⟩
  · refine Or.inr ?_
    push Not at h
    obtain ⟨s, hs, hsV⟩ := h
    have hle : hittingAfter X Vᶜ 0 ω ≤ T :=
      (hittingAfter_le_of_mem (zero_le (a := s)) hsV).trans (WithTop.coe_le_coe.2 hs)
    exact MathFinLib.hittingAfter_mem_of_isClosed hV.isClosed_compl hc (n := 0)
      ((coe_exitCap X V ω).trans (min_eq_right hle)).symm

end ExitTime

theorem isStop_exitCap {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E} {V : Set E} (hV : IsOpen V) (ha : ∀ t, StronglyMeasurable[ℱ t] (X t))
    (hc : ∀ ω, Continuous fun t ↦ X t ω) : IsStop ℱ (exitCap T X V) :=
  isStop_cap (MathFinLib.isStoppingTime_hittingAfter_of_isClosed (fun t ↦ (ha t).measurable) hc
    hV.isClosed_compl) T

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
  -- test functions of one coordinate that agree with `f` on `[δ, r]`
  let P : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hU : IsOpen (P ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage P.continuous
  have hPx (x : Unit → ℝ) (hx : 0 < P x) : fderiv ℝ (fun y ↦ f (P y)) =ᶠ[𝓝 x]
      fun y ↦ f' (P y) • P := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((h1 (P y) hy).comp_hasFDerivAt y P.hasFDerivAt).fderiv
  have hP1 : P (Pi.single () 1) = 1 := by simp [P]
  have hex (r : ℕ) : ∃ (F : (Unit → ℝ) → ℝ) (C₁ C₂ : ℝ), ItoTest F C₁ C₂ ∧ ∀ x : Unit → ℝ,
      x () ∈ Set.Icc δ (r : ℝ) →
      F x = f (x ()) ∧ pd F () x = f' (x ()) ∧ pd2 F () () x = f'' (x ()) := by
    obtain ⟨F, C₁, C₂, hF, he⟩ := exists_itoTest_eventuallyEq hU
      (isCompact_univ_pi fun _ : Unit ↦ isCompact_Icc (a := δ) (b := (r : ℝ)))
      (fun x hx ↦ hδ.trans_le (hx () trivial).1) (g := fun y ↦ f (P y))
      fun x hx ↦ (hf _ hx).comp x P.contDiff.contDiffAt
    refine ⟨F, C₁, C₂, hF, fun x hx ↦ ?_⟩
    have hx0 : 0 < P x := hδ.trans_le hx.1
    have he := he x fun _ _ ↦ hx
    have e1 := hPx x hx0
    have e2 : fderiv ℝ (fderiv ℝ (fun y ↦ f (P y))) x = (f'' (P x) • P).smulRight P := by
      rw [e1.fderiv_eq]
      exact (((h2 (P x) hx0).comp_hasFDerivAt x P.hasFDerivAt).smul_const P).fderiv
    refine ⟨he.eq_of_nhds, ?_, ?_⟩
    · rw [pd, he.fderiv_eq, e1.eq_of_nhds, _root_.smul_apply, hP1, smul_eq_mul, mul_one]
      rfl
    · rw [pd2, he.fderiv.fderiv_eq (𝕜 := ℝ), e2]
      simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, hP1, smul_eq_mul, mul_one]
      rfl
  choose F C₁ C₂ hF hFf using hex
  choose hI hIto using fun r : ℕ ↦ ito_formula_localState (T := T) hB (fun _ ↦ hWc)
    (y := fun _ _ ↦ c) (fun _ ↦ measurable_const) (a := fun _ ↦ a) (fun _ ↦ ha) (fun _ ↦ hac)
    (b := fun _ _ ↦ b) (fun _ _ ↦ hb) (fun _ _ ↦ hbc) (hF r)
  -- the state of the library is `V` as long as `V ≥ δ`
  have hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s ≤ t, δ ≤ V s ω) → localState hB (fun _ _ ↦ c) (fun _ ↦ a)
      (fun _ _ ↦ hbL) () t ω = V t ω := by
    filter_upwards [heq] with ω h t ht hs
    rw [h t ht hs]
    simp [localState]
  have hInt (r : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ exitCap T V (Set.Ioo δ r) ω →
      localItoMod hW (hI r () ()) t ω = localItoMod hW hH t ω := by
    refine localItoMod_eq_until hW hWc (hI r () ()) hH (isStop_exitCap isOpen_Ioo hV hVc) ?_
    filter_upwards [hY] with ω h t ht hτ
    -- up to a positive time before the exit the process is in `[δ, r]`
    have h0 : V 0 ω ∈ Set.Icc δ (r : ℝ) :=
      Set.Ioo_subset_Icc_self (mem_of_lt_exitCap (ht.1.trans_le hτ))
    have hm (s : ℝ≥0) (hs : s ≤ t) : V s ω ∈ Set.Icc δ (r : ℝ) :=
      mem_of_le_exitCap (hVc ω) isClosed_Icc Set.Ioo_subset_Icc_self h0 (hs.trans hτ)
    have hVt := h t ht.2 fun s hs ↦ (hm s hs).1
    rw [hHV ω t fun s hs ↦ (hm s hs).1]
    rw [(hFf r _ (by rw [hVt]; exact hm t le_rfl)).2.1, hVt]
  filter_upwards [hY, ae_all_iff.2 hInt, ae_all_iff.2 hIto, localItoMod_zero_ae hW hWc hbL, heq]
    with ω hYω hIω hFω h0 hω t ht hs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (hVc ω).continuousOn
  obtain ⟨r, hr⟩ := exists_nat_gt C
  have hm (s : ℝ≥0) (hst : s ≤ t) : V s ω ∈ Set.Ioo δ r :=
    ⟨hs s hst, ((le_abs_self _).trans (hC s ⟨zero_le, hst⟩)).trans_lt hr⟩
  have hVs (s : ℝ≥0) (hst : s ≤ t) := hYω s (hst.trans ht) fun u hu ↦ (hs u (hu.trans hst)).le
  have hFs (s : ℝ≥0) (hst : s ≤ t) := hFf r
    (fun i ↦ localState hB (fun _ _ ↦ c) (fun _ ↦ a) (fun _ _ ↦ hbL) i s ω)
    (by rw [hVs s hst]; exact Set.Ioo_subset_Icc_self (hm s hst))
  have hc : V 0 ω = c := by
    have := hω 0 zero_le fun s hs' ↦ (hs s (hs'.trans zero_le)).le
    rw [this, h0]
    simp [driftPath]
  have hF0 := (hFf r (fun _ ↦ c) (by rw [← hc]; exact Set.Ioo_subset_Icc_self (hm 0 zero_le))).1
  have key := hFω r t ht
  rw [(hFs t le_rfl).1, hVs t le_rfl, hF0] at key
  rw [key]
  congr 1
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs' ↦ ?_
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [(hFs s hs'.2).2.1, (hFs s hs'.2).2.2, hVs s hs'.2]
    ring
  · simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact hIω r t ht (le_exitCap isOpen_Ioo (hVc ω) ht hm)

end MathFinLib.FilteredIto.CommonIto
