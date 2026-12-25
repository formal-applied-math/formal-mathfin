/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.StochasticFubini
public import MathFinLib.Probability.Analysis.JointVersion
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPathCLM

/-!
# Stochastic Fubini for the Itô integral process

`stochFubini_ofCLM` commutes a parameter integral with a continuous linear stochastic integral at
one horizon. The integral *process* `t ↦ ∫₀ᵗ φ dB` is, at each time `t`, such a map
(`itoProcessCLM`, on a supplied filtration), so the parameter integral of the processes is the
process of the parameter integral in `L²(μ)` at each time `t ≤ T`
(`stochFubini_itoProcessCLM`). The statement the HJM bond dynamics need is the pathwise one:
almost surely, **for all `t` at once**, `∫ X_t(φ u) dν(u) = X_t(g)`, with the processes taken in
continuous versions.
`stochFubini_process` proves that statement **for given versions** `X u` of the integral processes
of `φ u` which are jointly measurable in `(u, ω)`, jointly integrable at each time, and dominated
by an integrable bound, with a continuous version `Y` of the process of the integrated integrand
`g`. The a.s. equality for all `t` follows from the equality at each time (`coeFn_integral_ae_eq`
on `Ω`), the continuity of both sides in `t` (dominated convergence for the parameter integral),
and density of a countable set of times.

`stochFubini_exists_versions` removes the hypotheses on the versions. The continuous
modification `itoContinuousMod (φ u)` is chosen for each `u` separately, so it is not measurable in
`u`; instead the path of the Itô integral is made a *linear* object, `itoPathCLM : L²(trim_T) →L
Lp C([0, T], ℝ) 2 μ` (`CommonPathCLM`, with norm at most `2` by Doob's `L²` inequality), the
family `u ↦ itoPathCLM (φ u)` is an `Lp`-valued family, and `Lp.exists_jointVersion_ae` gives it a
jointly strongly measurable version `f : A × Ω → C([0, T], ℝ)`. Then `X u t ω := f (u, ω) t` is
jointly measurable, continuous in `t` for **every** `(u, ω)`, a version of the integral process of
`φ u` for `ν`-almost every `u`, and dominated by `‖f (u, ω)‖`, which is `ν`-integrable for
almost every `ω` because `E ∫ ‖f (u, ω)‖ dν ≤ 2 ∫ ‖φ u‖ dν`. All hypotheses of
`stochFubini_process` hold.

**What is not proved**: the statement is for a probability space, a continuous Brownian path
(`hBcont`) and a Bochner integrable family `φ` of `L²(trim_T)` classes with a jointly integrable
family of representatives `ψ` and a class `g` representing `s ↦ ∫ ψ u s dν` (hypotheses, as in
`stochFubini_ofCLM`); the versions `X` are obtained by choice, not given by a formula, and agree
with `itoContinuousMod (φ u)` only up to a `μ`-null set for each `u`. Nothing here covers a
non-Brownian or non-`L²` integrator. For bounded integrands and a general integrator, for example a
semimartingale, `IsIntegralOperator.stochFubini`
(`Probability/Martingales/Semimartingale/StochasticFubini`) has the equation at one time, for given
measurable versions.

## Main results

* `stochFubini_itoProcessCLM`: for each `t`, `∫ u, itoProcessCLM (φ u) t ∂ν = itoProcessCLM g t`
  in `L²(μ)`, on any filtration.
* `ae_forall_eq_of_countable_dense`: two a.s. continuous processes that agree a.s. at each
  time of a countable dense set agree a.s. at all times of `[0, T]`.
* `stochFubini_process`: the pathwise-in-`t` identity for given continuous, jointly measurable,
  dominated versions.
* `stochFubini_exists_versions`: such versions exist for every Bochner integrable `φ` with jointly
  integrable representatives, over a Brownian motion with continuous paths, so the pathwise-in-`t`
  identity holds with no hypothesis on the versions.

## References

* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], Thm 2.2
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

stochastic Fubini theorem, Itô integral process, continuous modification, dominated convergence,
MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto
open scoped NNReal ENNReal

namespace MathFinLib
namespace StochasticFubini

section Process

open CommonL2 CommonPredictable CommonProcessGeneral

variable {A Ω : Type*} {mA : MeasurableSpace A} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure A} [SFinite ν]

/-- **Stochastic Fubini for the Itô integral process at a fixed time `t`**, on a supplied
filtration: the parameter integral of the time-`t` Itô integrals `∫ u, (∫₀ᵗ φ u dB) ∂ν` is the
time-`t` Itô integral of any `g ∈ L²(trim_T)` representing `s ↦ ∫ u, ψ u s ∂ν`. -/
theorem stochFubini_itoProcessCLM (hB : IsFilteredPreBrownian B ℱ μ) (T t : ℝ≥0)
    (φ : A → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : Integrable φ ν) (ψ : A → ℝ≥0 × Ω → ℝ)
    (hψ : JointIntegrable ψ ν (trimMeasureT (μ := μ) T ℱ))
    (hφψ : ∀ᵐ u ∂ν, ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] ψ u)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) T ℱ] fun s ↦ ∫ u, ψ u s ∂ν) :
    ∫ u, itoProcessCLM hB T t (φ u) ∂ν = itoProcessCLM hB T t g :=
  stochFubini_ofCLM (itoProcessCLM hB T t) φ hφ ψ hψ hφψ g hg

omit [IsProbabilityMeasure μ] in
/-- **Two a.s. continuous processes that agree a.s. at each time of a countable dense set agree
a.s. at every time of `[0, T]`** (`0 < T`). -/
theorem ae_forall_eq_of_countable_dense {T : ℝ≥0} (hT0 : 0 < T) {D : Set ℝ≥0}
    (hDc : D.Countable) (hDd : Dense D) {F G : ℝ≥0 → Ω → ℝ}
    (hF : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ F t ω) (Icc 0 T))
    (hG : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ G t ω) (Icc 0 T))
    (hFG : ∀ t ∈ D ∩ Ioo 0 T, ∀ᵐ ω ∂μ, F t ω = G t ω) :
    ∀ᵐ ω ∂μ, ∀ t, t ≤ T → F t ω = G t ω := by
  have hD : ∀ᵐ ω ∂μ, ∀ t ∈ D ∩ Ioo 0 T, F t ω = G t ω :=
    (ae_ball_iff (hDc.mono inter_subset_left)).2 hFG
  have hsub : Icc 0 T ⊆ closure (D ∩ Ioo 0 T) := by
    rw [← closure_Ioo hT0.ne]
    refine closure_minimal ?_ isClosed_closure
    have := hDd.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ≥0)) (b := T))
    rwa [inter_comm] at this
  filter_upwards [hF, hG, hD] with ω hFω hGω hDω t ht
  exact EqOn.of_subset_closure (s := D ∩ Ioo 0 T) (fun x hx ↦ hDω x hx) hFω hGω
    (fun x hx ↦ ⟨zero_le, hx.2.2.le⟩) hsub ⟨zero_le, ht⟩

/-- **Stochastic Fubini for the Itô integral process, pathwise in `t`, for given versions.**
Let `φ : A → L²(trim_T)` be Bochner integrable with jointly integrable representatives `ψ`,
`g ∈ L²(trim_T)` represent `s ↦ ∫ u, ψ u s ∂ν`, `X u` be a version of the integral process of
`φ u` and `Y` a continuous version of that of `g`. If the versions `X u t ω` are jointly
measurable in `(u, ω)`, jointly integrable at each time, a.s. continuous in `t` for a.e. `u`, and
dominated for a.e. `ω` by an integrable function of `u`, then almost surely, for all `t ≤ T` at
once, `∫ u, X u t ω ∂ν = Y t ω`. The versions are required only for `ν`-almost every `u`.

The existence of such versions is `stochFubini_exists_versions`. -/
theorem stochFubini_process (hB : IsFilteredPreBrownian B ℱ μ) {T : ℝ≥0} (hT0 : 0 < T)
    (φ : A → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : Integrable φ ν) (ψ : A → ℝ≥0 × Ω → ℝ)
    (hψ : JointIntegrable ψ ν (trimMeasureT (μ := μ) T ℱ))
    (hφψ : ∀ᵐ u ∂ν, ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] ψ u)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) T ℱ] fun s ↦ ∫ u, ψ u s ∂ν)
    (X : A → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ u ∂ν, ∀ t ≤ T, X u t =ᵐ[μ] itoProcessCLM hB T t (φ u))
    (hY : ∀ t ≤ T, Y t =ᵐ[μ] itoProcessCLM hB T t g)
    (hYc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T))
    (hXm : ∀ t, Measurable fun p : A × Ω ↦ X p.1 t p.2)
    (hXint : ∀ t ≤ T, JointIntegrable (fun u ω ↦ X u t ω) ν μ)
    (hXc : ∀ᵐ ω ∂μ, ∀ᵐ u ∂ν, ContinuousOn (fun t ↦ X u t ω) (Icc 0 T))
    (bound : A → Ω → ℝ) (hbound_int : ∀ᵐ ω ∂μ, Integrable (fun u ↦ bound u ω) ν)
    (hbound : ∀ᵐ ω ∂μ, ∀ᵐ u ∂ν, ∀ t ≤ T, ‖X u t ω‖ ≤ bound u ω) :
    ∀ᵐ ω ∂μ, ∀ t, t ≤ T → ∫ u, X u t ω ∂ν = Y t ω := by
  have hfix (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, ∫ u, X u t ω ∂ν = Y t ω := by
    have h1 := coeFn_integral_ae_eq (m := μ) (fun u ↦ itoProcessCLM hB T t (φ u))
      ((itoProcessCLM hB T t).integrable_comp hφ) (fun u ω ↦ X u t ω) (hXint t ht)
      (hX.mono fun u hu ↦ (hu t ht).symm)
    rw [stochFubini_itoProcessCLM hB T t φ hφ ψ hψ hφψ g hg] at h1
    filter_upwards [h1, hY t ht] with ω h1 h2 using (h1.symm.trans h2.symm)
  have hFc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ ∫ u, X u t ω ∂ν) (Icc 0 T) := by
    filter_upwards [hXc, hbound_int, hbound] with ω h1 h2 h3
    exact continuousOn_of_dominated (bound := fun u ↦ bound u ω)
      (fun t _ ↦ ((hXm t).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun t ht ↦ h3.mono fun u hu ↦ hu t ht.2) h2 h1
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  exact ae_forall_eq_of_countable_dense hT0 hDc hDd hFc hYc fun t ht ↦ hfix t ht.2.2.le

/-- **The pathwise stochastic Fubini theorem for the Itô integral process.** Let
`φ : A → L²(trim_T)` be Bochner integrable with jointly integrable representatives `ψ`, and
`g ∈ L²(trim_T)` represent `s ↦ ∫ u, ψ u s ∂ν`. Then there are versions `X u` of the Itô integral
processes of `φ u` (for `ν`-almost every `u`) that are jointly measurable in `(u, ω)` at each time
and continuous in `t` on `[0, T]` for **every** `(u, ω)`, such that, almost surely, for all
`t ≤ T` at once, the parameter integral of the versions is the continuous modification of the
process of the integrated integrand: `∫ u, X u t ω ∂ν = itoContinuousMod g t ω`.

The versions come from a jointly measurable representative of the `Lp`-valued family
`u ↦ itoPathCLM (φ u)` (`Lp.exists_jointVersion_ae`); `stochFubini_process` then applies with the
bound `‖f (u, ω)‖`, which is integrable by the norm bound `‖itoPathCLM φ‖ ≤ 2 ‖φ‖`. -/
theorem stochFubini_exists_versions (hB : IsFilteredPreBrownian B ℱ μ) {T : ℝ≥0} (hT0 : 0 < T)
    (hBmeas : ∀ u, Measurable (B u)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (φ : A → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (hφ : Integrable φ ν) (ψ : A → ℝ≥0 × Ω → ℝ)
    (hψ : JointIntegrable ψ ν (trimMeasureT (μ := μ) T ℱ))
    (hφψ : ∀ᵐ u ∂ν, ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] ψ u)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) T ℱ] fun s ↦ ∫ u, ψ u s ∂ν) :
    ∃ X : A → ℝ≥0 → Ω → ℝ, (∀ t, Measurable fun p : A × Ω ↦ X p.1 t p.2) ∧
      (∀ u ω, ContinuousOn (fun t ↦ X u t ω) (Icc 0 T)) ∧
      (∀ᵐ u ∂ν, ∀ t ≤ T, X u t =ᵐ[μ] itoProcessCLM hB T t (φ u)) ∧
      ∀ᵐ ω ∂μ, ∀ t, t ≤ T →
        ∫ u, X u t ω ∂ν = CommonContinuous.itoContinuousMod T hBmeas g t ω := by
  obtain ⟨f, hfm, hfF⟩ := Lp.exists_jointVersion_ae (μ := μ) (ν := ν)
    (F := fun u ↦ CommonPathCLM.itoPathCLM hB T hBmeas hBcont (φ u))
    ((CommonPathCLM.itoPathCLM hB T hBmeas hBcont).continuous.comp_aestronglyMeasurable
      hφ.aestronglyMeasurable)
  obtain ⟨X, hXdef⟩ : ∃ X : A → ℝ≥0 → Ω → ℝ,
      ∀ u t ω, X u t ω = f (u, ω) (Set.projIcc (0 : ℝ≥0) T zero_le t) := ⟨_, fun _ _ _ ↦ rfl⟩
  have hXm (t : ℝ≥0) : Measurable fun p : A × Ω ↦ X p.1 t p.2 := by
    simp only [hXdef]
    exact (ContinuousMap.measurable_eval (Set.projIcc (0 : ℝ≥0) T zero_le t)).comp hfm.measurable
  have hXcont (u : A) (ω : Ω) : ContinuousOn (fun t ↦ X u t ω) (Icc 0 T) := by
    simp only [hXdef]
    exact ((f (u, ω)).continuous.comp continuous_projIcc).continuousOn
  have hX : ∀ᵐ u ∂ν, ∀ t ≤ T, X u t =ᵐ[μ] itoProcessCLM hB T t (φ u) := by
    filter_upwards [hfF] with u hu t ht
    filter_upwards [hu, CommonPathCLM.itoPathCLM_apply_ae hB T hBmeas hBcont (φ u),
      CommonContinuous.itoContinuousMod_modification hB T hBmeas hBcont (φ u) ht]
      with ω h1 h2 h3
    rw [hXdef, h1, Set.projIcc_of_mem _ (show t ∈ Icc (0 : ℝ≥0) T from ⟨zero_le, ht⟩)]
    exact (h2 ⟨t, ⟨zero_le, ht⟩⟩).trans h3
  -- the norm of the path is integrable on the product
  have hnorm : ∀ᵐ u ∂ν, ∫ ω, ‖f (u, ω)‖ ∂μ ≤ 2 * ‖φ u‖ := by
    filter_upwards [hfF] with u hu
    calc ∫ ω, ‖f (u, ω)‖ ∂μ
        = ∫ ω, ‖CommonPathCLM.itoPathCLM hB T hBmeas hBcont (φ u) ω‖ ∂μ :=
          integral_congr_ae (hu.mono fun ω h ↦ congrArg (‖·‖) h)
      _ ≤ ‖CommonPathCLM.itoPathCLM hB T hBmeas hBcont (φ u)‖ :=
          CommonPathCLM.integral_norm_le_norm_lp_two _
      _ ≤ 2 * ‖φ u‖ := CommonPathCLM.norm_itoPathCLM_apply_le hB T hBmeas hBcont (φ u)
  have hfint : Integrable (fun p : A × Ω ↦ ‖f p‖) (ν.prod μ) := by
    refine (integrable_prod_iff hfm.norm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hfF] with u hu
      exact ((Lp.memLp (CommonPathCLM.itoPathCLM hB T hBmeas hBcont (φ u))).integrable
        one_le_two).norm.congr (hu.mono fun ω h ↦ congrArg (‖·‖) h.symm)
    · refine Integrable.mono' (hφ.norm.const_mul 2)
        (hfm.norm.norm.integral_prod_right').aestronglyMeasurable ?_
      filter_upwards [hnorm] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _)]
      simpa only [norm_norm] using hu
  have hXint (t : ℝ≥0) : JointIntegrable (fun u ω ↦ X u t ω) ν μ := by
    refine Integrable.mono' (g := fun p : A × Ω ↦ ‖f p‖) hfint ?_ (ae_of_all _ fun p ↦ ?_)
    · exact (hXm t).aestronglyMeasurable
    · show ‖X p.1 t p.2‖ ≤ ‖f p‖
      rw [hXdef]
      exact ContinuousMap.norm_coe_le_norm (f p) _
  refine ⟨X, hXm, hXcont, hX, ?_⟩
  exact stochFubini_process hB hT0 φ hφ ψ hψ hφψ g hg X
    (CommonContinuous.itoContinuousMod T hBmeas g) hX
    (fun t ht ↦ CommonContinuous.itoContinuousMod_modification hB T hBmeas hBcont g ht)
    (CommonContinuous.itoContinuousMod_continuousOn hB T hBmeas hBcont g) hXm (fun t _ ↦ hXint t)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun u ↦ hXcont u ω) (fun u ω ↦ ‖f (u, ω)‖)
    hfint.prod_left_ae
    (ae_of_all _ fun ω ↦ ae_of_all _ fun u t _ ↦ by
      simp only [hXdef]
      exact ContinuousMap.norm_coe_le_norm (f (u, ω)) _)

end Process

end StochasticFubini
end MathFinLib
