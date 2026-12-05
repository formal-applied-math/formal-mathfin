/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.StochasticFubini
public import MathFin.Probability.Brownian.Ito.Filtered.CommonContinuous

/-!
# Stochastic Fubini for the Itô integral process

`stochFubini_ofCLM` commutes a parameter integral with a continuous linear stochastic integral at
one horizon. The integral *process* `t ↦ ∫₀ᵗ φ dB` is, at each time `t`, such a map
(`itoProcessCLM`, on a supplied filtration), so the parameter integral of the processes is the
process of the parameter integral in `L²(μ)` at each time `t ≤ T`
(`stochFubini_itoProcessCLM`). The statement the HJM bond dynamics need is the pathwise one:
almost surely, **for all `t` at once**, `∫ X_t(φ u) dν(u) = X_t(g)`, with the processes taken in
continuous versions. `stochFubini_process` proves that statement **for given versions** `X u` of
the integral processes of `φ u` which are jointly measurable in `(u, ω)`, jointly integrable at
each time, and dominated by an integrable bound, with a continuous version `Y` of the process of
the integrated integrand `g`. The a.s. equality for all `t` follows from the equality at each
time (`coeFn_integral_ae_eq` on `Ω`), the continuity of both sides in `t` (dominated convergence
for the parameter integral), and density of a countable set of times.

**What is not proved**: that such a jointly measurable, dominated family of continuous versions
exists for a Bochner integrable family `φ`. The continuous version of
`CommonContinuous.itoContinuousMod` is built by a choice of approximating simple processes for each
`φ u` separately, so its measurability in `u` is not available; a jointly measurable version needs
the approximation to be chosen measurably in `u` and a Doob maximal bound to produce the dominating
function. `stochFubini_process` takes the versions, their joint measurability and the bound as
hypotheses, and the blueprint node `thm:stochastic-fubini-process` stays on the frontier.

## Main results

* `stochFubini_itoProcessCLM`: for each `t`, `∫ u, itoProcessCLM (φ u) t ∂ν = itoProcessCLM g t`
  in `L²(μ)`, on any filtration.
* `exists_ae_forall_eq_of_countable_dense`: two a.s. continuous processes that agree a.s. at each
  time of a countable dense set agree a.s. at all times of `[0, T]`.
* `stochFubini_process`: the pathwise-in-`t` identity for given continuous, jointly measurable,
  dominated versions.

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
open MathFin.FilteredIto.CommonNoise MathFin.FilteredIto
open scoped NNReal ENNReal

namespace MathFin
namespace StochasticFubini

section Process

open CommonL2 CommonPredictable CommonProcessGeneral

variable {A Ω : Type*} {mA : MeasurableSpace A} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure A} [SFinite ν]

/-- **Stochastic Fubini for the Itô integral process at a fixed time `t`**, on a supplied
filtration: the parameter integral of the time-`t` Itô integrals `∫ u, (∫₀ᵗ φ u dB) ∂ν` is the
time-`t` Itô integral of any `g ∈ L²(trim_T)` representing `s ↦ ∫ u, ψ u s ∂ν`. -/
theorem stochFubini_itoProcessCLM (hB : IsFilteredPreBrownian B ℱ μ) (T t : ℝ≥0)
    (hBmeas : ∀ u, Measurable (B u)) (φ : A → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : Integrable φ ν) (ψ : A → ℝ≥0 × Ω → ℝ)
    (hψ : JointIntegrable ψ ν (trimMeasureT (μ := μ) T ℱ))
    (hφψ : ∀ u, ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] ψ u)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) T ℱ] fun s ↦ ∫ u, ψ u s ∂ν) :
    ∫ u, itoProcessCLM hB T t hBmeas (φ u) ∂ν = itoProcessCLM hB T t hBmeas g :=
  stochFubini_ofCLM (itoProcessCLM hB T t hBmeas) φ hφ ψ hψ hφψ g hg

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
once, `∫ u, X u t ω ∂ν = Y t ω`.

The existence of such versions is **not** proved here (see the module docstring); they are
hypotheses. -/
theorem stochFubini_process (hB : IsFilteredPreBrownian B ℱ μ) {T : ℝ≥0} (hT0 : 0 < T)
    (hBmeas : ∀ u, Measurable (B u)) (φ : A → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : Integrable φ ν) (ψ : A → ℝ≥0 × Ω → ℝ)
    (hψ : JointIntegrable ψ ν (trimMeasureT (μ := μ) T ℱ))
    (hφψ : ∀ u, ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] ψ u)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) T ℱ] fun s ↦ ∫ u, ψ u s ∂ν)
    (X : A → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ u, ∀ t ≤ T, X u t =ᵐ[μ] itoProcessCLM hB T t hBmeas (φ u))
    (hY : ∀ t ≤ T, Y t =ᵐ[μ] itoProcessCLM hB T t hBmeas g)
    (hYc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T))
    (hXm : ∀ t, Measurable fun p : A × Ω ↦ X p.1 t p.2)
    (hXint : ∀ t ≤ T, JointIntegrable (fun u ω ↦ X u t ω) ν μ)
    (hXc : ∀ᵐ ω ∂μ, ∀ᵐ u ∂ν, ContinuousOn (fun t ↦ X u t ω) (Icc 0 T))
    (bound : A → Ω → ℝ) (hbound_int : ∀ᵐ ω ∂μ, Integrable (fun u ↦ bound u ω) ν)
    (hbound : ∀ᵐ ω ∂μ, ∀ᵐ u ∂ν, ∀ t ≤ T, ‖X u t ω‖ ≤ bound u ω) :
    ∀ᵐ ω ∂μ, ∀ t, t ≤ T → ∫ u, X u t ω ∂ν = Y t ω := by
  have hfix (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, ∫ u, X u t ω ∂ν = Y t ω := by
    have h1 := coeFn_integral_ae_eq (m := μ) (fun u ↦ itoProcessCLM hB T t hBmeas (φ u))
      ((itoProcessCLM hB T t hBmeas).integrable_comp hφ) (fun u ω ↦ X u t ω) (hXint t ht)
      fun u ↦ (hX u t ht).symm
    rw [stochFubini_itoProcessCLM hB T t hBmeas φ hφ ψ hψ hφψ g hg] at h1
    filter_upwards [h1, hY t ht] with ω h1 h2 using (h1.symm.trans h2.symm)
  have hFc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ ∫ u, X u t ω ∂ν) (Icc 0 T) := by
    filter_upwards [hXc, hbound_int, hbound] with ω h1 h2 h3
    exact continuousOn_of_dominated (bound := fun u ↦ bound u ω)
      (fun t _ ↦ ((hXm t).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun t ht ↦ h3.mono fun u hu ↦ hu t ht.2) h2 h1
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  exact ae_forall_eq_of_countable_dense hT0 hDc hDd hFc hYc fun t ht ↦ hfix t ht.2.2.le

/-- **The pathwise stochastic Fubini theorem for the continuous modifications** of the Itô
integral processes: `stochFubini_process` with `X u = itoContinuousMod (φ u)` and
`Y = itoContinuousMod g`. The remaining hypotheses (`hXm`, `hXint`, `hXc`, `bound`) are exactly
the joint measurability and domination of the family of modifications, which are not proved. -/
theorem stochFubini_itoContinuousMod (hB : IsFilteredPreBrownian B ℱ μ) {T : ℝ≥0} (hT0 : 0 < T)
    (hBmeas : ∀ u, Measurable (B u)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (φ : A → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (hφ : Integrable φ ν) (ψ : A → ℝ≥0 × Ω → ℝ)
    (hψ : JointIntegrable ψ ν (trimMeasureT (μ := μ) T ℱ))
    (hφψ : ∀ u, ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] ψ u)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) T ℱ] fun s ↦ ∫ u, ψ u s ∂ν)
    (hXm : ∀ t, Measurable fun p : A × Ω ↦ CommonContinuous.itoContinuousMod T hBmeas (φ p.1) t p.2)
    (hXint : ∀ t ≤ T, JointIntegrable
      (fun u ω ↦ CommonContinuous.itoContinuousMod T hBmeas (φ u) t ω) ν μ)
    (hXc : ∀ᵐ ω ∂μ, ∀ᵐ u ∂ν,
      ContinuousOn (fun t ↦ CommonContinuous.itoContinuousMod T hBmeas (φ u) t ω) (Icc 0 T))
    (bound : A → Ω → ℝ) (hbound_int : ∀ᵐ ω ∂μ, Integrable (fun u ↦ bound u ω) ν)
    (hbound : ∀ᵐ ω ∂μ, ∀ᵐ u ∂ν, ∀ t ≤ T,
      ‖CommonContinuous.itoContinuousMod T hBmeas (φ u) t ω‖ ≤ bound u ω) :
    ∀ᵐ ω ∂μ, ∀ t, t ≤ T → ∫ u, CommonContinuous.itoContinuousMod T hBmeas (φ u) t ω ∂ν =
      CommonContinuous.itoContinuousMod T hBmeas g t ω :=
  stochFubini_process hB hT0 hBmeas φ hφ ψ hψ hφψ g hg
    (fun u t ω ↦ CommonContinuous.itoContinuousMod T hBmeas (φ u) t ω)
    (CommonContinuous.itoContinuousMod T hBmeas g)
    (fun u _ ht ↦ CommonContinuous.itoContinuousMod_modification hB T hBmeas hBcont (φ u) ht)
    (fun _ ht ↦ CommonContinuous.itoContinuousMod_modification hB T hBmeas hBcont g ht)
    (CommonContinuous.itoContinuousMod_continuousOn hB T hBmeas hBcont g) hXm hXint hXc bound
    hbound_int hbound

end Process

end StochasticFubini
end MathFin
