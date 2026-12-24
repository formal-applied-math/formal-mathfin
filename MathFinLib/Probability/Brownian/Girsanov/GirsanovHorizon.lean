/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.GirsanovPredictableTheta
public import MathFinLib.Probability.Brownian.ExpMartingaleBrownian
public import MathFinLib.Probability.Brownian.BrownianExpMoment
public import MathFinLib.Probability.Gaussian.GaussianMoments

/-! # The Girsanov drift and density after the horizon

The drift `∫₀^{t∧T} θ ds` of the Girsanov theorems stops at `T`, so after `T` the drift-corrected
process `B^θ_t = B_t + ∫₀^{t∧T} θ ds` moves as `B` does. A density `Z ≥ 0` known at `T` therefore
leaves the increments of `B` after `T` Brownian: every `exp(a·B^θ − ½a²t)` keeps the martingale step
under `Z·μ` past `T`. The density of the bounded theorem is such a `Z`.

## Main results

* `MathFinLib.aestronglyMeasurable_ZTpred`: the bounded Girsanov density is a.e. `𝓕_T`-measurable.
* `MathFinLib.setIntegral_expDrift_tail`: the exponential martingale step past the horizon.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.5.1
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.8

## Tags

Girsanov theorem, drift, horizon, exponential martingale, independent increments, MSC 60H05,
MSC 60J65, MSC 60G44
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.AdaptedDrift (driftPath)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open scoped NNReal ENNReal
open ItoIntegralL2 ItoIntegralCLM ItoIsometryAdapted ItoIntegralBrownian
open ItoIntegralRiemannBridge SimpleDoleansMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}

/-! ### The density is `𝓕_T`-measurable and Brownian increments are mean-one exponentials -/

section Assembly

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)

include hB in
/-- **`Z_T` is a.e. `𝓕_T`-measurable.** It is the a.e. limit along a subsequence
(`tendsto_ZTpred_ae_subseq`) of the simple Doléans densities of the marshalled approximants, each of
which is `𝓕_T`-measurable (`simpleDoleansExp_isMartingale`, adaptedness at `T`). -/
theorem aestronglyMeasurable_ZTpred (hBmeas : ∀ t, Measurable (B t)) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) {C : ℝ}
    (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) :
    AEStronglyMeasurable[natFiltration hBmeas T] (ZTpred hB T hBmeas hpred hbdd) μ := by
  obtain ⟨V, hV⟩ := exists_approxSeq (μ := μ) hBmeas T hpred hbdd
  have hC : 0 ≤ C := nonneg_of_bdd μ hbdd
  have hFB : IsFilteredPreBrownian B (natFiltration hBmeas) μ := hB.isFilteredPreBrownian hBmeas
  obtain ⟨ms, -, hms⟩ :=
    tendsto_ZTpred_ae_subseq hB T hBmeas hpred hbdd V hV (fun n ↦ n) tendsto_id
  let Zn : ℕ → Ω → ℝ := fun k ω ↦ simpleDoleansExp (X := B)
    (marshalPart hBmeas T (V (ms k)).val)
    (fun i ω ↦ -(clampM C (marshalMult hBmeas T (V (ms k)).val i ω)))
    ((marshalEndpoints hBmeas T (V (ms k)).val).card - 1) T ω
  have hZn (k : ℕ) : StronglyMeasurable[natFiltration hBmeas T] (Zn k) :=
    (simpleDoleansExp_isMartingale (X := B) (P := μ) (𝓕 := natFiltration hBmeas)
      (marshalPart hBmeas T (V (ms k)).val)
      (marshalPart_mono hBmeas T (V (ms k)).val (V (ms k)).property)
      (fun i ω ↦ -(clampM C (marshalMult hBmeas T (V (ms k)).val i ω)))
      (fun i ↦ (stronglyMeasurable_clampM_marshalMult hBmeas T (V (ms k)) i).neg)
      (K := C) (fun i ω ↦ by
        rw [abs_neg]; exact clampM_marshalMult_abs_le hC hBmeas T (V (ms k)) i ω)
      ((marshalEndpoints hBmeas T (V (ms k)).val).card - 1)).1 T
  have hmeas : StronglyMeasurable[natFiltration hBmeas T]
      (fun ω ↦ limUnder atTop (fun k ↦ Zn k ω)) := by
    let _ : MeasurableSpace Ω := natFiltration hBmeas T
    exact StronglyMeasurable.limUnder hZn
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [hms] with ω hω
  exact hω.limUnder_eq.symm

omit [IsProbabilityMeasure μ] in
/-- **A Brownian increment's normalised exponential has mean one.**
`𝔼 exp(a(B_t − B_s) − a²(t−s)/2) = 1`, from the Gaussian law of the increment. -/
lemma integral_exp_increment (hBr : IsPreBrownianReal B μ) {s t : ℝ≥0} (hst : s ≤ t) (a : ℝ) :
    ∫ ω, Real.exp (a * (B t ω - B s ω) - a ^ 2 * ((t : ℝ) - s) / 2) ∂μ = 1 := by
  have hL := hasLaw_increment hBr hst
  have hg : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (a * x))
      (Measure.map (fun ω ↦ B t ω - B s ω) μ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have h1 : ∫ ω, Real.exp (a * (B t ω - B s ω)) ∂μ = Real.exp (a ^ 2 * ((t : ℝ) - s) / 2) := by
    rw [(integral_map hL.aemeasurable hg).symm, hL.map_eq, integral_exp_mul_gaussianReal_zero,
      NNReal.coe_sub hst]
  have h2 : (fun ω ↦ Real.exp (a * (B t ω - B s ω) - a ^ 2 * ((t : ℝ) - s) / 2))
      = fun ω ↦ Real.exp (-(a ^ 2 * ((t : ℝ) - s) / 2)) * Real.exp (a * (B t ω - B s ω)) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2, integral_const_mul, h1, ← Real.exp_add]
  simp

omit [IsProbabilityMeasure μ] in
include hB in
/-- **The exponential martingale step past the horizon.** Let `Z ≥ 0` be a.e. `𝓕_T`-measurable and
`B^θ_t = B_t + ∫₀^{t∧T} θ ds` with `θ` predictable. For `T ≤ s ≤ t` and `A ∈ 𝓕_s`, the integrals of
`exp(a B^θ − a²·/2)` at `t` and at `s` over `A` agree under `Z·μ`. Past `T` the drift is constant,
so the value at `t` is the value at `s` times `exp(a(B_t − B_s) − a²(t−s)/2)`, which is
independent of `𝓕_s` with mean one (`integral_exp_increment`). -/
theorem setIntegral_expDrift_tail (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0)
    {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable[natFiltration hBmeas T] Z μ) (hZpos : ∀ ω, 0 ≤ Z ω) (a : ℝ)
    {s t : ℝ≥0} (hTs : T ≤ s) (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[natFiltration hBmeas s] A) :
    ∫ ω in A, Real.exp (a * (B t ω + driftPath θ (min t T) ω) - a ^ 2 * (t : ℝ) / 2)
        ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω))
      = ∫ ω in A, Real.exp (a * (B s ω + driftPath θ (min s T) ω)
          - a ^ 2 * (s : ℝ) / 2)
        ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) := by
  have hFB : IsFilteredPreBrownian B (natFiltration hBmeas) μ := hB.isFilteredPreBrownian hBmeas
  have hAm : MeasurableSet A := (natFiltration hBmeas).le s A hA
  have hZamb : AEStronglyMeasurable Z μ :=
    (hZ.stronglyMeasurable_mk.mono ((natFiltration hBmeas).le T)).aestronglyMeasurable.congr
      hZ.ae_eq_mk.symm
  rw [setIntegral_withDensity_ofReal hZamb hZpos _ hAm,
    setIntegral_withDensity_ofReal hZamb hZpos _ hAm]
  obtain ⟨Ns, hNsdef⟩ : ∃ Ns : Ω → ℝ, ∀ ω, Ns ω =
      Real.exp (a * (B s ω + driftPath θ (min s T) ω) - a ^ 2 * (s : ℝ) / 2) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : Ω → ℝ, ∀ ω,
      G ω = Real.exp (a * (B t ω - B s ω) - a ^ 2 * ((t : ℝ) - s) / 2) := ⟨_, fun _ ↦ rfl⟩
  have hM : ∀ ω, driftPath θ (min t T) ω = driftPath θ (min s T) ω := fun ω ↦ by
    rw [min_eq_right (hTs.trans hst), min_eq_right hTs]
  have hsplit (ω : Ω) : Real.exp (a * (B t ω + driftPath θ (min t T) ω)
      - a ^ 2 * (t : ℝ) / 2) = Ns ω * G ω := by
    rw [hNsdef, hGdef, ← Real.exp_add]
    congr 1
    rw [hM ω]
    ring
  set Z' := hZ.mk Z with hZ'
  have hZ'sm : StronglyMeasurable[natFiltration hBmeas s] Z' :=
    hZ.stronglyMeasurable_mk.mono ((natFiltration hBmeas).mono hTs)
  have hNssm : StronglyMeasurable[natFiltration hBmeas s] Ns := by
    have : Ns = fun ω ↦ Real.exp (a * (B s ω + driftPath θ (min s T) ω)
        - a ^ 2 * (s : ℝ) / 2) := funext hNsdef
    rw [this]
    exact Real.continuous_exp.comp_stronglyMeasurable
      (((stronglyAdapted_BthetaPred hFB.stronglyAdapted hpred T s).const_mul a).sub
        stronglyMeasurable_const)
  have hfsm : StronglyMeasurable[natFiltration hBmeas s]
      (A.indicator fun ω ↦ Ns ω * Z' ω) := (hNssm.mul hZ'sm).indicator hA
  have hGfun : G = fun ω ↦ Real.exp (a * (B t ω - B s ω) - a ^ 2 * ((t : ℝ) - s) / 2) :=
    funext hGdef
  have hGm : Measurable[MeasurableSpace.comap (B t - B s) inferInstance] G := by
    have hΔ : Measurable[MeasurableSpace.comap (B t - B s) inferInstance] (B t - B s) :=
      comap_measurable _
    rw [hGfun]
    exact (((hΔ.const_mul a).sub_const _).exp)
  have hGamb : AEStronglyMeasurable G μ := by
    rw [hGfun]
    exact ((((hBmeas t).sub (hBmeas s)).const_mul a).sub_const _).exp.aestronglyMeasurable
  have hindep : IndepFun (A.indicator fun ω ↦ Ns ω * Z' ω) G μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right (hFB.indep s t hst).symm
      hGm.comap_le) hfsm.measurable.comap_le
  have hG1 : ∫ ω, G ω ∂μ = 1 := by
    rw [hGfun]; exact integral_exp_increment hB hst a
  have key : ∫ ω in A, (Ns ω * G ω) * Z ω ∂μ = ∫ ω in A, Ns ω * Z ω ∂μ := by
    calc ∫ ω in A, (Ns ω * G ω) * Z ω ∂μ
        = ∫ ω, (A.indicator fun ω ↦ Ns ω * Z' ω) ω * G ω ∂μ := by
          rw [← integral_indicator hAm]
          refine integral_congr_ae ?_
          filter_upwards [hZ.ae_eq_mk] with ω hω
          by_cases hωA : ω ∈ A
          · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, hω]
            ring
          · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA]
            simp
      _ = (∫ ω, (A.indicator fun ω ↦ Ns ω * Z' ω) ω ∂μ) * ∫ ω, G ω ∂μ :=
          hindep.integral_fun_mul_eq_mul_integral
            (hfsm.mono ((natFiltration hBmeas).le s)).aestronglyMeasurable hGamb
      _ = ∫ ω in A, Ns ω * Z' ω ∂μ := by rw [hG1, mul_one, integral_indicator hAm]
      _ = ∫ ω in A, Ns ω * Z ω ∂μ := by
          refine setIntegral_congr_ae hAm ?_
          filter_upwards [hZ.ae_eq_mk] with ω hω _
          rw [hω]
  calc ∫ ω in A, Real.exp (a * (B t ω + driftPath θ (min t T) ω)
          - a ^ 2 * (t : ℝ) / 2) * Z ω ∂μ
      = ∫ ω in A, (Ns ω * G ω) * Z ω ∂μ := by simp only [hsplit]
    _ = ∫ ω in A, Ns ω * Z ω ∂μ := key
    _ = _ := by simp only [hNsdef]

end Assembly

end MathFinLib
