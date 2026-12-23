/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMBondDynamics
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralLocalisedPredictable
public import MathFinLib.Probability.Brownian.Ito.ItoProcessLocalMartingale

/-!
# The drift condition of the Heath–Jarrow–Morton model

For a regular Heath–Jarrow–Morton model with stochastic volatility, the discounted bond
`Z(·,T) = P(·,T)/B` stopped at its maturity satisfies `dZ/Z = (½σ*² - α*) dt - σ* dB`. It is a
local martingale under the model's measure exactly when its drift vanishes, that is, when the
integrated drift condition `α*(s,T) = ½σ*(s,T)²` holds. Asked of every maturity at once, this is
the Heath–Jarrow–Morton condition `α(s,u) = σ(s,u) σ*(s,u)`, outside one null set for all dates
and maturities. When moreover the integrated volatility is bounded, the discounted bond is a true
martingale, and the initial forward curve prices fixed cash flows.

The measure is taken as given: no change from a physical to a pricing measure is made, and a
single Brownian motion drives the curve.

## Main results

* `HJMModel.IsRegular.isLocalMartingale_discountedBond_iff`: one maturity.
* `HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff`: every maturity, with one
  exceptional set.
* `HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff_drift_eq`: the pointwise
  condition on the drift of the forward rate.
* `HJMModel.IsRegular.martingale_discountedBond`: bounded integrated volatility.
* `Contracts.value_fixedFlows_hjm_of_boundedVol`: the value of fixed cash flows.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

Heath–Jarrow–Morton, drift condition, local martingale, pricing measure, zero-coupon bond,
MSC 91G30, MSC 60G44, JEL E43, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM MathFinLib.ItoIntegralLocalised
  MathFinLib.ItoIntegralProcessGeneral MathFinLib.ItoIntegralProcessLocalMartingaleGeneral
  MathFinLib.ItoFormulaAdapted MathFinLib.AdaptedDrift
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT ae_fst_mem_Ioc_trimMeasureT)
open scoped NNReal

namespace MathFinLib.HJM.HJMModel.IsRegular

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBm : ∀ t, Measurable (B t)} {H : ℝ≥0}
  {M : HJMModel μ hB hBm H} (h : M.IsRegular) {T : ℝ≥0}

include h

/-- **The discounted bond is a local martingale exactly when the integrated drift condition
holds**: `Z(· ∧ T, T) - Z(0,T)` is a local martingale if and only if, almost surely,
`α*(s,T) = ½σ*(s,T)²` for every `s ≤ T`. -/
theorem isLocalMartingale_discountedBond_iff (hT : T ≤ H) :
    IsLocalMartingale (fun t ω ↦ M.discountedBond (min t T) T ω - M.discountedBond 0 T ω)
        (augFiltration (μ := μ) hBm) μ ↔
      ∀ᵐ ω ∂μ, ∀ s ≤ T, M.starDrift s T ω = M.starVol s T ω ^ 2 / 2 := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hZ0 (ω : Ω) : M.discountedBond 0 T ω = M.discountedBond 0 T ω₀ := by
    rw [discountedBond, discountedBond, M.bankAccount_zero, M.bankAccount_zero,
      h.bond_zero_const T ω ω₀]
  set σ : ℝ≥0 → Ω → ℝ := fun s ω ↦ -M.starVol s T ω * M.discountedBond s T ω with hσ
  set b : ℝ≥0 → Ω → ℝ := fun s ω ↦ M.discountedBond s T ω * M.discountedBondDrift s T ω with hb
  have hσa (s : ℝ≥0) : StronglyMeasurable[natFiltration hBm s] (σ s) :=
    (h.adapted_neg_starVol hT s).mul (h.adapted_discountedBond s T)
  have hσc (ω : Ω) : Continuous fun s ↦ σ s ω :=
    (h.continuous_neg_starVol hT ω).mul (h.continuous_discountedBond T ω)
  have hba (s : ℝ≥0) : StronglyMeasurable[natFiltration hBm s] (b s) :=
    (h.adapted_discountedBond s T).mul
      ((((h.adapted_starVol T hT s).pow 2).mul_const 2⁻¹).sub (h.adapted_starDrift T hT s))
  have hbc (ω : Ω) : Continuous fun s ↦ b s ω :=
    (h.continuous_discountedBond T ω).mul
      ((((h.continuous_starVol T hT ω).pow 2).div_const 2).sub (h.continuous_starDrift T hT ω))
  have hrep : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, M.discountedBond (min t T) T ω
      = localItoProcess (μ := μ) T hBm hσa hσc (M.discountedBond 0 T ω₀) b t ω := by
    filter_upwards [h.discountedBond_dynamics hT,
      ae_predItoIntegral_eq_localItoIntegral hB H hBm h.continuous_path hσa hσc,
      ae_localItoIntegral_eq_of_le hB T hBm h.continuous_path hσa hσc hT] with ω h1 h2 h3 t ht
    have h2' := h2 t ⟨zero_le, ht.2.trans hT⟩
    rw [min_eq_left ht.2, h1 t ht.2, hZ0 ω, localItoProcess, h3 t ht, ← h2']
    rfl
  rw [show (fun t ω ↦ M.discountedBond (min t T) T ω - M.discountedBond 0 T ω)
      = fun t ω ↦ M.discountedBond (min t T) T ω - M.discountedBond (min 0 T) T ω by
        rw [min_eq_left (zero_le (a := T))],
    isLocalMartingale_localItoProcess_iff_drift_eq_zero hB T hBm h.continuous_path hσa hσc hba
      hbc (M.discountedBond 0 T ω₀) (X := fun t ω ↦ M.discountedBond (min t T) T ω)
      (fun t ↦ ((h.adapted_discountedBond _ T).mono
        ((natFiltration hBm).mono (min_le_left t T))).mono (le_sup_left))
      (fun ω ↦ (h.continuous_discountedBond T ω).comp (continuous_id.min continuous_const))
      (fun t ω ↦ by simp only [min_assoc, min_self]) hrep]
  have hpos (s : ℝ≥0) (ω : Ω) : M.discountedBond s T ω ≠ 0 :=
    (div_pos (M.bond_pos _ _ _) (M.bankAccount_pos _ _)).ne'
  refine Filter.eventually_congr (ae_of_all _ fun ω ↦ ⟨fun hz s hs ↦ ?_, fun hc s _ hs ↦ ?_⟩)
  · have h0 (s : ℝ≥0) (hs0 : 0 < s) (hsT : s ≤ T) : M.discountedBondDrift s T ω = 0 :=
      (mul_eq_zero.1 (hz s hs0 hsT)).resolve_left (hpos s ω)
    have hs' : M.discountedBondDrift s T ω = 0 := by
      rcases eq_zero_or_pos (a := T) with rfl | hT0
      · rw [discountedBondDrift, M.starVol_of_ge (zero_le), M.starDrift_of_ge (zero_le)]
        ring
      · have hc : Continuous fun s ↦ M.discountedBondDrift s T ω :=
          (((h.continuous_starVol T hT ω).pow 2).div_const 2).sub
            (h.continuous_starDrift T hT ω)
        have hsub : Icc 0 T ⊆ {s | M.discountedBondDrift s T ω = 0} := by
          rw [← closure_Ioc hT0.ne]
          exact closure_minimal (fun s hs ↦ h0 s hs.1 hs.2) (isClosed_eq hc continuous_const)
        exact hsub ⟨zero_le, hs⟩
    rw [discountedBondDrift, sub_eq_zero] at hs'
    exact hs'.symm
  · simp only [hb, discountedBondDrift, hc s hs, sub_self, mul_zero]

/-- **The drift condition for every maturity**: for each `T ≤ H`, the discounted `T`-bond stopped
at `T`, less its initial value, is a local martingale of the completed filtration if and only if,
outside one null set, `α*(s,T) = ½σ*(s,T)²` for all `s ≤ T ≤ H`. The drift and the volatility
are continuous in the maturity. -/
theorem forall_isLocalMartingale_discountedBond_iff
    (hα : ∀ s ω, ContinuousOn (fun u ↦ M.drift s u ω) (Ici s))
    (hσ : ∀ s ω, ContinuousOn (fun u ↦ M.vol s u ω) (Ici s)) :
    (∀ T ≤ H, IsLocalMartingale
        (fun t ω ↦ M.discountedBond (min t T) T ω - M.discountedBond 0 T ω)
        (augFiltration (μ := μ) hBm) μ) ↔
      ∀ᵐ ω ∂μ, ∀ s T, s ≤ T → T ≤ H → M.starDrift s T ω = M.starVol s T ω ^ 2 / 2 := by
  refine ⟨fun hm ↦ ?_, fun hc T hT ↦ (h.isLocalMartingale_discountedBond_iff hT).2
    (hc.mono fun ω hω s hs ↦ hω s T hs hT)⟩
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hae : ∀ᵐ ω ∂μ, ∀ q ∈ D, q ≤ H → ∀ s ≤ q,
      M.starDrift s q ω = M.starVol s q ω ^ 2 / 2 := by
    refine (ae_ball_iff hDc).2 fun q _ ↦ ?_
    by_cases hq : q ≤ H
    · filter_upwards [(h.isLocalMartingale_discountedBond_iff hq).1 (hm q hq)] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ hq' ↦ absurd hq' hq
  filter_upwards [hae] with ω hω s T hsT hTH
  rcases eq_or_lt_of_le (hsT.trans hTH) with rfl | hsH
  · rw [M.starDrift_of_ge hTH, M.starVol_of_ge hTH]
    ring
  have hcont {a : ℝ≥0 → ℝ} (ha : ContinuousOn a (Ici s)) :
      ContinuousOn (fun u ↦ ∫ x in Ioc s u, a x ∂timeMeasure) (Icc s H) :=
    (continuousOn_timeIntegral_Ioc ha).mono Icc_subset_Ici_self
  have heq : EqOn (fun u ↦ M.starDrift s u ω) (fun u ↦ M.starVol s u ω ^ 2 / 2) (Icc s H) := by
    refine EqOn.of_subset_closure (s := Ioo s H ∩ D) (fun u hu ↦ ?_) (hcont (hα s ω))
      (((hcont (hσ s ω)).pow 2).div_const 2) (inter_subset_left.trans Ioo_subset_Icc_self) ?_
    · exact hω u hu.2 hu.1.2.le s hu.1.1.le
    · rw [← closure_Ioo hsH.ne]
      exact closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  exact heq ⟨hsT, hTH⟩

/-- **The Heath–Jarrow–Morton drift condition**: with drift and volatility continuous in the
maturity, the discounted bonds of all maturities up to `H`, each stopped at its maturity and less
its initial value, are local martingales of the completed filtration if and only if, outside one
null set, `α(s,u) = σ(s,u) σ*(s,u)` for all `s < H` and `u ∈ [s, H]`. -/
theorem forall_isLocalMartingale_discountedBond_iff_drift_eq
    (hα : ∀ s ω, ContinuousOn (fun u ↦ M.drift s u ω) (Ici s))
    (hσ : ∀ s ω, ContinuousOn (fun u ↦ M.vol s u ω) (Ici s)) :
    (∀ T ≤ H, IsLocalMartingale
        (fun t ω ↦ M.discountedBond (min t T) T ω - M.discountedBond 0 T ω)
        (augFiltration (μ := μ) hBm) μ) ↔
      ∀ᵐ ω ∂μ, ∀ s u, s < H → s ≤ u → u ≤ H → M.drift s u ω = M.vol s u ω * M.starVol s u ω := by
  rw [h.forall_isLocalMartingale_discountedBond_iff hα hσ]
  refine Filter.eventually_congr (ae_of_all _ fun ω ↦ ⟨fun hc s u hs hsu hu ↦ ?_,
    fun hc s T hsT hTH ↦ ?_⟩)
  · exact (timeIntegral_eq_half_sq_iff_Icc hs (hα s ω) (hσ s ω)).1
      (fun v hv ↦ hc s v hv.1 hv.2) u ⟨hsu, hu⟩
  · rcases eq_or_lt_of_le (hsT.trans hTH) with rfl | hsH
    · rw [M.starDrift_of_ge hTH, M.starVol_of_ge hTH]
      ring
    exact (timeIntegral_eq_half_sq_iff_Icc hsH (hα s ω) (hσ s ω)).2
      (fun v hv ↦ hc s v hsH hv.1 hv.2) T ⟨hsT, hTH⟩

/-- Under the drift condition and a bound on the integrated volatility, the discounted bond is
square integrable with a second moment bounded by `P(0,T)² exp(C² s)`. -/
theorem integral_sq_discountedBond_le (hT : T ≤ H)
    (hcond : ∀ᵐ ω ∂μ, ∀ s ≤ T, M.starDrift s T ω = M.starVol s T ω ^ 2 / 2) {C : ℝ}
    (hC : ∀ s ω, |M.starVol s T ω| ≤ C) (ω₀ : Ω) {s : ℝ≥0} (hs : s ≤ T) :
    Integrable (fun ω ↦ M.discountedBond s T ω ^ 2) μ ∧
      ∫ ω, M.discountedBond s T ω ^ 2 ∂μ ≤ M.bond 0 T ω₀ ^ 2 * Real.exp (C ^ 2 * s) := by
  set θ : ℝ≥0 → Ω → ℝ := fun u ω ↦ -M.starVol u T ω with hθ
  have hθa := h.adapted_neg_starVol hT
  have hθc := h.continuous_neg_starVol hT
  have hθp := isStronglyPredictable_of_bdd_adapted_cont hBm hθa hθc
  have hθb (u : ℝ≥0) (ω : Ω) : |θ u ω| ≤ C := by simpa [hθ] using hC u ω
  set ψ := processToLpPredictable (μ := μ) s hBm hθp hθb
  set η : ℝ≥0 → Ω → ℝ := fun u ω ↦ -2 * θ u ω with hη
  have hηp : IsStronglyPredictable (natFiltration hBm) η :=
    isStronglyPredictable_of_bdd_adapted_cont hBm (fun u ↦ (hθa u).const_mul (-2))
      (fun ω ↦ continuous_const.mul (hθc ω))
  have hηb (u : ℝ≥0) (ω : Ω) : |η u ω| ≤ 2 * C := by
    rw [hη]
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hθb u ω) zero_le_two
  have hψ : ((-2 : ℝ) • ψ :) =ᵐ[trimMeasureT (μ := μ) s (natFiltration hBm)]
      Function.uncurry η := by
    filter_upwards [Lp.coeFn_smul (-2 : ℝ) ψ,
      processToLpPredictable_coeFn (μ := μ) s hBm hθp hθb] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  set D := contDoleansExp (⇑(itoIntegralCLM hB s hBm ((-2 : ℝ) • ψ))) η s with hD
  have hD1 : ∫ ω, D ω ∂μ = 1 :=
    integral_contDoleansExp_eq_one_of_novikov hB hBm s hηp _ hψ
      (lintegral_exp_sq_ne_top_of_bdd hηb s)
  have hDi : Integrable D μ := integrable_of_integral_eq_one hD1
  have hI : ∀ᵐ ω ∂μ, localItoIntegral (μ := μ) H hBm hθa hθc s ω
      = itoIntegralCLM hB s hBm ψ ω := by
    have hv : itoIntegralCLM hB s hBm ψ = itoProcessCLM hB s s hBm ψ :=
      itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after hB s s le_rfl hBm ψ
        ((ae_fst_mem_Ioc_trimMeasureT (μ := μ) s (natFiltration hBm)).mono fun p hp hlt ↦
          absurd hp.2 (not_le.2 hlt))
    filter_upwards [ae_localItoIntegral_eq_of_le hB s hBm h.continuous_path hθa hθc (hs.trans hT),
      ae_predItoIntegral_eq_localItoIntegral hB s hBm h.continuous_path hθa hθc,
      ae_predItoIntegral_eq_itoProcessCLM hB s hBm h.continuous_path hθp
        (ae_of_all _ fun ω ↦ (hθc ω).continuousOn) ψ
        (processToLpPredictable_coeFn (μ := μ) s hBm hθp hθb) le_rfl] with ω h1 h2 h3
    rw [← h1 s ⟨zero_le, le_rfl⟩, ← h2 s ⟨zero_le, le_rfl⟩, hv, h3]
  have hsq : ∀ᵐ ω ∂μ, M.discountedBond s T ω ^ 2 = M.bond 0 T ω₀ ^ 2 * D ω
      * Real.exp (∫ u in Ioc 0 s, M.starVol u T ω ^ 2 ∂timeMeasure) := by
    filter_upwards [h.discountedBond_eq_exp hT, hcond, hI, Lp.coeFn_smul (-2 : ℝ)
      (itoIntegralCLM hB s hBm ψ)] with ω h1 h2 h3 h4
    have hd : driftPath (fun u ω ↦ -M.starDrift u T ω) s ω
        = -(∫ u in Ioc 0 s, M.starVol u T ω ^ 2 ∂timeMeasure) / 2 := by
      rw [neg_div, ← integral_div, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        change -M.starDrift u T ω = -(M.starVol u T ω ^ 2 / 2)
        rw [h2 u (hu.2.trans hs)]
    have hη2 : ∫ u in Ioc 0 s, η u ω ^ 2 ∂timeMeasure
        = 4 * ∫ u in Ioc 0 s, M.starVol u T ω ^ 2 ∂timeMeasure := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp only [hη, hθ]; ring
    rw [h1 s hs, h.bond_zero_const T ω ω₀, hd, h3, mul_pow, mul_assoc, hD, contDoleansExp,
      map_smul, h4, Pi.smul_apply, smul_eq_mul, hη2, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hbound (ω : Ω) : Real.exp (∫ u in Ioc 0 s, M.starVol u T ω ^ 2 ∂timeMeasure)
      ≤ Real.exp (C ^ 2 * s) := by
    refine Real.exp_le_exp.2 ?_
    have hi : IntegrableOn (fun u ↦ M.starVol u T ω ^ 2) (Ioc 0 s) timeMeasure :=
      integrableOn_Ioc_of_continuousOn ((h.continuous_starVol T hT ω).pow 2).continuousOn
    have hfin : timeMeasure (Ioc 0 s) ≠ ⊤ := by
      rw [timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top
    refine (setIntegral_mono_on hi (integrableOn_const hfin) measurableSet_Ioc fun u _ ↦
      sq_le_sq' (abs_le.1 (hC u ω)).1 (abs_le.1 (hC u ω)).2).trans_eq ?_
    rw [setIntegral_const, Measure.real_def, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal s.coe_nonneg, smul_eq_mul, mul_comm]
  have hle : ∀ᵐ ω ∂μ, M.discountedBond s T ω ^ 2
      ≤ M.bond 0 T ω₀ ^ 2 * Real.exp (C ^ 2 * s) * D ω := by
    filter_upwards [hsq] with ω e
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound ω) (sq_nonneg _))
      (contDoleansExp_pos _ _ _ ω).le
  have hm : AEStronglyMeasurable (fun ω ↦ M.discountedBond s T ω ^ 2) μ :=
    (((h.adapted_discountedBond s T).mono ((natFiltration hBm).le s)).pow 2).aestronglyMeasurable
  have hi : Integrable (fun ω ↦ M.discountedBond s T ω ^ 2) μ :=
    (hDi.const_mul _).mono' hm (hle.mono fun ω e ↦ by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hi, (integral_mono_ae hi (hDi.const_mul _) hle).trans_eq ?_⟩
  rw [integral_const_mul, hD1, mul_one]

/-- **The discounted bond, stopped at maturity, is a martingale** under the drift condition and a
bound on the integrated volatility: it is its initial value plus the Itô integral of a
square-integrable integrand. -/
theorem martingale_discountedBond (hT : T ≤ H)
    (hcond : ∀ᵐ ω ∂μ, ∀ s ≤ T, M.starDrift s T ω = M.starVol s T ω ^ 2 / 2) {C : ℝ}
    (hC : ∀ s ω, |M.starVol s T ω| ≤ C) :
    Martingale (fun t ↦ M.discountedBond (min t T) T) (natFiltration hBm) μ := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hv := h.isStronglyPredictable_discountedBondVol hT
  have hL : MemLp (Function.uncurry fun t ω ↦ -M.starVol t T ω * M.discountedBond t T ω) 2
      (trimMeasureT (μ := μ) T (natFiltration hBm)) := by
    refine memLp_uncurry_trimMeasure_of_integral_sq_le hBm hv T
      (C ^ 2 * (M.bond 0 T ω₀ ^ 2 * Real.exp (C ^ 2 * T))) fun s hs ↦ ?_
    obtain ⟨hi, hb⟩ := h.integral_sq_discountedBond_le hT hcond hC ω₀ hs.2
    have hle (ω : Ω) : (-M.starVol s T ω * M.discountedBond s T ω) ^ 2
        ≤ C ^ 2 * M.discountedBond s T ω ^ 2 := by
      rw [mul_pow, neg_sq]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (abs_le.1 (hC s ω)).1 (abs_le.1 (hC s ω)).2) (sq_nonneg _)
    have hi' : Integrable (fun ω ↦ (-M.starVol s T ω * M.discountedBond s T ω) ^ 2) μ :=
      (hi.const_mul _).mono' (((hv.mono (natFiltration hBm).predictable_le_prod).comp_measurable
        measurable_prodMk_left).pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hle ω)
    refine ⟨hi', (integral_mono hi' (hi.const_mul _) hle).trans ?_⟩
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hb.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs.2) (sq_nonneg _))) (sq_nonneg _)
  set φ := hL.toLp _
  have hmart := (martingale_const (natFiltration hBm) μ (M.discountedBond 0 T ω₀)).add
    (martingale_min_of_martingale (itoProcess_isMartingale hB T hBm φ) T)
  refine hmart.congr_ae (fun t ↦ (h.adapted_discountedBond _ T).mono
    ((natFiltration hBm).mono (min_le_left t T))) fun t ↦ ?_
  have hI := ae_predItoIntegral_eq_itoProcessCLM hB T hBm h.continuous_path hv
    (ae_of_all _ fun ω ↦ ((h.continuous_neg_starVol hT ω).mul
      (h.continuous_discountedBond T ω)).continuousOn) φ hL.coeFn_toLp (min_le_right t T)
  have hrep := h.discountedBond_dynamics hT
  have hpred := ae_predItoIntegral_eq_of_le hB hBm h.continuous_path
    (θ := fun s ω ↦ -M.starVol s T ω * M.discountedBond s T ω)
    (fun s ↦ (h.adapted_neg_starVol hT s).mul (h.adapted_discountedBond s T))
    (fun ω ↦ (h.continuous_neg_starVol hT ω).mul (h.continuous_discountedBond T ω)) hT hv
  filter_upwards [hrep, hcond, hI, hpred, itoProcess_ae_eq hB T hBm φ (min t T)]
    with ω h1 h2 h3 h4 h5
  have h0 : ∫ s in Ioc 0 (min t T), M.discountedBond s T ω
      * (M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω) ∂timeMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [h2 s (hs.2.trans (min_le_right t T)), sub_self, mul_zero]
  rw [Pi.add_apply, Pi.add_apply, h5, ← h3, ← h4 _ ⟨zero_le, min_le_right t T⟩,
    h1 _ (min_le_right t T), h0, add_zero,
    discountedBond, discountedBond, M.bankAccount_zero, M.bankAccount_zero,
    h.bond_zero_const T ω ω₀]

end MathFinLib.HJM.HJMModel.IsRegular

namespace MathFinLib.Contracts

open HJM

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBm : ∀ t, Measurable (B t)} {H : ℝ≥0}

/-- **Fixed cash flows in a regular HJM model with stochastic volatility.** If at each payment
date `tᵢ ≤ H` the integrated drift condition holds and the integrated volatility is bounded, a
schedule paying `cᵢ` at `tᵢ` is worth `∑ P(0,tᵢ) cᵢ`. -/
theorem value_fixedFlows_hjm_of_boundedVol (M : HJMModel μ hB hBm H) (h : M.IsRegular)
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) (ω₀ : Ω)
    (htH : ∀ i < n, t i ≤ H)
    (hcond : ∀ i < n, ∀ᵐ ω ∂μ, ∀ s ≤ t i,
      M.starDrift s (t i) ω = M.starVol s (t i) ω ^ 2 / 2)
    {C : ℕ → ℝ} (hC : ∀ i < n, ∀ s ω, |M.starVol s (t i) ω| ≤ C i) :
    (fixedFlows t c n : Contract ι).value μ M.discount X
      = ∑ i ∈ Finset.range n, M.bond 0 (t i) ω₀ * c i :=
  value_fixedFlows_hjm_of_martingale M X t c n (P := fun s ↦ M.bond 0 s ω₀)
    (fun i _ ω ↦ h.bond_zero_const (t i) ω ω₀)
    (𝓕 := ItoIntegralL2.natFiltration hBm) fun i hi ↦
      ⟨htH i hi, h.martingale_discountedBond (htH i hi) (hcond i hi) (hC i hi)⟩

end MathFinLib.Contracts
