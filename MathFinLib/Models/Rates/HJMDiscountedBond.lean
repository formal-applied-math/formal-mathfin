/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMBondDynamics
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy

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
open MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralProcessLocalMartingaleGeneral
  MathFinLib.AdaptedDrift
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM itoProcess itoProcess_martingale
  itoProcess_ae_eq)
open MathFinLib.FilteredIto.CommonHorizon (restrictKernel coeFn_restrictKernel trimMeasureT_mono
  itoIntegralCLMT_restrictKernel)
open MathFinLib.FilteredIto.LocalIto (memLp_trimMeasureT_of_integral_sq_le)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT trimMeasureT
  ae_fst_mem_Ioc_trimMeasureT)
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
        (nullAugmentation (natFiltration hBm) μ) μ ↔
      ∀ᵐ ω ∂μ, ∀ s ≤ T, M.starDrift s T ω = M.starVol s T ω ^ 2 / 2 := by
  have hiff := (h.hasItoDifferential_discountedBond hT).isLocalMartingale_iff le_sup_right
    (fun _ ↦ h.continuous_path) (fun t ↦ (h.adapted_discountedBond t T).mono le_sup_left)
    (h.continuous_discountedBond T)
  refine hiff.trans (Filter.eventually_congr (ae_of_all _ fun ω ↦ ⟨fun hz s hs ↦ ?_, fun hc ↦ ?_⟩))
  · -- the relative drift `½σ*² - α*` vanishes for almost every time, and it is continuous
    have hc : Continuous fun s ↦ M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω :=
      (((h.continuous_starVol T hT ω).pow 2).div_const 2).sub (h.continuous_starDrift T hT ω)
    have hz' : ∀ᵐ s ∂timeMeasureT T, M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω = 0 :=
      hz.mono fun s hs ↦ (mul_eq_zero.1 hs).resolve_right
        (div_pos (M.bond_pos _ _ _) (M.bankAccount_pos _ _)).ne'
    have h0 := (DriftUniqueness.forall_le_driftPath_eq_zero_iff
      (b := fun s ω ↦ M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω) hc T).1 fun t ht ↦
        (driftPath_congr_ae (v := fun _ _ ↦ 0) hz' ht).trans (by simp [driftPath])
    have hs' : M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω = 0 := by
      rcases eq_zero_or_pos (a := T) with rfl | hT0
      · rw [M.starVol_of_ge zero_le, M.starDrift_of_ge zero_le]
        ring
      · have hsub : Icc 0 T ⊆ {s | M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω = 0} := by
          rw [← closure_Ioc hT0.ne]
          exact closure_minimal (fun s hs ↦ h0 s hs.1 hs.2) (isClosed_eq hc continuous_const)
        exact hsub ⟨zero_le, hs⟩
    exact (sub_eq_zero.1 hs').symm
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by rw [hc s hs.2, sub_self, zero_mul]

/-- **The drift condition for every maturity**: for each `T ≤ H`, the discounted `T`-bond stopped
at `T`, less its initial value, is a local martingale of the completed filtration if and only if,
outside one null set, `α*(s,T) = ½σ*(s,T)²` for all `s ≤ T ≤ H`. The drift and the volatility
are continuous in the maturity. -/
theorem forall_isLocalMartingale_discountedBond_iff
    (hα : ∀ s ω, ContinuousOn (fun u ↦ M.drift s u ω) (Ici s))
    (hσ : ∀ s ω, ContinuousOn (fun u ↦ M.vol s u ω) (Ici s)) :
    (∀ T ≤ H, IsLocalMartingale
        (fun t ω ↦ M.discountedBond (min t T) T ω - M.discountedBond 0 T ω)
        (nullAugmentation (natFiltration hBm) μ) μ) ↔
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
        (nullAugmentation (natFiltration hBm) μ) μ) ↔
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
  have hθ := h.isStronglyPredictable_starVol hT
  have hH := h.memLp_starVol T hT
  have hs2 : MemLp (Function.uncurry fun u ω ↦ M.starVol u T ω) 2
      (trimMeasureT (μ := μ) s (natFiltration hBm)) :=
    .of_bound hθ.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC p.1 p.2)
  -- the integral at `s` does not depend on the horizon
  have hI : itoProcessCLM (hB.isFilteredPreBrownian hBm) H s (hH.toLp _)
      = itoIntegralCLMT (hB.isFilteredPreBrownian hBm) s (hs2.toLp _) := by
    have hsH := hs.trans hT
    have e : restrictKernel hsH (hH.toLp _) = hs2.toLp _ :=
      Lp.ext <| (coeFn_restrictKernel hsH _).trans <|
        (hH.coeFn_toLp.filter_mono (ae_mono (trimMeasureT_mono hsH))).trans hs2.coeFn_toLp.symm
    exact (itoIntegralCLMT_restrictKernel _ hsH _).symm.trans (congrArg _ e)
  -- the exponential martingale of `2 σ*`
  set η : ℝ≥0 → Ω → ℝ := fun u ω ↦ 2 * M.starVol u T ω with hη
  have hηp : IsStronglyPredictable (natFiltration hBm) η := hθ.const_mul 2
  have hηb (u : ℝ≥0) (ω : Ω) : |η u ω| ≤ 2 * C := by
    show |2 * M.starVol u T ω| ≤ 2 * C
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hC u ω) zero_le_two
  have hψ : ((2 : ℝ) • hs2.toLp _ :) =ᵐ[trimMeasureT (μ := μ) s (natFiltration hBm)]
      Function.uncurry η := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ) (hs2.toLp _), hs2.coeFn_toLp] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  set D := contDoleansExp (⇑(itoIntegralCLMT (hB.isFilteredPreBrownian hBm) s 
      ((2 : ℝ) • hs2.toLp _))) η s with hD
  have hD1 : ∫ ω, D ω ∂μ = 1 :=
    integral_contDoleansExp_eq_one_of_novikov (hB.isFilteredPreBrownian hBm) s hηp _ hψ
      (lintegral_exp_sq_ne_top_of_bdd hηb s)
  have hDi : Integrable D μ := integrable_of_integral_eq_one hD1
  have hsq : ∀ᵐ ω ∂μ, M.discountedBond s T ω ^ 2 = M.bond 0 T ω₀ ^ 2 * D ω
      * Real.exp (∫ u in Ioc 0 s, M.starVol u T ω ^ 2 ∂timeMeasure) := by
    filter_upwards [h.discountedBond_ae_eq_exp hT hs, hcond, Lp.coeFn_smul (2 : ℝ)
      (itoIntegralCLMT (hB.isFilteredPreBrownian hBm) s (hs2.toLp _))] with ω h1 h2 h3
    have hd : ∫ u in Ioc 0 s, M.starDrift u T ω ∂timeMeasure
        = (∫ u in Ioc 0 s, M.starVol u T ω ^ 2 ∂timeMeasure) / 2 := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ h2 u (hu.2.trans hs)
    have hη2 : ∫ u in Ioc 0 s, η u ω ^ 2 ∂timeMeasure
        = 4 * ∫ u in Ioc 0 s, M.starVol u T ω ^ 2 ∂timeMeasure := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp only [hη]; ring
    rw [h1, h.bond_zero_const T ω ω₀, hd, hI, mul_pow, mul_assoc, hD, contDoleansExp]
    erw [map_smul]
    rw [h3, Pi.smul_apply, smul_eq_mul, hη2, ← Real.exp_add, ← Real.exp_nat_mul]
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
    refine memLp_trimMeasureT_of_integral_sq_le hv
      (C := C ^ 2 * (M.bond 0 T ω₀ ^ 2 * Real.exp (C ^ 2 * T))) fun s hs ↦ ?_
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
    (martingale_min_of_martingale (itoProcess_martingale (hB.isFilteredPreBrownian hBm) T φ) T)
  refine hmart.congr_ae (fun t ↦ (h.adapted_discountedBond _ T).mono
    ((natFiltration hBm).mono (min_le_left t T))) fun t ↦ ?_
  -- the drift vanishes, so the bond is its initial value plus the integral
  have hrep := (h.hasItoDifferential_discountedBond hT).congr (b := fun _ _ ↦ 0)
    (τ := fun _ s ω ↦ -M.starVol s T ω * M.discountedBond s T ω) (ae_of_all _ fun _ _ _ ↦ rfl)
    (hcond.mono fun ω h1 ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [h1 s hs.2, sub_self, zero_mul])
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  filter_upwards [hrep.ae_eq_add_itoProcessCLM (hB.isFilteredPreBrownian hBm) h.continuous_path
      (h.adapted_discountedBond 0 T).measurable hL (min_le_right t T),
    itoProcess_ae_eq (hB.isFilteredPreBrownian hBm) T φ (min t T)] with ω h1 h2
  rw [Pi.add_apply, Pi.add_apply, h2]
  refine (congrArg (· + _) ?_).trans h1.symm
  show M.discountedBond 0 T ω₀ = M.discountedBond 0 T ω
  rw [discountedBond, discountedBond, M.bankAccount_zero, M.bankAccount_zero,
    h.bond_zero_const T ω₀ ω]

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
