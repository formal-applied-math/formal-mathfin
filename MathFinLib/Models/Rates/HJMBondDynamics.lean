/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMExponential
public import MathFinLib.Models.Rates.HJMHoLee
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential

/-!
# Bond dynamics in the Heath–Jarrow–Morton model

`HJMModel.log_bond_dynamics` gives the logarithm of the bond at each fixed time. This file
turns it into an Itô differential on `[0, T]` and applies Itô's formula for the exponential. The
regularity
asked of the model is collected in `HJMModel.IsRegular`: the forward curve is continuous in
`(t,u)` on every path, so are the paths of `B`, the initial curve is deterministic, the
integrated drift `α*(·,T)` and volatility `σ*(·,T)` are continuous and adapted, and the
integrability conditions of the stochastic Fubini theorem hold. It contains no equation for the
bond price.

With `r_s = f(s,s)`, on `[0, T]` for `T ≤ H`:

* `d log P = (r - α*) dt - σ* dB`,
* `dP = (r - α* + ½σ*²) P dt - σ* P dB`,
* `dZ = (½σ*² - α*) Z dt - σ* Z dB` for the discounted bond `Z`.

Here `B` is the Brownian motion driving the model, under the measure `μ` it is given with. No
drift condition is assumed.

Deterministic continuous coefficients give `IsRegular` (`IsRegular.of_detVol`). The Ho–Lee
model is an instance, and so is the model with exponentially decaying volatility of
`Models.Rates.HJMExpVol`.

## Main definitions

* `HJMModel.IsRegular`: the regularity conditions.

## Main results

* `HJMModel.IsRegular.hasItoDifferential_log_bond`,
  `HJMModel.IsRegular.hasItoDifferential_bond`,
  `HJMModel.IsRegular.hasItoDifferential_bankAccount`,
  `HJMModel.IsRegular.hasItoDifferential_discountedBond`: the dynamics.
* `HJMModel.IsRegular.discountedBond_ae_eq_exp`: the discounted bond at a fixed date.
* `HJMModel.IsRegular.of_detVol`: deterministic continuous coefficients.
* `hoLee_isRegular`: the Ho–Lee model is regular.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1

## Tags

Heath–Jarrow–Morton, bond price dynamics, discounted bond, Itô formula, Ho–Lee model,
JEL E43, MSC 60H05, MSC 91G30
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure)
open MathFinLib.FilteredIto.CommonNoise (isBrownianFamily_natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT ae_fst_mem_Ioc_trimMeasureT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 StochasticFubini AdaptedDrift

namespace HJMModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBm : ∀ t, Measurable (B t)} {H : ℝ≥0}
  (M : HJMModel μ hB hBm H)

/-- **Regularity of an HJM model**, the conditions under which the bond price has dynamics as a
process. The forward curve is continuous in `(t,u)` on every path, the initial curve is
deterministic, the integrated coefficients `α*(·,T)`, `σ*(·,T)` are continuous and adapted, and
the integrability conditions of the stochastic Fubini theorem hold. Nothing is assumed about
the bond price. -/
structure IsRegular : Prop where
  /-- Every path of the driving motion is continuous. -/
  continuous_path : ∀ ω, Continuous fun t ↦ B t ω
  /-- The forward curve is continuous in `(t,u)` on every path. -/
  continuous_fwd : ∀ ω, Continuous fun p : ℝ≥0 × ℝ≥0 ↦ M.fwd p.1 p.2 ω
  /-- The initial forward curve does not depend on the scenario. -/
  deterministic_initial : ∀ u ω ω', M.fwd 0 u ω = M.fwd 0 u ω'
  /-- The integrated drift `α*(·,T)` is continuous on every path. -/
  continuous_starDrift : ∀ T ≤ H, ∀ ω, Continuous fun s ↦ M.starDrift s T ω
  /-- The integrated drift `α*(·,T)` is adapted. -/
  adapted_starDrift : ∀ T ≤ H, ∀ s,
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.starDrift s T)
  /-- The integrated volatility `σ*(·,T)` is continuous on every path. -/
  continuous_starVol : ∀ T ≤ H, ∀ ω, Continuous fun s ↦ M.starVol s T ω
  /-- The integrated volatility `σ*(·,T)` is adapted. -/
  adapted_starVol : ∀ T ≤ H, ∀ s,
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.starVol s T)
  /-- The drift is integrable over the square `(0,T]²`, almost surely. -/
  integrableOn_drift : ∀ T ≤ H, ∀ᵐ ω ∂μ, IntegrableOn
    (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω) (Ioc 0 T ×ˢ Ioc 0 T) (timeMeasure.prod timeMeasure)
  /-- Stochastic Fubini: the norms `volTrunc` of the truncated volatilities are
  integrable over the maturities. -/
  integrable_volTrunc : ∀ T ≤ H,
    Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T))
  /-- Stochastic Fubini: the truncated volatility is jointly integrable over
  maturity and the predictable measure. -/
  jointIntegrable_truncVol : ∀ T ≤ H, JointIntegrable M.truncVol (timeMeasure.restrict (Ioc 0 T))
    (trimMeasureT (μ := μ) H (natFiltration hBm))
  /-- Stochastic Fubini: the stochastic term is jointly integrable over maturity
  and scenario, at each observation time. -/
  jointIntegrable_stochTerm : ∀ T ≤ H, ∀ t ≤ T, JointIntegrable
    (fun w ω ↦ M.stochTerm (min w t) w ω) (timeMeasure.restrict (Ioc 0 T)) μ
  /-- The integrated volatility `σ*(·,T)` is square integrable, so its Itô integral
  exists. -/
  memLp_starVol : ∀ T ≤ H, MemLp (fun p : ℝ≥0 × Ω ↦ M.starVol p.1 T p.2) 2
    (trimMeasureT (μ := μ) H (natFiltration hBm))

namespace IsRegular

variable {M} (h : M.IsRegular)
include h

lemma continuous_shortRate (ω : Ω) : Continuous fun s ↦ M.shortRate s ω :=
  (h.continuous_fwd ω).comp (continuous_id.prodMk continuous_id)

omit h in
lemma adapted_shortRate (s : ℝ≥0) :
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.shortRate s) :=
  M.fwd_adapted s s

/-- Each bond price is continuous in the observation time on every path. -/
lemma continuous_bond (T : ℝ≥0) (ω : Ω) : Continuous fun s ↦ M.bond s T ω :=
  Real.continuous_exp.comp (continuous_setIntegral_timeMeasure_Ioc
    (F := fun s u ↦ M.fwd s u ω) (h.continuous_fwd ω) continuous_id continuous_const).neg

/-- The bond price is adapted. -/
lemma adapted_bond (s T : ℝ≥0) :
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.bond s T) := by
  have hm : StronglyMeasurable[Prod.instMeasurableSpace (m₂ := natFiltration hBm s)]
      (Function.uncurry fun (u : ℝ≥0) (ω : Ω) ↦ M.fwd s u ω) := by
    let : MeasurableSpace Ω := natFiltration hBm s
    exact stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω ↦ (h.continuous_fwd ω).comp (continuous_const.prodMk continuous_id))
      (fun u ↦ M.fwd_adapted s u)
  let : MeasurableSpace Ω := natFiltration hBm s
  exact Real.continuous_exp.comp_stronglyMeasurable
    (hm.integral_prod_left' (μ := timeMeasure.restrict (Ioc s T))).neg

lemma continuous_bankAccount (ω : Ω) : Continuous fun s ↦ M.bankAccount s ω :=
  Real.continuous_exp.comp (continuous_driftPath_of_integrableOn (b := M.shortRate) fun _ ↦
    integrableOn_Ioc_of_continuousOn (h.continuous_shortRate ω).continuousOn)

lemma adapted_bankAccount (s : ℝ≥0) :
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.bankAccount s) :=
  Real.continuous_exp.comp_stronglyMeasurable (stronglyAdapted_driftPath_of_continuous
    (ℱ := natFiltration hBm) (b := M.shortRate) adapted_shortRate h.continuous_shortRate s)

lemma continuous_discountedBond (T : ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ M.discountedBond s T ω :=
  (h.continuous_bond T ω).div (h.continuous_bankAccount ω) fun _ ↦ (M.bankAccount_pos _ _).ne'

lemma adapted_discountedBond (s T : ℝ≥0) :
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.discountedBond s T) :=
  (h.adapted_bond s T).div (h.adapted_bankAccount s)

/-- The initial bond price is deterministic. -/
lemma bond_zero_const (T : ℝ≥0) (ω ω' : Ω) : M.bond 0 T ω = M.bond 0 T ω' := by
  simp only [bond, h.deterministic_initial _ ω ω']

variable {T : ℝ≥0} (hT : T ≤ H)
include hT

/-- The integrated volatility is predictable. -/
lemma isStronglyPredictable_starVol :
    IsStronglyPredictable (natFiltration hBm) fun s ω ↦ M.starVol s T ω :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous (h.adapted_starVol T hT)
    fun ω _ ↦ (h.continuous_starVol T hT ω).continuousWithinAt

/-- The coefficient `-σ*(·,T) Z(·,T)` of the noise of the discounted bond is predictable. -/
lemma isStronglyPredictable_discountedBondVol : IsStronglyPredictable (natFiltration hBm)
    fun s ω ↦ -M.starVol s T ω * M.discountedBond s T ω :=
  have hZ : StronglyAdapted (natFiltration hBm) fun s ω ↦ M.discountedBond s T ω :=
    fun s ↦ h.adapted_discountedBond s T
  (h.isStronglyPredictable_starVol hT).neg.mul (hZ.isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (h.continuous_discountedBond T ω).continuousWithinAt)

/-- **The dynamics of the log bond**: `d log P = (r - α*) dt - σ* dB` on `[0, T]`. The identity at
each fixed date is `HJMModel.log_bond_dynamics`, and both sides have continuous paths. -/
theorem hasItoDifferential_log_bond :
    HasItoDifferential (isBrownianFamily_natFiltration hB hBm).nullAugmentation T
      (fun t ω ↦ Real.log (M.bond t T ω)) (fun s ω ↦ M.shortRate s ω - M.starDrift s T ω)
      fun _ s ω ↦ -M.starVol s T ω := by
  have hL := h.memLp_starVol T hT
  have hc (ω : Ω) : Continuous fun s ↦ M.shortRate s ω - M.starDrift s T ω :=
    (h.continuous_shortRate ω).sub (h.continuous_starDrift T hT ω)
  have ha : StronglyAdapted (natFiltration hBm) fun s ω ↦ M.shortRate s ω - M.starDrift s T ω :=
    fun s ↦ (adapted_shortRate s).sub (h.adapted_starDrift T hT s)
  refine HasItoDifferential.of_ae_eq_add_itoProcessCLM (T := H)
    (σ := fun s ω ↦ -M.starVol s T ω) (hB.isFilteredPreBrownian hBm) h.continuous_path hT
    (Real.measurable_log.comp (h.adapted_bond 0 T).measurable)
    (ha.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc ω).continuousWithinAt)
    (ae_of_all _ fun ω ↦ integrableOn_Ioc_of_continuousOn (hc ω).continuousOn) hL.neg
    (ae_of_all _ fun ω ↦ ((h.continuous_bond T ω).log fun _ ↦
      (M.bond_pos _ _ _).ne').continuousOn) fun t ht ↦ ?_
  have e : itoProcessCLM (hB.isFilteredPreBrownian hBm) H t (hL.neg.toLp _)
      = -itoProcessCLM (hB.isFilteredPreBrownian hBm) H t (hL.toLp _) := by
    rw [MemLp.toLp_neg]
    exact map_neg _ _
  filter_upwards [M.log_bond_dynamics ht hT (h.integrableOn_drift T hT)
      (h.integrable_volTrunc T hT) (h.jointIntegrable_truncVol T hT)
      (h.jointIntegrable_stochTerm T hT t ht) _ hL.coeFn_toLp,
    Lp.coeFn_neg (itoProcessCLM (hB.isFilteredPreBrownian hBm) H t (hL.toLp _))] with ω h1 h2
  rw [h1, sub_eq_add_neg]
  exact congrArg (Real.log (M.bond 0 T ω)
    + ∫ s in Ioc 0 t, (M.shortRate s ω - M.starDrift s T ω) ∂timeMeasure + ·)
      (h2.symm.trans (congrArg (fun g : Lp ℝ 2 μ ↦ g ω) e.symm))

/-- **The bond price dynamics** `dP = (r - α* + ½σ*²) P dt - σ* P dB` on `[0, T]`. -/
theorem hasItoDifferential_bond :
    HasItoDifferential (isBrownianFamily_natFiltration hB hBm).nullAugmentation T
      (fun t ω ↦ M.bond t T ω)
      (fun s ω ↦ (M.shortRate s ω - M.starDrift s T ω + M.starVol s T ω ^ 2 / 2) * M.bond s T ω)
      fun _ s ω ↦ -M.starVol s T ω * M.bond s T ω := by
  refine ((h.hasItoDifferential_log_bond hT).rexp (fun _ ↦ h.continuous_path) le_sup_right).congr
    (ae_of_all _ fun ω t _ ↦ Real.exp_log (M.bond_pos _ _ _))
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [Real.exp_log (M.bond_pos _ _ _), Fintype.sum_unique, neg_sq]
    ring
  · simp only [Real.exp_log (M.bond_pos _ _ _)]

omit hT in
/-- The rate of the bank account is integrable in time, with predictable paths. -/
private lemma predictableMemLp_shortRate (T : ℝ≥0) :
    PredictableMemLp (ItoLocalMartingale.nullAugmentation (natFiltration hBm) μ) μ T 1
      M.shortRate :=
  .of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (fun s ↦ (adapted_shortRate s).mono le_sup_left)
    fun ω _ ↦ (h.continuous_shortRate ω).continuousWithinAt)
    fun ω ↦ (h.continuous_shortRate ω).continuousOn

omit hT in
/-- **The bank account accrues at the short rate**: `dβ = r β dt`, on any horizon. -/
theorem hasItoDifferential_bankAccount (T : ℝ≥0) :
    HasItoDifferential (isBrownianFamily_natFiltration hB hBm).nullAugmentation T M.bankAccount
      (fun s ω ↦ M.shortRate s ω * M.bankAccount s ω) fun _ _ _ ↦ 0 :=
  .exp_driftPath (fun _ ↦ h.continuous_path) le_sup_right _ (h.predictableMemLp_shortRate T)

/-- **The dynamics of the discounted bond**: `dZ = (½σ*² - α*) Z dt - σ* Z dB` on `[0, T]`. -/
theorem hasItoDifferential_discountedBond :
    HasItoDifferential (isBrownianFamily_natFiltration hB hBm).nullAugmentation T
      (fun t ω ↦ M.discountedBond t T ω)
      (fun s ω ↦ (M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω) * M.discountedBond s T ω)
      fun _ s ω ↦ -M.starVol s T ω * M.discountedBond s T ω := by
  have hZ (t : ℝ≥0) (ω : Ω) : Real.exp (Real.log (M.bond t T ω) - M.integratedRate t ω)
      = M.discountedBond t T ω := by
    rw [Real.exp_sub, Real.exp_log (M.bond_pos _ _ _)]
    rfl
  have hr : HasItoDifferential (isBrownianFamily_natFiltration hB hBm).nullAugmentation T
      M.integratedRate M.shortRate fun _ _ _ ↦ 0 :=
    .of_driftPath _ (fun _ ↦ h.continuous_path) (x := fun _ ↦ 0) measurable_const
      (h.predictableMemLp_shortRate T) (ae_of_all _ fun _ _ _ ↦ (zero_add _).symm)
  refine (((h.hasItoDifferential_log_bond hT).sub hr fun _ ↦ h.continuous_path).rexp
    (fun _ ↦ h.continuous_path) le_sup_right).congr (ae_of_all _ fun ω t _ ↦ hZ t ω)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [hZ, Fintype.sum_unique, sub_zero, neg_sq]
    ring
  · simp only [hZ, sub_zero]

/-- **The discounted bond at a fixed date**, as an exponential: for each `t ≤ T`, almost surely,
`Z(t,T) = P(0,T) exp(-∫₀ᵗ α* ds - ∫₀ᵗ σ* dB)`, with the `L²` Itô integral of `σ*(·,T)`. -/
theorem discountedBond_ae_eq_exp {t : ℝ≥0} (ht : t ≤ T) :
    M.discountedBond t T =ᵐ[μ] fun ω ↦ M.bond 0 T ω
      * Real.exp (-∫ s in Ioc 0 t, M.starDrift s T ω ∂timeMeasure
        - itoProcessCLM (hB.isFilteredPreBrownian hBm) H t ((h.memLp_starVol T hT).toLp _) ω) := by
  filter_upwards [M.log_bond_dynamics ht hT (h.integrableOn_drift T hT)
      (h.integrable_volTrunc T hT) (h.jointIntegrable_truncVol T hT)
      (h.jointIntegrable_stochTerm T hT t ht) _ (h.memLp_starVol T hT).coeFn_toLp] with ω h1
  have hr : IntegrableOn (fun s ↦ M.shortRate s ω) (Ioc 0 t) timeMeasure :=
    integrableOn_Ioc_of_continuousOn (h.continuous_shortRate ω).continuousOn
  have ha : IntegrableOn (fun s ↦ M.starDrift s T ω) (Ioc 0 t) timeMeasure :=
    integrableOn_Ioc_of_continuousOn (h.continuous_starDrift T hT ω).continuousOn
  rw [integral_sub hr ha] at h1
  rw [discountedBond, bankAccount, ← Real.exp_log (M.bond_pos t T ω), h1, ← Real.exp_sub,
    ← Real.exp_log (M.bond_pos 0 T ω), Real.log_exp, ← Real.exp_add]
  congr 1
  rw [integratedRate]
  ring

end IsRegular

/-- **Deterministic continuous coefficients give a regular model**, once the forward curve and
the paths of `B` are continuous and the initial curve is deterministic. -/
theorem IsRegular.of_detVol (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hfwd : ∀ ω, Continuous fun p : ℝ≥0 × ℝ≥0 ↦ M.fwd p.1 p.2 ω)
    (h0 : ∀ u ω ω', M.fwd 0 u ω = M.fwd 0 u ω') {α σ : ℝ≥0 → ℝ≥0 → ℝ}
    (hαc : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ α p.1 p.2)
    (hσc : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ σ p.1 p.2)
    (hα : ∀ s u ω, M.drift s u ω = α s u) (hσ : ∀ s u ω, M.vol s u ω = σ s u) :
    M.IsRegular := by
  have eα (s T : ℝ≥0) (ω : Ω) : M.starDrift s T ω = ∫ u in Ioc s T, α s u ∂timeMeasure := by
    simp only [starDrift, hα]
  have eσ (s T : ℝ≥0) (ω : Ω) : M.starVol s T ω = ∫ u in Ioc s T, σ s u ∂timeMeasure := by
    simp only [starVol, hσ]
  have hcα (T : ℝ≥0) : Continuous fun s ↦ ∫ u in Ioc s T, α s u ∂timeMeasure :=
    continuous_setIntegral_timeMeasure_Ioc (a := fun s ↦ s) hαc continuous_id continuous_const
  have hcσ (T : ℝ≥0) : Continuous fun s ↦ ∫ u in Ioc s T, σ s u ∂timeMeasure :=
    continuous_setIntegral_timeMeasure_Ioc (a := fun s ↦ s) hσc continuous_id continuous_const
  have hsq (T : ℝ≥0) {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Continuous f) :
      IntegrableOn f (Ioc 0 T ×ˢ Ioc 0 T) (timeMeasure.prod timeMeasure) := by
    refine Measure.integrableOn_of_bounded ?_ hf.aestronglyMeasurable
      (M := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ≥0) T ×ˢ Icc 0 T) hf.continuousOn |>.choose) ?_
    · rw [Measure.prod_prod, timeMeasure_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
      exact ((isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        hf.continuousOn).choose_spec p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  have hφ (T : ℝ≥0) : Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T)) :=
    M.integrable_volTrunc_of_detVol hσ (hsq T (hσc.pow 2))
  have hfwdm : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.fwd q.1 q.2.1 q.2.2 := by
    have hm : Measurable (Function.uncurry fun (p : ℝ≥0 × ℝ≥0) (ω : Ω) ↦ M.fwd p.1 p.2 ω) :=
      measurable_uncurry_of_continuous_of_measurable hfwd fun p ↦
        ((M.fwd_adapted p.1 p.2).mono ((natFiltration hBm).le p.1)).measurable
    exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hdriftm : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ M.drift q.1 q.2.1 q.2.2 := by
    simp only [hα]
    exact hαc.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  refine
    { continuous_path := hBc
      continuous_fwd := hfwd
      deterministic_initial := h0
      continuous_starDrift := fun T _ ω ↦ by simpa only [eα] using hcα T
      adapted_starDrift := fun T _ s ↦ by
        rw [funext (eα s T)]
        exact stronglyMeasurable_const
      continuous_starVol := fun T _ ω ↦ by simpa only [eσ] using hcσ T
      adapted_starVol := fun T _ s ↦ by
        rw [funext (eσ s T)]
        exact stronglyMeasurable_const
      integrableOn_drift := fun T _ ↦ ae_of_all _ fun ω ↦ by
        simpa only [hα] using hsq T hαc
      integrable_volTrunc := fun T _ ↦ hφ T
      jointIntegrable_truncVol := fun T _ ↦ M.jointIntegrable_truncVol_of_detVol hσ (hφ T)
      jointIntegrable_stochTerm := fun T hT t ht ↦
        M.jointIntegrable_stochTerm (ht.trans hT) (hφ T)
          (M.measurable_stochTerm hfwdm hdriftm)
      memLp_starVol := fun T _ ↦ ?_ }
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := H)).exists_bound_of_continuousOn
    (hcσ T).continuousOn
  have e : (fun p : ℝ≥0 × Ω ↦ M.starVol p.1 T p.2)
      = fun p ↦ ∫ u in Ioc p.1 T, σ p.1 u ∂timeMeasure := funext fun p ↦ eσ _ _ _
  rw [e]
  refine MemLp.of_bound ((hcσ T).comp_stronglyMeasurable
    (WienerIntegralIto.measurable_fst_predictable (natFiltration hBm)).stronglyMeasurable
      ).aestronglyMeasurable C ?_
  filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) H (natFiltration hBm)] with p hp
  exact hC p.1 (Ioc_subset_Icc_self hp)

end HJMModel

/-! ### The Ho–Lee instance -/

section Instances

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0)

/-- **The Ho–Lee model is regular.** -/
theorem hoLee_isRegular (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀) :
    (hoLee hB hBm hBc H σ f₀ hf₀).IsRegular := by
  refine HJMModel.IsRegular.of_detVol _ hBc (fun ω ↦ ?_) (fun u ω ω' ↦ ?_)
    (α := fun s u ↦ σ ^ 2 * ((u : ℝ) - s)) (σ := fun _ _ ↦ σ) (by fun_prop) continuous_const
    (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  · have := hBc ω
    change Continuous fun p : ℝ≥0 × ℝ≥0 ↦ hoLeeFwd σ f₀ B p.1 p.2 ω
    unfold hoLeeFwd
    fun_prop
  · change hoLeeFwd σ f₀ B 0 u ω = hoLeeFwd σ f₀ B 0 u ω'
    simp [hoLeeFwd]

end Instances

end HJM
end MathFinLib
