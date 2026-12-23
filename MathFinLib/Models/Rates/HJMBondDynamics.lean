/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMExponential
public import MathFinLib.Models.Rates.HJMHoLee
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralLocalisedPredictable
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaAdaptedProcess
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralPredictableL2
public import MathFinLib.Probability.Brownian.Ito.ItoProductRule
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralProcess

/-!
# Bond dynamics in the Heath–Jarrow–Morton model

`HJMModel.log_bond_dynamics` gives the logarithm of the bond at each fixed time. This file
obtains it for all times at once and applies Itô's formula for the exponential. The regularity
asked of the model is collected in `HJMModel.IsRegular`: the forward curve is continuous in
`(t,u)` on every path, so are the paths of `B`, the initial curve is deterministic, the
integrated drift `α*(·,T)` and volatility `σ*(·,T)` are continuous and adapted, and the
integrability conditions of the stochastic Fubini theorem hold. It contains no equation for the
bond price.

With `r_s = f(s,s)`, almost surely for all `t ≤ T ≤ H`:

* `log P(t,T) = log P(0,T) + ∫₀ᵗ (r - α*) ds - ∫₀ᵗ σ* dB`,
* `P(t,T) = P(0,T) + ∫₀ᵗ P (r - α* + ½σ*²) ds - ∫₀ᵗ σ* P dB`,
* `Z(t,T) = Z(0,T) + ∫₀ᵗ Z (½σ*² - α*) ds - ∫₀ᵗ σ* Z dB` for the discounted bond `Z`.

Here `B` is the Brownian motion driving the model, under the measure `μ` it is given with. No
drift condition is assumed.

Deterministic continuous coefficients give `IsRegular` (`IsRegular.of_detVol`). The Ho–Lee
model and the model with exponentially decaying volatility `σ e^{-κ(u-t)}`, constructed here,
are instances.

## Main definitions

* `HJMModel.IsRegular`: the regularity conditions.
* `expVolFwd`, `expVol`: the HJM model with forward volatility `σ e^{-κ(u-t)}`.

## Main results

* `HJMModel.IsRegular.log_bond`: the log bond at all times.
* `HJMModel.IsRegular.bond_dynamics`, `HJMModel.IsRegular.discountedBond_dynamics`.
* `HJMModel.IsRegular.of_detVol`: deterministic continuous coefficients.
* `hoLee_isRegular`, `expVol_isRegular`, `expVol_starDrift_eq`.
* `expVol_hasExponentialVol`: the constructed model satisfies `HJMModel.HasExponentialVol`, so
  the Vasicek and Hull–White bond formulas apply to it.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1

## Tags

Heath–Jarrow–Morton, bond price dynamics, discounted bond, Itô formula, exponential volatility,
JEL E43, MSC 60H05, MSC 91G30
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT
  ae_fst_mem_Ioc_trimMeasureT)
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 ItoIntegralProcessGeneral ItoIntegralLocalised ItoFormulaAdapted
  StochasticFubini WienerByParts AdaptedDrift
  WienerIntegralL2

/-- A time integral over `(a x, T]` of a jointly continuous integrand is continuous in `x` when
the lower limit is. -/
theorem continuous_setIntegral_timeMeasure_Ioc {X : Type*} [TopologicalSpace X]
    {F : X → ℝ≥0 → ℝ} (hF : Continuous (Function.uncurry F)) {a : X → ℝ≥0} (ha : Continuous a)
    (T : ℝ≥0) : Continuous fun x ↦ ∫ u in Ioc (a x) T, F x u ∂timeMeasure := by
  have h (x : X) : ∫ u in Ioc (a x) T, F x u ∂timeMeasure
      = -∫ s in (T : ℝ)..(min (a x) T : ℝ≥0), F x s.toNNReal := by
    have he : Ioc (a x) T = Ioc (min (a x) T) T := by
      rcases le_total (a x) T with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, Ioc_eq_empty_of_le h, Ioc_self]
    rw [he, ← intervalIntegral.integral_symm,
      ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral (min_le_right (a x) T)
        (fun s ↦ F x s.toNNReal)]
    simp only [Real.toNNReal_coe]
  simp_rw [h]
  have hF' : Continuous (Function.uncurry fun (x : X) (s : ℝ) ↦ F x s.toNNReal) :=
    hF.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (T : ℝ))
    hF' (NNReal.continuous_coe.comp (ha.min continuous_const))).neg

/-- A predictable process whose second moment is bounded on `(0, H]` is square integrable for
the predictable trim on the horizon. -/
theorem memLp_uncurry_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (H : ℝ≥0)
    {θ : ℝ≥0 → Ω → ℝ} (hθ : IsStronglyPredictable (natFiltration hBm) θ) {C : ℝ}
    (h : ∀ s ∈ Ioc 0 H, Integrable (fun ω ↦ θ s ω ^ 2) μ ∧ ∫ ω, θ s ω ^ 2 ∂μ ≤ C) :
    MemLp (Function.uncurry θ) 2 (trimMeasureT (μ := μ) H (natFiltration hBm)) := by
  have hm : StronglyMeasurable (Function.uncurry θ) :=
    hθ.mono (natFiltration hBm).predictable_le_prod
  have hp : MemLp (Function.uncurry θ) 2 ((timeMeasureT H).prod μ) := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    refine (integrable_prod_iff (hm.pow 2).aestronglyMeasurable).2
      ⟨ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ (h s hs).1, ?_⟩
    refine Integrable.of_bound
      (hm.pow 2).norm.integral_prod_right'.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
    change ‖∫ ω, ‖θ s ω ^ 2‖ ∂μ‖ ≤ C
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (h s hs).2
  rw [memLp_iff, trimMeasureT, eLpNorm_trim _ hθ]
  exact hp.eLpNorm_lt_top

/-- For an adapted integrand with continuous paths, the Itô integral does not depend on the
horizon: almost surely the integrals built on `[0, T]` and on `[0, H]`, `T ≤ H`, agree on
`[0, T]`. -/
theorem ae_predItoIntegral_eq_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    {θ : ℝ≥0 → Ω → ℝ} (hadap : ∀ t, StronglyMeasurable[natFiltration hBm t] (θ t))
    (hcont : ∀ ω, Continuous fun t ↦ θ t ω) {T H : ℝ≥0} (hTH : T ≤ H)
    (hpred : IsStronglyPredictable (natFiltration hBm) θ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T,
      predItoIntegral (μ := μ) H hBm hpred t ω = predItoIntegral (μ := μ) T hBm hpred t ω := by
  filter_upwards [ae_predItoIntegral_eq_localItoIntegral hB H hBm hBc hadap hcont,
    ae_predItoIntegral_eq_localItoIntegral hB T hBm hBc hadap hcont,
    ae_localItoIntegral_eq_of_le hB T hBm hBc hadap hcont hTH] with ω h1 h2 h3 t ht
  exact (h1 t ⟨zero_le, ht.2.trans hTH⟩).trans ((h3 t ht).symm.trans (h2 t ht).symm)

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
  continuous_path : ∀ ω, Continuous fun t ↦ B t ω
  continuous_fwd : ∀ ω, Continuous fun p : ℝ≥0 × ℝ≥0 ↦ M.fwd p.1 p.2 ω
  deterministic_initial : ∀ u ω ω', M.fwd 0 u ω = M.fwd 0 u ω'
  continuous_starDrift : ∀ T ≤ H, ∀ ω, Continuous fun s ↦ M.starDrift s T ω
  adapted_starDrift : ∀ T ≤ H, ∀ s,
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.starDrift s T)
  continuous_starVol : ∀ T ≤ H, ∀ ω, Continuous fun s ↦ M.starVol s T ω
  adapted_starVol : ∀ T ≤ H, ∀ s,
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (M.starVol s T)
  integrableOn_drift : ∀ T ≤ H, ∀ᵐ ω ∂μ, IntegrableOn
    (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω) (Ioc 0 T ×ˢ Ioc 0 T) (timeMeasure.prod timeMeasure)
  integrable_volTrunc : ∀ T ≤ H,
    Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T))
  jointIntegrable_truncVol : ∀ T ≤ H, JointIntegrable M.truncVol (timeMeasure.restrict (Ioc 0 T))
    (trimMeasureT (μ := μ) H (natFiltration hBm))
  jointIntegrable_stochTerm : ∀ T ≤ H, ∀ t ≤ T, JointIntegrable
    (fun w ω ↦ M.stochTerm (min w t) w ω) (timeMeasure.restrict (Ioc 0 T)) μ
  memLp_starVol : ∀ T ≤ H, MemLp (fun p : ℝ≥0 × Ω ↦ M.starVol p.1 T p.2) 2
    (trimMeasureT (μ := μ) H (natFiltration hBm))

/-- After maturity the integrated volatility is zero. -/
lemma starVol_of_le {s T : ℝ≥0} (h : T ≤ s) (ω : Ω) : M.starVol s T ω = 0 := by
  simp [starVol, Ioc_eq_empty_of_le h]

/-- After maturity the integrated drift is zero. -/
lemma starDrift_of_le {s T : ℝ≥0} (h : T ≤ s) (ω : Ω) : M.starDrift s T ω = 0 := by
  simp [starDrift, Ioc_eq_empty_of_le h]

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
    (F := fun s u ↦ M.fwd s u ω) (h.continuous_fwd ω) continuous_id T).neg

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
  Real.continuous_exp.comp (continuous_driftPath_of_continuous (b := M.shortRate)
    (h.continuous_shortRate ω))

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

lemma adapted_neg_starVol (s : ℝ≥0) :
    StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] fun ω ↦ -M.starVol s T ω :=
  (h.adapted_starVol T hT s).neg

lemma continuous_neg_starVol (ω : Ω) : Continuous fun s ↦ -M.starVol s T ω :=
  (h.continuous_starVol T hT ω).neg

/-- **The log-bond dynamics at all times at once.** Almost surely, for every `t ≤ T`,
`log P(t,T) = log P(0,T) + ∫₀ᵗ (r_s - α*(s,T)) ds - ∫₀ᵗ σ*(s,T) dB_s`. The identity at each
fixed time is `HJMModel.log_bond_dynamics`; both sides have continuous paths. -/
theorem log_bond : ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.log (M.bond t T ω) = Real.log (M.bond 0 T ω)
    + driftPath (fun s ω ↦ M.shortRate s ω - M.starDrift s T ω) t ω
    + localItoIntegral (μ := μ) H hBm (h.adapted_neg_starVol hT) (h.continuous_neg_starVol hT)
        t ω := by
  have hBc := h.continuous_path
  refine FilteredIto.ae_forall_eq_of_continuousOn T
    (ae_of_all _ fun ω ↦ ((h.continuous_bond T ω).log fun _ ↦
      (M.bond_pos _ _ _).ne').continuousOn) ?_ fun t ht ↦ ?_
  · filter_upwards [ae_continuousOn_localItoIntegral hB H hBm hBc (h.adapted_neg_starVol hT)
      (h.continuous_neg_starVol hT)] with ω hω
    exact (continuous_const.add (continuous_driftPath_of_continuous
      (b := fun s ω ↦ M.shortRate s ω - M.starDrift s T ω)
      ((h.continuous_shortRate ω).sub (h.continuous_starDrift T hT ω)))).continuousOn.add
        (hω.mono (Icc_subset_Icc_right hT))
  set g := (h.memLp_starVol T hT).toLp _ with hg
  have hθ := isStronglyPredictable_of_bdd_adapted_cont hBm (h.adapted_neg_starVol hT)
    (h.continuous_neg_starVol hT)
  have hga : ⇑(-g) =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBm)]
      Function.uncurry fun s ω ↦ -M.starVol s T ω := by
    filter_upwards [Lp.coeFn_neg g, (h.memLp_starVol T hT).coeFn_toLp] with p h1 h2
    rw [h1, Pi.neg_apply, hg, h2]
    rfl
  filter_upwards [M.log_bond_dynamics ht hT (h.integrableOn_drift T hT)
      (h.integrable_volTrunc T hT) (h.jointIntegrable_truncVol T hT)
      (h.jointIntegrable_stochTerm T hT t ht) g (h.memLp_starVol T hT).coeFn_toLp,
    ae_predItoIntegral_eq_itoProcessCLM hB H hBm hBc hθ
      (ae_of_all _ fun ω ↦ (h.continuous_neg_starVol hT ω).continuousOn) (-g) hga (ht.trans hT),
    ae_predItoIntegral_eq_localItoIntegral hB H hBm hBc (h.adapted_neg_starVol hT)
      (h.continuous_neg_starVol hT),
    Lp.coeFn_neg (itoProcessCLM hB H t hBm g)] with ω h1 h2 h3 h4
  rw [h1, ← h3 t ⟨zero_le, ht.trans hT⟩, h2, map_neg, h4, sub_eq_add_neg]
  rfl

end IsRegular

include hB in
/-- Itô's formula for the exponential, for a process given up to `T` as the exponential of an
Itô process whose diffusion coefficient vanishes from `T` on. -/
private lemma ae_exp_dynamics (hBc : ∀ ω, Continuous fun t ↦ B t ω) {T : ℝ≥0} (hT : T ≤ H)
    {Y b σ : ℝ≥0 → Ω → ℝ}
    (hσa : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (σ t))
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω)
    (hba : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (b t))
    (hbc : ∀ ω, Continuous fun t ↦ b t ω)
    (hYa : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (Y t))
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (hσT : ∀ s ω, T ≤ s → σ s ω = 0) (x₀ : ℝ)
    (hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Real.exp (x₀ + driftPath b t ω
      + localItoIntegral (μ := μ) H hBm hσa hσc t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Y 0 ω
      + (∫ s in Ioc 0 t, Y s ω * (b s ω + σ s ω ^ 2 / 2) ∂timeMeasure)
      + predItoIntegral (μ := μ) H hBm (isStronglyPredictable_of_bdd_adapted_cont hBm
          (σ := fun s ω ↦ σ s ω * Y s ω) (fun t ↦ (hσa t).mul (hYa t))
          (fun ω ↦ (hσc ω).mul (hYc ω))) t ω := by
  have hI := ito_formula_adapted_unbounded_process hB H hBm hBc hσa hσc hba hbc x₀
    (f := fun _ x ↦ Real.exp x) (f_t := fun _ _ ↦ 0) (f_x := fun _ x ↦ Real.exp x)
    (f_xx := fun _ x ↦ Real.exp x) (fun t x ↦ hasDerivAt_const t (Real.exp x))
    (fun _ x ↦ Real.hasDerivAt_exp x) (fun _ x ↦ Real.hasDerivAt_exp x) continuous_const
    (Real.continuous_exp.comp continuous_snd) (Real.continuous_exp.comp continuous_snd)
  have hXc := ae_continuousOn_localItoProcess hB H hBm hBc hσa hσc hbc x₀
  have hcongr := ae_predItoIntegral_congr hB H hBm hBc
    (itoIntegrand_isStronglyPredictable hB H hBm hBc hσa hσc hba hbc x₀
      (f_x := fun _ x ↦ Real.exp x) (Real.continuous_exp.comp continuous_snd))
    (hXc.mono fun ω hω ↦ (Real.continuous_exp.comp_continuousOn hω).mul (hσc ω).continuousOn)
    (isStronglyPredictable_of_bdd_adapted_cont hBm (σ := fun s ω ↦ σ s ω * Y s ω)
      (fun t ↦ (hσa t).mul (hYa t)) (fun ω ↦ (hσc ω).mul (hYc ω)))
    (ae_of_all _ fun ω ↦ ((hσc ω).mul (hYc ω)).continuousOn) (by
      filter_upwards [hY] with ω hω s _
      rcases le_total s T with hs | hs
      · rw [hω s hs, mul_comm]
        rfl
      · simp [hσT s ω hs])
  filter_upwards [hI, hcongr, hY, ae_localItoIntegral_zero hB H hBm hBc hσa hσc]
    with ω hI hc hY h0 t ht
  have htH : t ∈ Icc (0 : ℝ≥0) H := ⟨zero_le, ht.trans hT⟩
  have hY0 : Y 0 ω = Real.exp x₀ := by
    rw [hY 0 zero_le, h0]
    simp [driftPath]
  have hint : ∫ s in Ioc 0 t, Y s ω * (b s ω + σ s ω ^ 2 / 2) ∂timeMeasure
      = ∫ s in Ioc 0 t, (0 + Real.exp
            (localItoProcess (μ := μ) H hBm hσa hσc x₀ b s ω) * b s ω
          + 1 / 2 * (Real.exp (localItoProcess (μ := μ) H hBm hσa hσc x₀ b s ω) * σ s ω ^ 2))
          ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    change _ = 0 + Real.exp (x₀ + driftPath b s ω + localItoIntegral (μ := μ) H hBm hσa hσc s ω)
        * b s ω + 1 / 2 * (Real.exp (x₀ + driftPath b s ω
          + localItoIntegral (μ := μ) H hBm hσa hσc s ω) * σ s ω ^ 2)
    rw [← hY s (hs.2.trans ht)]
    ring
  rw [← hc t htH, hY0, hint, hY t ht]
  exact hI t htH

namespace IsRegular

variable {M} (h : M.IsRegular) {T : ℝ≥0} (hT : T ≤ H)
include h hT

/-- The diffusion coefficient `-σ*(·,T) P(·,T)` of the bond is predictable. -/
lemma isStronglyPredictable_bondVol : IsStronglyPredictable (natFiltration hBm)
    fun s ω ↦ -M.starVol s T ω * M.bond s T ω :=
  isStronglyPredictable_of_bdd_adapted_cont hBm
    (fun t ↦ (h.adapted_neg_starVol hT t).mul (h.adapted_bond t T))
    fun ω ↦ (h.continuous_neg_starVol hT ω).mul (h.continuous_bond T ω)

/-- The diffusion coefficient `-σ*(·,T) Z(·,T)` of the discounted bond is predictable. -/
lemma isStronglyPredictable_discountedBondVol : IsStronglyPredictable (natFiltration hBm)
    fun s ω ↦ -M.starVol s T ω * M.discountedBond s T ω :=
  isStronglyPredictable_of_bdd_adapted_cont hBm
    (fun t ↦ (h.adapted_neg_starVol hT t).mul (h.adapted_discountedBond t T))
    fun ω ↦ (h.continuous_neg_starVol hT ω).mul (h.continuous_discountedBond T ω)

/-- **The bond price dynamics** `dP/P = (r - α* + ½σ*²) dt - σ* dB`, almost surely for all
`t ≤ T`. -/
theorem bond_dynamics : ∀ᵐ ω ∂μ, ∀ t ≤ T, M.bond t T ω = M.bond 0 T ω
    + (∫ s in Ioc 0 t, M.bond s T ω
        * (M.shortRate s ω - M.starDrift s T ω + M.starVol s T ω ^ 2 / 2) ∂timeMeasure)
    + predItoIntegral (μ := μ) H hBm (h.isStronglyPredictable_bondVol hT) t ω := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have key := ae_exp_dynamics (hB := hB) h.continuous_path hT
    (Y := fun t ω ↦ M.bond t T ω) (b := fun s ω ↦ M.shortRate s ω - M.starDrift s T ω)
    (h.adapted_neg_starVol hT) (h.continuous_neg_starVol hT)
    (fun t ↦ (adapted_shortRate t).sub (h.adapted_starDrift T hT t))
    (fun ω ↦ (h.continuous_shortRate ω).sub (h.continuous_starDrift T hT ω))
    (fun t ↦ h.adapted_bond t T) (h.continuous_bond T)
    (fun s ω hs ↦ by rw [M.starVol_of_le hs, neg_zero]) (Real.log (M.bond 0 T ω₀)) (by
      filter_upwards [h.log_bond hT] with ω hω t ht
      rw [h.bond_zero_const T ω₀ ω, ← hω t ht, Real.exp_log (M.bond_pos _ _ _)])
  filter_upwards [key] with ω hω t ht
  simpa only [neg_sq] using hω t ht

/-- **The discounted bond as an exponential**: almost surely for all `t ≤ T`,
`Z(t,T) = P(0,T) exp(-∫₀ᵗ α* ds - ∫₀ᵗ σ* dB)`. -/
theorem discountedBond_eq_exp : ∀ᵐ ω ∂μ, ∀ t ≤ T, M.discountedBond t T ω = M.bond 0 T ω
    * Real.exp (driftPath (fun s ω ↦ -M.starDrift s T ω) t ω
      + localItoIntegral (μ := μ) H hBm (h.adapted_neg_starVol hT) (h.continuous_neg_starVol hT)
          t ω) := by
  filter_upwards [h.log_bond hT] with ω hω t ht
  have hsplit : driftPath (fun s ω ↦ M.shortRate s ω - M.starDrift s T ω) t ω
      = M.integratedRate t ω + driftPath (fun s ω ↦ -M.starDrift s T ω) t ω := by
    have hr : IntegrableOn (fun s ↦ M.shortRate s ω) (Ioc 0 t) timeMeasure :=
      integrableOn_Ioc_of_continuousOn (h.continuous_shortRate ω).continuousOn
    have ha : IntegrableOn (fun s ↦ M.starDrift s T ω) (Ioc 0 t) timeMeasure :=
      integrableOn_Ioc_of_continuousOn (h.continuous_starDrift T hT ω).continuousOn
    simp only [driftPath, integratedRate, sub_eq_add_neg]
    exact integral_add hr ha.neg
  have h1 := congrArg Real.exp (hω t ht)
  rw [Real.exp_log (M.bond_pos _ _ _), hsplit] at h1
  rw [discountedBond, bankAccount, h1, div_eq_iff (Real.exp_pos _).ne',
    ← Real.exp_log (M.bond_pos 0 T ω), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **The discounted bond dynamics** `dZ/Z = (½σ*² - α*) dt - σ* dB`, almost surely for all
`t ≤ T`. -/
theorem discountedBond_dynamics : ∀ᵐ ω ∂μ, ∀ t ≤ T,
    M.discountedBond t T ω = M.discountedBond 0 T ω
    + (∫ s in Ioc 0 t, M.discountedBond s T ω
        * (M.starVol s T ω ^ 2 / 2 - M.starDrift s T ω) ∂timeMeasure)
    + predItoIntegral (μ := μ) H hBm (h.isStronglyPredictable_discountedBondVol hT) t ω := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have key := ae_exp_dynamics (hB := hB) h.continuous_path hT
    (Y := fun t ω ↦ M.discountedBond t T ω) (b := fun s ω ↦ -M.starDrift s T ω)
    (h.adapted_neg_starVol hT) (h.continuous_neg_starVol hT)
    (fun t ↦ (h.adapted_starDrift T hT t).neg)
    (fun ω ↦ (h.continuous_starDrift T hT ω).neg)
    (fun t ↦ h.adapted_discountedBond t T) (h.continuous_discountedBond T)
    (fun s ω hs ↦ by rw [M.starVol_of_le hs, neg_zero]) (Real.log (M.bond 0 T ω₀)) (by
      filter_upwards [h.discountedBond_eq_exp hT] with ω hω t ht
      rw [hω t ht, h.bond_zero_const T ω ω₀, add_assoc, Real.exp_add (Real.log _),
        Real.exp_log (M.bond_pos _ _ _)])
  filter_upwards [key] with ω hω t ht
  rw [hω t ht]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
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
    continuous_setIntegral_timeMeasure_Ioc (a := fun s ↦ s) hαc continuous_id T
  have hcσ (T : ℝ≥0) : Continuous fun s ↦ ∫ u in Ioc s T, σ s u ∂timeMeasure :=
    continuous_setIntegral_timeMeasure_Ioc (a := fun s ↦ s) hσc continuous_id T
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

/-! ### Exponentially decaying volatility -/

/-- **The forward curve with volatility `σ e^{-κ(u-t)}`**: the initial curve, the HJM drift
integrated in closed form, and the stochastic term `σ e^{-κu} ∫₀ᵗ e^{κs} dB_s` written by parts,
so that it is defined path by path. -/
noncomputable def expVolFwd (κ σ : ℝ) (f₀ : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0)
    (ω : Ω) : ℝ :=
  f₀ u + σ ^ 2 / (2 * κ ^ 2) * ((1 - Real.exp (-(κ * u))) ^ 2
      - (1 - Real.exp (-(κ * ((u : ℝ) - t)))) ^ 2)
    + σ * Real.exp (-(κ * u)) * (Real.exp (κ * t) * (B t ω - B 0 ω)
      - ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω))

private lemma integral_expVolDrift {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (t u : ℝ≥0) :
    ∫ s in Ioc 0 t, σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s)))
        * (1 - Real.exp (-(κ * ((u : ℝ) - s)))) ∂timeMeasure
      = σ ^ 2 / (2 * κ ^ 2) * ((1 - Real.exp (-(κ * u))) ^ 2
        - (1 - Real.exp (-(κ * ((u : ℝ) - t)))) ^ 2) := by
  rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
    (fun x ↦ σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - x))) * (1 - Real.exp (-(κ * ((u : ℝ) - x)))))]
  have hd (x : ℝ) : HasDerivAt
      (fun x ↦ -(σ ^ 2 / (2 * κ ^ 2)) * (1 - Real.exp (-(κ * ((u : ℝ) - x)))) ^ 2)
      (σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - x)))
        * (1 - Real.exp (-(κ * ((u : ℝ) - x))))) x := by
    have he : HasDerivAt (fun x ↦ -(κ * ((u : ℝ) - x))) κ x := by
      exact ((((hasDerivAt_id' x).const_sub (u : ℝ)).const_mul κ).fun_neg).congr_deriv (by ring)
    refine (((he.exp.const_sub 1).pow 2).const_mul _).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), NNReal.coe_zero, sub_zero]
  ring

/-- **The HJM model with volatility `σ e^{-κ(u-t)}`** under its drift condition, over a
Brownian motion with continuous paths and for a continuous initial curve `f₀`. -/
noncomputable def expVol {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀) :
    HJMModel μ hB hBm H where
  fwd := expVolFwd κ σ f₀ B
  drift := fun s u _ ↦ σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s)))
    * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
  vol := fun s u _ ↦ σ * Real.exp (-(κ * ((u : ℝ) - s)))
  volLp := fun u ↦ WienerIntegralIto.detEmbed (μ := μ) H hBm
    ((σ * Real.exp (-(κ * u))) • kernelLp (g := fun s ↦ Real.exp (κ * s)) (by fun_prop) H)
  volLp_ae := fun u ↦ by
    refine WienerIntegralIto.coeFn_detEmbed (μ := μ) H hBm
      (F := fun s ↦ σ * Real.exp (-(κ * ((u : ℝ) - s)))) ?_
    filter_upwards [Lp.coeFn_smul (σ * Real.exp (-(κ * u)))
        (kernelLp (g := fun s ↦ Real.exp (κ * s)) (by fun_prop) H),
      (memLp_kernel (g := fun s ↦ Real.exp (κ * s)) (by fun_prop) H).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, kernelLp, h2, mul_assoc, ← Real.exp_add]
    ring_nf
  fwd_ito := fun u t _ htH ↦ by
    have hgc : Continuous fun s : ℝ ↦ Real.exp (κ * s) := by fun_prop
    have hI : itoProcessCLM hB H t hBm (WienerIntegralIto.detEmbed (μ := μ) H hBm
          ((σ * Real.exp (-(κ * u))) • kernelLp hgc H))
        = wienerIntegralLp B hB t ((σ * Real.exp (-(κ * u))) • kernelLp hgc t) := by
      refine WienerIntegralIto.itoProcessCLM_eq_wiener_of_det hB hBm htH _ _
        (fun s ↦ σ * Real.exp (-(κ * u)) * Real.exp (κ * s)) ?_ ?_
      · filter_upwards [Lp.coeFn_smul (σ * Real.exp (-(κ * u))) (kernelLp hgc t),
          (memLp_kernel hgc t).coeFn_toLp] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, kernelLp, h2]
      · have hc : ⇑((σ * Real.exp (-(κ * u))) • kernelLp hgc H)
            =ᵐ[volume.restrict (Ioc (0 : ℝ) H)]
              fun s ↦ σ * Real.exp (-(κ * u)) * Real.exp (κ * s) := by
          filter_upwards [Lp.coeFn_smul (σ * Real.exp (-(κ * u))) (kernelLp hgc H),
            (memLp_kernel hgc H).coeFn_toLp] with x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, kernelLp, h2]
        filter_upwards [WienerIntegralIto.coeFn_detEmbed (μ := μ) H hBm hc] with p hp _
        exact hp
    filter_upwards [wienerIntegralLp_kernelLp_ae_eq hB hBm hBc hgc (g' := fun s ↦
          κ * Real.exp (κ * s))
        (fun x ↦ (((hasDerivAt_id' x).const_mul κ).exp).congr_deriv (by ring)) (by fun_prop) t,
      Lp.coeFn_smul (σ * Real.exp (-(κ * u))) (wienerIntegralLp B hB t (kernelLp hgc t)),
      hB.eval_zero_ae_eq_zero] with ω h1 h2 h0
    rw [hI, map_smul, h2, Pi.smul_apply, smul_eq_mul, h1, integral_expVolDrift hκ]
    simp only [expVolFwd, h0, sub_zero, NNReal.coe_zero, sub_self, mul_zero,
      intervalIntegral.integral_same, add_zero]
  fwd_adapted := fun t u ↦ by
    have hBt (s : ℝ≥0) (hs : s ≤ t) :
        StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (B s) :=
      (stronglyAdapted_natFiltration hBm s).mono ((natFiltration hBm).mono hs)
    have hint : StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] fun ω ↦
        ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω) := by
      let : MeasurableSpace Ω := natFiltration hBm t
      have hm : StronglyMeasurable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
          κ * Real.exp (κ * s) * (B (min s.toNNReal t) ω - B 0 ω)) := by
        refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (u := fun (s : ℝ) (ω : Ω) ↦
            κ * Real.exp (κ * s) * (B (min s.toNNReal t) ω - B 0 ω)) (fun ω ↦ ?_) fun s ↦ ?_
        · have := hBc ω
          fun_prop
        · exact ((hBt _ (min_le_right _ _)).sub (hBt 0 zero_le)).const_mul _
      have e : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
            κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω))
          = fun ω ↦ ∫ s in Ioc (0 : ℝ) t,
              κ * Real.exp (κ * s) * (B (min s.toNNReal t) ω - B 0 ω) := by
        funext ω
        rw [intervalIntegral.integral_of_le t.coe_nonneg]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
      rw [e]
      exact hm.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) t))
    exact stronglyMeasurable_const.add
      (((stronglyMeasurable_const.mul ((hBt t le_rfl).sub (hBt 0 zero_le))).sub
        hint).const_mul _)
  drift_meas := fun _ ↦ (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
    σ ^ 2 / κ * Real.exp (-(κ * ((p.2 : ℝ) - p.1)))
      * (1 - Real.exp (-(κ * ((p.2 : ℝ) - p.1))))).measurable
  vol_meas := fun _ ↦ (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
    σ * Real.exp (-(κ * ((p.2 : ℝ) - p.1)))).measurable
  drift_integrable := fun u _ ↦ integrableOn_Ioc_of_continuousOn
    (Continuous.continuousOn (by fun_prop))
  fwd_integrable := fun t ω ↦
    (Continuous.integrableOn_Icc (by unfold expVolFwd; fun_prop :
      Continuous fun u : ℝ≥0 ↦ expVolFwd κ σ f₀ B t u ω) (a := t) (b := H)).mono_set
        Ioc_subset_Icc_self
  shortRate_integrable := fun ω ↦ by
    have := hBc ω
    have hI : Continuous fun t : ℝ≥0 ↦
        ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω) :=
      (intervalIntegral.continuous_primitive (fun a b ↦ Continuous.intervalIntegrable
        (by fun_prop) a b) 0).comp NNReal.continuous_coe
    exact integrableOn_Ioc_of_continuousOn
      (Continuous.continuousOn (by unfold expVolFwd; fun_prop))

variable {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀)

/-- **The model with exponentially decaying volatility is regular.** -/
theorem expVol_isRegular : (expVol hB hBm hBc H hκ σ f₀ hf₀).IsRegular := by
  refine HJMModel.IsRegular.of_detVol _ hBc (fun ω ↦ ?_) (fun u ω ω' ↦ ?_)
    (α := fun s u ↦ σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s)))
      * (1 - Real.exp (-(κ * ((u : ℝ) - s)))))
    (σ := fun s u ↦ σ * Real.exp (-(κ * ((u : ℝ) - s)))) (by fun_prop) (by fun_prop)
    (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  · have := hBc ω
    have hI : Continuous fun t : ℝ≥0 ↦
        ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω) :=
      (intervalIntegral.continuous_primitive (fun a b ↦ Continuous.intervalIntegrable
        (by fun_prop) a b) 0).comp NNReal.continuous_coe
    change Continuous fun p : ℝ≥0 × ℝ≥0 ↦ expVolFwd κ σ f₀ B p.1 p.2 ω
    unfold expVolFwd
    fun_prop
  · change expVolFwd κ σ f₀ B 0 u ω = expVolFwd κ σ f₀ B 0 u ω'
    simp [expVolFwd]

/-- **The drift condition of the exponential-volatility model**, `α*(s,T) = ½σ*(s,T)²`. -/
theorem expVol_starDrift_eq (s T : ℝ≥0) (ω : Ω) :
    (expVol hB hBm hBc H hκ σ f₀ hf₀).starDrift s T ω
      = (expVol hB hBm hBc H hκ σ f₀ hf₀).starVol s T ω ^ 2 / 2 := by
  set M := expVol hB hBm hBc H hκ σ f₀ hf₀ with hM
  rcases le_total T s with hTs | hsT
  · rw [M.starDrift_of_le hTs, M.starVol_of_le hTs]
    simp
  have hv (u : ℝ≥0) (hu : s ≤ u) : M.starVol s u ω = σ * vasicekBondB κ ((u : ℝ) - s) :=
    M.starVol_of_exp_vol hu hκ fun _ _ ↦ rfl
  refine (timeIntegral_eq_half_sq_iff (t := s) (a := fun u ↦ M.drift s u ω)
    (s := fun u ↦ M.vol s u ω) ?_ ?_).2 (fun u hu ↦ ?_) T hsT
  · exact Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
      σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s))) * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
      by fun_prop)
  · exact Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
      σ * Real.exp (-(κ * ((u : ℝ) - s))) by fun_prop)
  · change _ = _ * M.starVol s u ω
    rw [hv u hu]
    change σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s))) * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
      = σ * Real.exp (-(κ * ((u : ℝ) - s))) * (σ * vasicekBondB κ ((u : ℝ) - s))
    rw [vasicekBondB]
    field_simp

/-- **The model is an exponential-volatility model in the sense of `HasExponentialVol`** when its
initial curve is the one induced by the forcing `θ`, so the Vasicek and Hull–White bond formulas
apply to it. -/
theorem expVol_hasExponentialVol (θ : ℝ → ℝ) (r₀ : ℝ)
    (hf : ∀ u : ℝ≥0, f₀ u = HullWhite.deterministic θ κ r₀ u
      - σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * u))) ^ 2) :
    (expVol hB hBm hBc H hκ σ f₀ hf₀).HasExponentialVol θ κ σ r₀ where
  vol _ _ _ _ := rfl
  continuous s _ := Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
    σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s))) * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
    by fun_prop)
  drift s ω u _ := expVol_starDrift_eq hB hBm hBc H hκ σ f₀ hf₀ s u ω
  initial u ω := by
    change expVolFwd κ σ f₀ B 0 u ω = _
    simp [expVolFwd, hf]

end Instances

end HJM
end MathFinLib
