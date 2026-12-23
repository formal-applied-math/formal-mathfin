/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMExponential
public import MathFinLib.Models.Rates.HJMHoLee
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralLocalisedPredictable
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaExponential
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralPredictableL2
public import MathFinLib.Probability.Brownian.Ito.ItoProductRule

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
model is an instance, and so is the model with exponentially decaying volatility of
`Models.Rates.HJMExpVol`.

## Main definitions

* `HJMModel.IsRegular`: the regularity conditions.

## Main results

* `HJMModel.IsRegular.log_bond_eq`: the log bond at all times.
* `HJMModel.IsRegular.bond_dynamics`, `HJMModel.IsRegular.discountedBond_dynamics`.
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

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT
  ae_fst_mem_Ioc_trimMeasureT)
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 ItoIntegralProcessGeneral ItoIntegralLocalised ItoFormulaAdapted
  StochasticFubini AdaptedDrift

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
theorem log_bond_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.log (M.bond t T ω) = Real.log (M.bond 0 T ω)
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
/-- `ito_formula_exp_process` on the horizon `T`, with the two stochastic integrals taken on the
larger horizon of the model. -/
private lemma ae_exp_dynamics (hBc : ∀ ω, Continuous fun t ↦ B t ω) {T : ℝ≥0} (hT : T ≤ H)
    {Y b σ : ℝ≥0 → Ω → ℝ}
    (hσa : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (σ t))
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω)
    (hba : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (b t))
    (hbc : ∀ ω, Continuous fun t ↦ b t ω)
    (hYa : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (Y t))
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (x₀ : ℝ)
    (hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Real.exp (x₀ + driftPath b t ω
      + localItoIntegral (μ := μ) H hBm hσa hσc t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Y 0 ω
      + (∫ s in Ioc 0 t, Y s ω * (b s ω + σ s ω ^ 2 / 2) ∂timeMeasure)
      + predItoIntegral (μ := μ) H hBm (isStronglyPredictable_of_bdd_adapted_cont hBm
          (σ := fun s ω ↦ σ s ω * Y s ω) (fun t ↦ (hσa t).mul (hYa t))
          (fun ω ↦ (hσc ω).mul (hYc ω))) t ω := by
  have key := ito_formula_exp_process hB T hBm hBc hσa hσc hba hbc hYa hYc x₀ (by
    filter_upwards [hY, ae_localItoIntegral_eq_of_le hB T hBm hBc hσa hσc hT] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ⟨zero_le, ht⟩])
  filter_upwards [key, ae_predItoIntegral_eq_of_le hB hBm hBc
    (θ := fun s ω ↦ σ s ω * Y s ω) (fun t ↦ (hσa t).mul (hYa t))
    (fun ω ↦ (hσc ω).mul (hYc ω)) hT (isStronglyPredictable_of_bdd_adapted_cont hBm
      (fun t ↦ (hσa t).mul (hYa t)) fun ω ↦ (hσc ω).mul (hYc ω))] with ω h1 h2 t ht
  rw [h2 t ⟨zero_le, ht⟩]
  exact h1 t ht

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
    (fun t ↦ h.adapted_bond t T) (h.continuous_bond T) (Real.log (M.bond 0 T ω₀)) (by
      filter_upwards [h.log_bond_eq hT] with ω hω t ht
      rw [h.bond_zero_const T ω₀ ω, ← hω t ht, Real.exp_log (M.bond_pos _ _ _)])
  filter_upwards [key] with ω hω t ht
  simpa only [neg_sq] using hω t ht

/-- **The discounted bond as an exponential**: almost surely for all `t ≤ T`,
`Z(t,T) = P(0,T) exp(-∫₀ᵗ α* ds - ∫₀ᵗ σ* dB)`. -/
theorem discountedBond_eq_exp : ∀ᵐ ω ∂μ, ∀ t ≤ T, M.discountedBond t T ω = M.bond 0 T ω
    * Real.exp (driftPath (fun s ω ↦ -M.starDrift s T ω) t ω
      + localItoIntegral (μ := μ) H hBm (h.adapted_neg_starVol hT) (h.continuous_neg_starVol hT)
          t ω) := by
  filter_upwards [h.log_bond_eq hT] with ω hω t ht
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
    (Real.log (M.bond 0 T ω₀)) (by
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
