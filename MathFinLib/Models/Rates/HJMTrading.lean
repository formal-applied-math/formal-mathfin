/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMDiscountedBond
public import MathFinLib.Pricing.ContinuousSelfFinancing
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralProcess

/-!
# Bank account and bond trading under Heath–Jarrow–Morton

The bond maturing at `T` and the bank account of a regular Heath–Jarrow–Morton model form a
market. Its prices are Itô processes (`HJMModel.IsRegular.hasItoDifferential_bond`,
`HJMModel.IsRegular.hasItoDifferential_bankAccount`), so holdings in it are judged by the library's
self-financing condition. Under the integrated drift condition and a bounded integrated volatility
the model's measure is a pricing measure of this market.

In the Ho–Lee model with constant volatility `σ` both conditions hold, the bond is lognormal, and
the discounted value of a bond bought with money borrowed from the account has mean zero and an
explicit variance, which vanishes at `σ = 0`.

The model's measure is taken as the pricing measure; no change from a physical measure is made.

## Main definitions

* `HJMModel.IsRegular.bondMarket`: the bond and the bank account.

## Main results

* `HJMModel.bankAccount_eq_integral`: the bank account integrates the short rate times itself.
* `HJMModel.IsRegular.isPricingMeasure_bondMarket`: the pricing measure.
* `HJMModel.IsRegular.isSelfFinancing_const`: constant holdings are self-financing.
* `hoLee_hasItoDifferential_bond`: `dP = r P dt - σ* P dB` with `σ* = σ (T - t)`.
* `hoLee_discountedBond_moments`: mean and second moment of the discounted bond.
* `hoLee_bond_financed`: the financed bond position.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §10.3

## Tags

Heath–Jarrow–Morton, Ho–Lee model, zero-coupon bond, bank account, self-financing strategy,
pricing measure, MSC 91G30, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ContinuousMarket MathFinLib.ItoIntegralL2 MathFinLib.WienerByParts
  MathFinLib.WienerIntegralL2
open MathFinLib.ItoIntegralProcessGeneral (timeMeasure_Ioc_eq_interval)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open MathFinLib.FilteredIto.CommonNoise (isBrownianFamily_natFiltration)
open scoped NNReal

namespace MathFinLib.HJM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {H : ℝ≥0}

section

variable {hB : IsPreBrownianReal B μ} {hBm : ∀ t, Measurable (B t)}

/-- The short rate is the proportional growth rate of the HJM bank account on each
continuous short-rate path. -/
theorem HJMModel.bankAccount_eq_integral (J : HJMModel μ hB hBm H) {ω : Ω}
    (h : Continuous fun s ↦ J.shortRate s ω) (t : ℝ≥0) :
    J.bankAccount t ω = 1 + ∫ s in Ioc 0 t, J.shortRate s ω * J.bankAccount s ω ∂timeMeasure := by
  let ρ : ℝ → ℝ := fun s ↦ J.shortRate s.toNNReal ω
  have hc : Continuous ρ := h.comp continuous_real_toNNReal
  let A : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, ρ s
  have hA (u : ℝ) : HasDerivAt A (ρ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have heq (u : ℝ≥0) : J.bankAccount u ω = Real.exp (A u) :=
    congrArg Real.exp (timeMeasure_Ioc_eq_interval u)
  have hd (u : ℝ) : HasDerivAt (fun s ↦ Real.exp (A s)) (ρ u * Real.exp (A u)) u := by
    simpa only [mul_comm] using (hA u).exp
  have hi : Continuous fun u ↦ ρ u * Real.exp (A u) :=
    hc.mul (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun u ↦ (hA u).continuousAt))
  calc
    J.bankAccount t ω = Real.exp (A t) := heq t
    _ = 1 + ∫ s in (0 : ℝ)..(t : ℝ), ρ s * Real.exp (A s) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hi.intervalIntegrable _ _)]
      simp [A]
    _ = _ := by
      simp_rw [heq]
      rw [timeMeasure_Ioc_eq_interval]
      congr 1
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx₀ : 0 ≤ x := ((uIcc_of_le (NNReal.coe_nonneg t)) ▸ hx).1
      simp only [ρ, Real.coe_toNNReal x hx₀]

namespace HJMModel.IsRegular

variable {M : HJMModel μ hB hBm H} (h : M.IsRegular) {T : ℝ≥0}

/-- The bond maturing at `T` is the single traded asset, and the bank account of the same model
is the numéraire. -/
noncomputable def bondMarket (T : ℝ≥0) : Market Unit Ω where
  P := μ
  𝓕 := natFiltration hBm
  asset _ t := M.bond t T
  numeraire := M.bankAccount
  numeraire_pos := M.bankAccount_pos
  asset_adapted _ t := h.adapted_bond t T
  numeraire_adapted := h.adapted_bankAccount

/-- **Constant holdings of the bond and of the bank account are self-financing** up to the maturity
of the bond, in any regular model. -/
theorem isSelfFinancing_const (hT : T ≤ H) (a b : ℝ) :
    IsSelfFinancing (h.bondMarket T) (isBrownianFamily_natFiltration hB hBm).nullAugmentation T
      (fun _ _ _ ↦ a) fun _ _ ↦ b := by
  have hW : ∀ (_ : Unit) (ω : Ω), Continuous fun t ↦ B t ω := fun _ ↦ h.continuous_path
  refine (isSelfFinancingPortfolio_elim_iff hW (h.hasItoDifferential_bankAccount T)
    fun _ ↦ h.hasItoDifferential_bond hT).mpr
      ⟨⟨stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const⟩, ?_⟩
  exact ((h.hasItoDifferential_bankAccount T).const_mul hW b).add
    (.sum hW Finset.univ fun _ _ ↦ (h.hasItoDifferential_bond hT).const_mul hW a) hW

/-- **The model's measure is a pricing measure of the bond market** under the integrated drift
condition, when the integrated volatility to `T` is bounded. -/
theorem isPricingMeasure_bondMarket (hT : T ≤ H)
    (hcond : ∀ᵐ ω ∂μ, ∀ s ≤ T, M.starDrift s T ω = M.starVol s T ω ^ 2 / 2) {C : ℝ}
    (hC : ∀ s ω, |M.starVol s T ω| ≤ C) : (h.bondMarket T).IsPricingMeasure T μ where
  isProb := ‹_›
  ac := Measure.AbsolutelyContinuous.rfl
  ac' := Measure.AbsolutelyContinuous.rfl
  martingale _ := h.martingale_discountedBond hT hcond hC

end HJMModel.IsRegular

end

variable (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (H : ℝ≥0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ)
  (hf₀ : Continuous f₀) {T : ℝ≥0}

/-- The Ho–Lee integrated volatility to maturity `T` is `σ (T - t)`. -/
theorem hoLee_starVol {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    (hoLee hB hBm hBc H σ f₀ hf₀).starVol t T ω = σ * ((T : ℝ) - t) :=
  (hoLee hB hBm hBc H σ f₀ hf₀).starVol_of_const ht fun _ _ ↦ rfl

/-- **The Ho–Lee bond is a function of the time and of the Brownian motion**, on every path. -/
theorem hoLee_bond_eq {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    (hoLee hB hBm hBc H σ f₀ hf₀).bond t T ω = Real.exp (-(∫ u in Ioc t T, f₀ u ∂timeMeasure)
      - σ ^ 2 * t * T * ((T : ℝ) - t) / 2 - σ * ((T : ℝ) - t) * (B t ω - B 0 ω)) := by
  have hf : Continuous fun x : ℝ ↦ f₀ x.toNNReal := hf₀.comp continuous_real_toNNReal
  have h0 : ∫ u in Ioc t T, f₀ u ∂timeMeasure = ∫ x in (t : ℝ)..T, f₀ x.toNNReal := by
    rw [← setIntegral_timeMeasure_Ioc_eq_intervalIntegral ht fun x ↦ f₀ x.toNNReal]
    simp only [Real.toNNReal_coe]
  have h1 : ∫ u in Ioc t T, hoLeeFwd σ f₀ B t u ω ∂timeMeasure
      = ∫ x in (t : ℝ)..T, (f₀ x.toNNReal + σ ^ 2 * t * (x - t / 2) + σ * (B t ω - B 0 ω)) := by
    rw [← setIntegral_timeMeasure_Ioc_eq_intervalIntegral ht fun x ↦
      f₀ x.toNNReal + σ ^ 2 * t * (x - t / 2) + σ * (B t ω - B 0 ω)]
    simp only [hoLeeFwd, Real.toNNReal_coe]
  have h2 : Continuous fun x : ℝ ↦ σ ^ 2 * t * (x - t / 2) := by fun_prop
  change Real.exp (-∫ u in Ioc t T, hoLeeFwd σ f₀ B t u ω ∂timeMeasure) = _
  rw [h1, h0, intervalIntegral.integral_add ((hf.fun_add h2).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- **The Ho–Lee bond price dynamics** `dP = r P dt - σ* P dB` on `[0, T]`, with
`σ*(t,T) = σ (T - t)`. -/
theorem hoLee_hasItoDifferential_bond (hT : T ≤ H) :
    let J := hoLee hB hBm hBc H σ f₀ hf₀
    HasItoDifferential (isBrownianFamily_natFiltration hB hBm).nullAugmentation T
      (fun t ω ↦ J.bond t T ω) (fun s ω ↦ J.shortRate s ω * J.bond s T ω)
      fun _ s ω ↦ -(σ * ((T : ℝ) - s)) * J.bond s T ω := by
  intro J
  refine ((hoLee_isRegular hB hBm hBc H σ f₀ hf₀).hasItoDifferential_bond hT).congr
    (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    fun _ ↦ ae_of_all _ fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
  · rw [hoLee_starDrift_eq hB hBm hBc H σ f₀ hf₀ hs.2]
    ring
  · rw [hoLee_starVol hB hBm hBc H σ f₀ hf₀ hs.2]

/-! ### The discounted bond -/

/-- The integral `∫₀ᵗ (T - s)² ds` in closed form. -/
theorem integral_sq_timeToMaturity (T t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, ((T : ℝ) - s) ^ 2 = ((T : ℝ) ^ 3 - ((T : ℝ) - t) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ 2), integral_pow, sub_zero]
  norm_num

/-- **The discounted Ho–Lee bond is the exponential of a Wiener integral**:
`Z(t,T) = P(0,T) exp(-σ ∫₀ᵗ (T - s) dB_s - ½σ² ∫₀ᵗ (T - s)² ds)`. -/
theorem hoLee_discountedBond_ae_eq {t : ℝ≥0} (ht : t ≤ T) (hT : T ≤ H) :
    (hoLee hB hBm hBc H σ f₀ hf₀).discountedBond t T =ᵐ[μ] fun ω ↦
      Real.exp (-∫ u in Ioc 0 T, f₀ u ∂timeMeasure)
      * Real.exp (-σ
          * wienerIntegralLp B hB t (kernelLp (g := fun s ↦ (T : ℝ) - s) (by fun_prop) t) ω
        - σ ^ 2 / 2 * ∫ s in (0 : ℝ)..t, ((T : ℝ) - s) ^ 2) := by
  set J := hoLee hB hBm hBc H σ f₀ hf₀ with hJ
  have hr : J.IsRegular := hoLee_isRegular hB hBm hBc H σ f₀ hf₀
  set g := (hr.memLp_starVol T hT).toLp _ with hg
  have hc : Continuous fun s : ℝ ↦ (T : ℝ) - s := by fun_prop
  have hW : itoProcessCLM (hB.isFilteredPreBrownian hBm) H t g
      = wienerIntegralLp B hB t (σ • kernelLp hc t) := by
    refine WienerIntegralIto.itoProcessCLM_eq_wiener_of_det hB hBm (ht.trans hT) g _
      (fun s ↦ σ * ((T : ℝ) - s)) ?_ ?_
    · filter_upwards [Lp.coeFn_smul σ (kernelLp hc t), (memLp_kernel hc t).coeFn_toLp]
        with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, kernelLp, h2]
    · filter_upwards [(hr.memLp_starVol T hT).coeFn_toLp] with p hp hpt
      rw [hg, hp]
      exact hoLee_starVol hB hBm hBc H σ f₀ hf₀ (hpt.trans ht) p.2
  filter_upwards [hr.discountedBond_ae_eq_exp hT ht,
    Lp.coeFn_smul σ (wienerIntegralLp B hB t (kernelLp hc t))] with ω h hs
  have hd : ∫ s in Ioc 0 t, J.starDrift s T ω ∂timeMeasure
      = σ ^ 2 / 2 * ∫ s in (0 : ℝ)..t, ((T : ℝ) - s) ^ 2 := by
    have h3 := setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
      fun x ↦ σ ^ 2 / 2 * ((T : ℝ) - x) ^ 2
    rw [NNReal.coe_zero] at h3
    rw [← intervalIntegral.integral_const_mul, ← h3]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hJ, hoLee_starDrift_eq hB hBm hBc H σ f₀ hf₀ (hs.2.trans ht),
      hoLee_starVol hB hBm hBc H σ f₀ hf₀ (hs.2.trans ht)]
    ring
  rw [h, ← hg, hW, map_smul, hs, Pi.smul_apply, smul_eq_mul, hd, hJ, hoLee_bond_zero]
  congr 2
  ring

/-- The first two moments of the discounted Ho–Lee bond. -/
theorem hoLee_discountedBond_moments {t : ℝ≥0} (ht : t ≤ T) (hT : T ≤ H) :
    let J := hoLee hB hBm hBc H σ f₀ hf₀
    let p := Real.exp (-∫ u in Ioc 0 T, f₀ u ∂timeMeasure)
    MemLp (J.discountedBond t T) 2 μ ∧ ∫ ω, J.discountedBond t T ω ∂μ = p ∧
      ∫ ω, J.discountedBond t T ω ^ 2 ∂μ
        = p ^ 2 * Real.exp (σ ^ 2 * ∫ s in (0 : ℝ)..t, ((T : ℝ) - s) ^ 2) := by
  intro J p
  have hc : Continuous fun s : ℝ ↦ (T : ℝ) - s := by fun_prop
  set v := ∫ s in (0 : ℝ)..t, ((T : ℝ) - s) ^ 2 with hv
  have hv0 : 0 ≤ v := intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
  set W := wienerIntegralLp B hB t (kernelLp hc t)
  have hlaw : HasLaw (fun ω ↦ W ω) (gaussianReal 0 v.toNNReal) μ := by
    refine wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB t (kernelLp hc t) ?_
    rw [hv, intervalIntegral.integral_of_le t.coe_nonneg]
    exact (memLp_kernel hc t).integral_sq_toLp
  have hexp (a : ℝ) : Integrable (fun ω ↦ Real.exp (a * W ω)) μ := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) a
    rw [← hlaw.map_eq] at this
    exact this.comp_aemeasurable hlaw.aemeasurable
  have hmgf (a : ℝ) : ∫ ω, Real.exp (a * W ω) ∂μ = Real.exp (v * a ^ 2 / 2) := by
    have := mgf_gaussianReal hlaw a
    simpa only [mgf, zero_mul, zero_add, Real.coe_toNNReal v hv0] using this
  have hZ : J.discountedBond t T =ᵐ[μ] fun ω ↦
      p * Real.exp (-(σ ^ 2 / 2 * v)) * Real.exp (-σ * W ω) := by
    filter_upwards [hoLee_discountedBond_ae_eq hB hBm hBc H σ f₀ hf₀ ht hT] with ω h
    rw [h, ← hv]
    simp only [p, W]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hZ2 : (fun ω ↦ J.discountedBond t T ω ^ 2) =ᵐ[μ] fun ω ↦
      (p * Real.exp (-(σ ^ 2 / 2 * v))) ^ 2 * Real.exp (-(2 * σ) * W ω) := by
    filter_upwards [hZ] with ω h
    rw [h, mul_pow, ← Real.exp_nat_mul (-σ * W ω)]
    congr 2
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hm : AEStronglyMeasurable (J.discountedBond t T) μ :=
      (((hoLee_isRegular hB hBm hBc H σ f₀ hf₀).adapted_discountedBond t T).mono
        ((natFiltration hBm).le t)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm).2 (((hexp _).const_mul _).congr hZ2.symm)
  · rw [integral_congr_ae hZ, integral_const_mul, hmgf, mul_assoc, ← Real.exp_add,
      show -(σ ^ 2 / 2 * v) + v * (-σ) ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
  · rw [integral_congr_ae hZ2, integral_const_mul, hmgf, mul_pow,
      ← Real.exp_nat_mul (-(σ ^ 2 / 2 * v)), mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- **The model's measure is a pricing measure of the Ho–Lee bond market.** -/
theorem hoLee_isPricingMeasure (hT : T ≤ H) :
    ((hoLee_isRegular hB hBm hBc H σ f₀ hf₀).bondMarket T).IsPricingMeasure T μ := by
  refine (hoLee_isRegular hB hBm hBc H σ f₀ hf₀).isPricingMeasure_bondMarket hT
    (ae_of_all _ fun ω s hs ↦ hoLee_starDrift_eq hB hBm hBc H σ f₀ hf₀ hs ω) (C := |σ| * T)
    fun s ω ↦ ?_
  rcases le_total s T with hs | hs
  · rw [hoLee_starVol hB hBm hBc H σ f₀ hf₀ hs, abs_mul,
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hs))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ s.coe_nonneg) (abs_nonneg _)
  · rw [(hoLee hB hBm hBc H σ f₀ hf₀).starVol_of_ge hs, abs_zero]
    exact mul_nonneg (abs_nonneg _) T.coe_nonneg

/-- **A bond bought with borrowed money.** Borrowing the initial price `p = P(0,T)` from the
bank account to buy one bond is self-financing, and for `t ≤ T` the discounted value of the
position has mean zero and variance `p² (exp(σ² ∫₀ᵗ (T - s)² ds) - 1)`. -/
theorem hoLee_bond_financed (hT : T ≤ H) :
    let h := hoLee_isRegular hB hBm hBc H σ f₀ hf₀
    let M := h.bondMarket T
    let p := Real.exp (-∫ u in Ioc 0 T, f₀ u ∂timeMeasure)
    let V := portfolioValue M (fun _ _ _ ↦ 1) (fun _ _ ↦ -p)
    IsSelfFinancing M (isBrownianFamily_natFiltration hB hBm).nullAugmentation T
        (fun _ _ _ ↦ 1) (fun _ _ ↦ -p) ∧
      ∀ t ≤ T, (∫ ω, V t ω / M.numeraire t ω ∂μ = 0) ∧
        Var[fun ω ↦ V t ω / M.numeraire t ω; μ]
          = p ^ 2 * (Real.exp (σ ^ 2 * ∫ s in (0 : ℝ)..t, ((T : ℝ) - s) ^ 2) - 1) := by
  intro h M p V
  refine ⟨h.isSelfFinancing_const hT 1 (-p), fun t ht ↦ ?_⟩
  set J := hoLee hB hBm hBc H σ f₀ hf₀
  have e : (fun ω ↦ V t ω / M.numeraire t ω) = fun ω ↦ J.discountedBond t T ω - p := by
    funext ω
    change (-p * J.bankAccount t ω + ∑ _i : Unit, 1 * J.bond t T ω) / J.bankAccount t ω
      = J.bond t T ω / J.bankAccount t ω - p
    have := (J.bankAccount_pos t ω).ne'
    rw [Fintype.sum_unique]
    field_simp
    ring
  obtain ⟨hm, h1, h2⟩ := hoLee_discountedBond_moments hB hBm hBc H σ f₀ hf₀ ht hT
  have hZ : Integrable (J.discountedBond t T) μ := hm.integrable one_le_two
  refine ⟨?_, ?_⟩
  · rw [e, integral_sub hZ (integrable_const p), integral_const, h1]
    simp [p]
  · rw [e, variance_sub_const hm.aestronglyMeasurable, variance_eq_sub hm, h1]
    change (∫ ω, J.discountedBond t T ω ^ 2 ∂μ) - p ^ 2 = _
    rw [h2]
    ring

end MathFinLib.HJM
